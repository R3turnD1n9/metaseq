"""Comprehensive unit test suite for the metaseq package."""

from fractions import Fraction
import unittest

from metaseq import (
    BoundaryViolationError,
    DFAO,
    QExt,
    certify_jsr_polytope,
    compile_external_switch_stern,
    compile_meta_auto,
    compile_meta_regular,
    discover_linear_rep_from_prefix,
    export_walnut,
    export_walnut_predicates,
    minimal_window_bounds,
    parse_meta_auto,
    parse_meta_regular,
    parse_walnut,
    verify_polytope_certificate,
)


class TestMetaSeqAutoAndWalnut(unittest.TestCase):
    def test_m1_compile_and_walnut_roundtrip(self):
        spec = parse_meta_auto("""
            name: M1
            base: 2
            alphabet: {0, 1}
            init: [0, 1, 1, 0]
            n1: 1
            a(4*n) = a(n)
            a(4*n + 1) = 1 - a(n)
            a(4*n + 2) = a(2*n + 1 - a(n))
            a(4*n + 3) = 1 - a(2*n + 1 - a(n))
        """)
        dfao, stats = compile_meta_auto(spec, verify_length=8192)
        self.assertEqual(stats["min_msb_states"], 4)
        self.assertEqual(stats["mismatches"], 0)
        wtxt = export_walnut(dfao, name="M1")
        self.assertIn("msd_2", wtxt)
        parsed = parse_walnut(wtxt)
        self.assertEqual(dfao.eval_prefix(2048), parsed.eval_prefix(2048))
        preds = export_walnut_predicates("M1", 2, balanced=True)
        self.assertIn("M1_bal", preds)
        self.assertIn("[strategy * BRZ-CCLS]", preds)
        preds_hi = export_walnut_predicates("ModStern3", 2, balanced=False, lsb_kernel_states=984)
        self.assertIn("ModStern3_periodic_bounded", preds_hi)
        self.assertNotIn("ModStern3_periodic\"", preds_hi)

    def test_m2_compile_and_exact_lsb_kernel(self):
        spec = parse_meta_auto("""
            name: M2
            base: 2
            alphabet: {0, 1}
            init: [0, 1, 1, 0]
            n1: 1
            a(4*n) = a(2*n + a(n))
            a(4*n + 1) = 1 - a(2*n + a(n))
            a(4*n + 2) = a(2*n + 1 - a(n))
            a(4*n + 3) = 1 - a(2*n + 1 - a(n))
        """)
        dfao, stats = compile_meta_auto(spec, verify_length=4096)
        self.assertEqual(stats["min_msb_states"], 4)
        lsb_sz, complete = dfao.exact_lsb_kernel_size()
        self.assertTrue(complete)
        self.assertGreaterEqual(lsb_sz, 4)

    def test_nb9_and_depth2_binary(self):
        nb9 = parse_meta_auto("""
            name: NB9
            base: 2
            alphabet: {0, 1}
            init: [0, 1, 0, 0]
            n1: 1
            a(4*n) = a(n)
            a(4*n + 1) = a(n)
            a(4*n + 2) = 1 - a(2*n)
            a(4*n + 3) = a(2*n + a(n))
        """)
        dfao_nb9, st_nb9 = compile_meta_auto(nb9, verify_length=4096)
        self.assertEqual(st_nb9["min_msb_states"], 9)

        d2 = parse_meta_auto("""
            name: Depth2Bin
            base: 2
            alphabet: {0, 1}
            init: [0, 1, 1, 0, 1, 0]
            n1: 3
            a(2*n) = a(n - a(n - 1 - a(n - 2)))
            a(2*n + 1) = 1 - a(n + a(n - a(n - 1)))
        """)
        dfao_d2, st_d2 = compile_meta_auto(d2, verify_length=8192)
        self.assertEqual(st_d2["min_msb_states"], 13)
        lsb_d2, ok_d2 = dfao_d2.exact_lsb_kernel_size()
        self.assertTrue(ok_d2)
        self.assertGreater(lsb_d2, 13)

    def test_t6_msb_vs_exact_lsb_blowup(self):
        t6 = parse_meta_auto("""
            name: T6
            base: 2
            alphabet: {0, 1}
            init: [0, 1, 1, 0, 0, 1, 1, 0]
            n1: 2
            a(2*n) = a(n - 2 * a(n - 1)) ^ a(n + 1)
            a(2*n + 1) = 1 ^ a(n + 2 * a(n - 1))
        """)
        dfao_t6, st_t6 = compile_meta_auto(t6, verify_length=8192)
        self.assertEqual(st_t6["min_msb_states"], 59)
        lsb_t6, ok_t6 = dfao_t6.exact_lsb_kernel_size(max_states=2000)
        self.assertFalse(ok_t6)
        self.assertEqual(lsb_t6, 2000)

    def test_ternary_carry_base3(self):
        tc = parse_meta_auto("""
            name: TernaryCarry
            base: 3
            alphabet: {0, 1, 2}
            init: [0, 1, 2, 1, 2, 0]
            n1: 2
            a(3*n) = a(n - a(n - 1))
            a(3*n + 1) = (a(n) + a(n + a(n))) % 3
            a(3*n + 2) = (2 - a(n + a(n - 1))) % 3
        """)
        dfao, st = compile_meta_auto(tc, verify_length=4096)
        self.assertEqual(st["min_msb_states"], 140)
        self.assertEqual(st["mismatches"], 0)

    def test_static_boundary_detection(self):
        with self.assertRaises(BoundaryViolationError) as cm1:
            parse_meta_auto("""
                base: 3
                alphabet: {0, 1}
                init: [0, 0, 1]
                n1: 1
                a(3*n) = a(2*n)
                a(3*n + 1) = a(2*n + 1)
                a(3*n + 2) = 0
            """)
        self.assertEqual(cm1.exception.kind, "non_power_scaling")

        with self.assertRaises(BoundaryViolationError) as cm2:
            parse_meta_auto("""
                base: 2
                alphabet: {0, 1}
                init: [0, 0, 1, 0]
                n1: 1
                a(4*n) = a(2*n)
                a(4*n + 1) = a(4*n - 1) ^ a(2*n)
                a(4*n + 2) = a(2*n) & a(4*n - 1)
                a(4*n + 3) = a(4*n + 1)
            """)
        self.assertEqual(cm2.exception.kind, "same_level_feedback")

        with self.assertRaises(BoundaryViolationError) as cm3:
            parse_meta_regular("""
                base: 2
                modulus: 2
                init: [0, 0, 1, 0]
                n0: 1
                a(4*n) = a(2*n) + 2*a(n)
                a(4*n + 1) = a(2*n) + (a(4*n - 1) % 2)
                a(4*n + 2) = a(4*n + 1) + a(4*n + 1 - (a(2*n) % 2)) - 2*a(2*n)
                a(4*n + 3) = a(4*n + 1) + 2*a(n)
            """)
        self.assertEqual(cm3.exception.kind, "same_level_feedback")

    def test_discrete_vs_analytic_window_bounds(self):
        A, B = minimal_window_bounds(2, 0, 2, 1)
        self.assertLessEqual(A, 6)
        self.assertLessEqual(B, 4)


class TestMetaSeqRegularAndJSR(unittest.TestCase):
    def test_dedekind_psi_family_exact_ranks(self):
        expected = {2: 6, 3: 8, 4: 12, 5: 12, 6: 24}
        for m, exp_rk in expected.items():
            spec = parse_meta_regular(f"""
                name: a_{m}
                base: 2
                modulus: {m}
                init: [0, 1]
                n0: 1
                a(2*n) = a(n)
                a(2*n + 1) = a(n) + a(n + (0 if (a(n) % {m}) == 0 else 1))
            """)
            rep, stats = compile_meta_regular(spec, verify_length=4096)
            self.assertEqual(rep.d, exp_rk, f"Failed rank for a_{m}")
            self.assertEqual(stats["mismatches"], 0)

    def test_prototype_plus_m2_and_m3(self):
        for m, exp_rk in [(2, 6), (3, 32)]:
            spec = parse_meta_regular(f"""
                name: Proto_m{m}
                base: 2
                modulus: {m}
                init: [0, 1]
                n0: 1
                a(2*n) = a(n)
                a(2*n + 1) = a(n) + a(n + (a(n) % {m}))
            """)
            rep, stats = compile_meta_regular(spec, verify_length=8192)
            self.assertEqual(rep.d, exp_rk)
            self.assertEqual(stats["mismatches"], 0)

    def test_w03_rank3_and_b2_rank7(self):
        w03 = parse_meta_regular("""
            name: W03
            base: 2
            modulus: 2
            init: [0, 1]
            n0: 1
            a(2*n) = a(n) + a(n + 1 - (a(n) % 2))
            a(2*n + 1) = 2*a(n) + a(n + 1 - (a(n) % 2))
        """)
        rep_w3, st_w3 = compile_meta_regular(w03, verify_length=8192)
        self.assertEqual(rep_w3.d, 3)

        b2 = parse_meta_regular("""
            name: b2
            base: 2
            modulus: 2
            init: [0, 1]
            n0: 1
            a(2*n) = a(n)
            a(2*n + 1) = a(n) + a(n + 1 - (a(n) % 2))
        """)
        rep_b2, st_b2 = compile_meta_regular(b2, verify_length=8192)
        self.assertEqual(rep_b2.d, 7)

    def test_base4_t2_unfolding_b2_14_and_delayed_rank40(self):
        b2_14 = parse_meta_regular("""
            name: B2_14
            base: 2
            modulus: 2
            init: [0, 1, 1, 2]
            n0: 1
            a(4*n) = a(2*n + (a(n) % 2))
            a(4*n + 1) = a(2*n + (a(n) % 2))
            a(4*n + 2) = a(2*n + 1 - (a(n) % 2)) + a(n)
            a(4*n + 3) = a(2*n + (a(n) % 2)) + a(n)
        """)
        rep_14, st_14 = compile_meta_regular(b2_14, verify_length=10000)
        self.assertEqual(rep_14.k, 2)
        self.assertEqual(rep_14.d, 5)
        self.assertEqual(st_14["mismatches"], 0)

        delayed = parse_meta_regular("""
            name: M2_S1_shift_in_diff
            base: 2
            modulus: 2
            init: [0, 1, 1, 0]
            n0: 1
            a(4*n) = a(2*n + (a(n) % 2))
            a(4*n + 1) = a(2*n + (a(n) % 2)) + 2*a(n + 1) + 1
            a(4*n + 2) = a(2*n + 1 - (a(n) % 2))
            a(4*n + 3) = a(2*n + 1 - (a(n) % 2)) + 2*a(n + 1) + 1
        """)
        rep_40, st_40 = compile_meta_regular(delayed, verify_length=10000)
        self.assertEqual(rep_40.k, 2)
        self.assertEqual(rep_40.d, 40)
        self.assertEqual(st_40["mismatches"], 0)

    def test_external_thue_morse_stern(self):
        # Thue-Morse DFAO
        tm = DFAO(q=2, n_states=2, init_state=0, transitions=[[0, 1], [1, 0]], outputs=[0, 1])
        rep_tm, st_tm = compile_external_switch_stern(tm, c1=1, d1=1, verify_length=4096)
        self.assertEqual(st_tm["mismatches"], 0)
        self.assertLessEqual(rep_tm.d, 15)

    def test_jsr_certification_b2_and_v1_and_w03(self):
        # W03
        w03 = parse_meta_regular("""
            name: W03
            base: 2
            modulus: 2
            init: [0, 1]
            n0: 1
            a(2*n) = a(n) + a(n + 1 - (a(n) % 2))
            a(2*n + 1) = 2*a(n) + a(n + 1 - (a(n) % 2))
        """)
        rep_w3, _ = compile_meta_regular(w03, verify_length=2048)
        cert_w3 = certify_jsr_polytope(rep_w3.matrices, max_smp_len=2)
        self.assertTrue(cert_w3.verified)
        self.assertAlmostEqual(cert_w3.dominant_rate_float, 3.0, places=9)

        # b2 -> ((5 + sqrt(17))/2)^(1/3)
        b2 = parse_meta_regular("""
            name: b2
            base: 2
            modulus: 2
            init: [0, 1]
            n0: 1
            a(2*n) = a(n)
            a(2*n + 1) = a(n) + a(n + 1 - (a(n) % 2))
        """)
        rep_b2, _ = compile_meta_regular(b2, verify_length=2048)
        cert_b2 = certify_jsr_polytope(rep_b2.matrices, max_smp_len=3)
        self.assertTrue(cert_b2.verified)
        self.assertEqual(cert_b2.dominant_D, 17)
        self.assertEqual(cert_b2.dominant_L, 3)
        self.assertTrue(verify_polytope_certificate(cert_b2))

        # V1_TM_Stern -> ((25 + sqrt(577))/2)^(1/4)
        v1 = parse_meta_regular("""
            name: V1_TM_Stern
            base: 2
            modulus: 2
            init: [0, 1]
            n0: 1
            a(2*n) = a(n)
            a(2*n + 1) = a(n) + 2*a(n + (a(n) % 2)) + 1
        """)
        rep_v1, _ = compile_meta_regular(v1, verify_length=2048)
        self.assertEqual(rep_v1.d, 5)
        cert_v1 = certify_jsr_polytope(rep_v1.matrices, max_smp_len=4)
        self.assertTrue(cert_v1.verified)
        self.assertEqual(cert_v1.dominant_D, 577)
        self.assertEqual(cert_v1.dominant_L, 4)

    def test_qext_arithmetic(self):
        x = QExt(Fraction(5, 2), Fraction(1, 2), 17)
        y = QExt(Fraction(5, 2), Fraction(-1, 2), 17)
        self.assertEqual(x * y, QExt(2, 0, 17))
        self.assertEqual(x / x, QExt(1, 0, 17))
        self.assertGreater(x, QExt(4, 0, 17))
        self.assertLess(y, QExt(1, 0, 17))

    def test_blackbox_prefix_rref_discovery(self):
        # Stern diatomic sequence
        s = [0] * 1024
        s[1] = 1
        for n in range(1, 512):
            s[2 * n] = s[n]
            s[2 * n + 1] = s[n] + s[n + 1]
        rep = discover_linear_rep_from_prefix(s, k=2, max_depth=6, window=32)
        self.assertIsNotNone(rep)
        assert rep is not None
        self.assertEqual(rep.d, 2)
        self.assertEqual(rep.eval_prefix(1024), s)


if __name__ == "__main__":
    unittest.main()

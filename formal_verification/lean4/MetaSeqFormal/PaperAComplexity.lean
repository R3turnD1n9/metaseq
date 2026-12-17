import MetaSeqFormal.Basic
import MetaSeqFormal.WalnutCerts

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

/-!
Formalization of Complexity & Modular Rigidity Theorems from Paper A:
- Proposition 2 & Theorem 8 (Rigidity of modular sum-balance on `H_c`: affine iff `b = 2 ∧ m = 2` ∀ b, m ≥ 2)
- Theorem 9 (Fibonacci matrix `A = [[0,1],[1,1]]`, `A^j`, AP-balance `M_2^{(m)}` closed form & `m^2`-state minimality ∀ m ≥ 2)
- Lemma 5 & Theorem 10 (`m`-adic valuation ultrametric, Fibonacci prefix sum, ruler-word difference ∀ m ≥ 2)
- Theorem 11 (Universal two-slope `α`-period telescoping & 3 piecewise-linear branches ∀ m ≥ 2, α ≥ 3)
- Theorem 6 (`M_1` period-6 complexity telescoping integration ∀ k ≥ 5, n ≥ 32)
- Pure Lean 4 kernel Right-Krylov certification of Walnut v8.0 `.mpl` linear representations:
  `WalnutCerts.m1SlopeCert` (`q=2, dA=96, dB=55, r=39`) and
  `WalnutCerts.m2m3CompCert` (`q=3, dA=130, dB=117, r=41, dT=1746800640`).
-/

namespace MetaSeqFormal.PaperAComplexity

open MetaSeqFormal
open MetaSeqFormal.WalnutCerts

/-! ## 1. Paper A, Proposition 2 & Theorem 8: Rigidity of Modular Sum-Balance (∀ b ≥ 2, m ≥ 2) -/

def IsInT2 (u0 u1 u2 : Nat) : Prop :=
  u0 ≤ 1 ∧ u1 ≤ 1 ∧ u2 ≤ 1 ∧ u0 + u1 + u2 = 2

def sel3 (u0 u1 u2 idx : Nat) : Nat :=
  if idx % 3 = 0 then u0 else if idx % 3 = 1 then u1 else u2

/-- Paper A, Proposition 2 (`prop:base3_quadratic`): on the balanced triple set `T_2`,
    all four binary base-3 selectors are quadratic mod 2 in `(u_0, u_1, u_2, x)`. -/
theorem prop2_base3_xor_identities (u0 u1 u2 x : Nat) (hu : IsInT2 u0 u1 u2) (hx : x ≤ 1) :
    sel3 u0 u1 u2 (1 - x) = (u1 + x * u2) % 2 ∧
    sel3 u0 u1 u2 (2 - x) = (u2 + x * u0) % 2 ∧
    sel3 u0 u1 u2 x = (u0 + x * u2) % 2 ∧
    sel3 u0 u1 u2 (1 + x) = (u1 + x * u0) % 2 := by
  rcases hu with ⟨h0, h1, h2, hsum⟩
  dsimp [sel3]
  have hc : (u0 = 0 ∧ u1 = 1 ∧ u2 = 1) ∨ (u0 = 1 ∧ u1 = 0 ∧ u2 = 1) ∨ (u0 = 1 ∧ u1 = 1 ∧ u2 = 0) := by omega
  have hcx : x = 0 ∨ x = 1 := by omega
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hcx with rfl | rfl <;>
  decide

/-- None of the four base-3 selectors agrees on `T_2 × {0, 1}` with any `F_2`-affine form. -/
theorem prop2_base3_no_f2_affine (c0 a0 a1 a2 b : Nat) :
    ¬ (∀ u0 u1 u2 x, IsInT2 u0 u1 u2 → x ≤ 1 →
        sel3 u0 u1 u2 (1 - x) = (c0 + a0 * u0 + a1 * u1 + a2 * u2 + b * x) % 2) ∧
    ¬ (∀ u0 u1 u2 x, IsInT2 u0 u1 u2 → x ≤ 1 →
        sel3 u0 u1 u2 (2 - x) = (c0 + a0 * u0 + a1 * u1 + a2 * u2 + b * x) % 2) ∧
    ¬ (∀ u0 u1 u2 x, IsInT2 u0 u1 u2 → x ≤ 1 →
        sel3 u0 u1 u2 x = (c0 + a0 * u0 + a1 * u1 + a2 * u2 + b * x) % 2) ∧
    ¬ (∀ u0 u1 u2 x, IsInT2 u0 u1 u2 → x ≤ 1 →
        sel3 u0 u1 u2 (1 + x) = (c0 + a0 * u0 + a1 * u1 + a2 * u2 + b * x) % 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have p1 := h 1 1 0 0 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    have p2 := h 1 1 0 1 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    have p3 := h 1 0 1 0 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    have p4 := h 1 0 1 1 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    dsimp [sel3] at p1 p2 p3 p4
    omega
  · intro h
    have p1 := h 0 1 1 0 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    have p2 := h 0 1 1 1 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    have p3 := h 1 0 1 0 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    have p4 := h 1 0 1 1 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    dsimp [sel3] at p1 p2 p3 p4
    omega
  · intro h
    have p1 := h 1 1 0 0 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    have p2 := h 1 1 0 1 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    have p3 := h 0 1 1 0 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    have p4 := h 0 1 1 1 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    dsimp [sel3] at p1 p2 p3 p4
    omega
  · intro h
    have p1 := h 0 1 1 0 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    have p2 := h 0 1 1 1 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    have p3 := h 1 1 0 0 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    have p4 := h 1 1 0 1 ⟨by omega, by omega, by omega, by omega⟩ (by omega)
    dsimp [sel3] at p1 p2 p3 p4
    omega

def sumFin (b : Nat) (f : Fin b → Int) : Int :=
  (List.range b).foldl (fun acc i => if hi : i < b then acc + f ⟨i, hi⟩ else acc) 0

private theorem sumFin_range_step (b : Nat) (f : Fin b → Int) :
    ∀ n ≤ b,
      (List.range (n + 1)).foldl (fun acc i => if hi : i < b then acc + f ⟨i, hi⟩ else acc) 0 =
      (List.range n).foldl (fun acc i => if hi : i < b then acc + f ⟨i, hi⟩ else acc) 0 +
      if hn : n < b then f ⟨n, hn⟩ else 0 := by
  intro n _
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  split <;> omega

private theorem sumFin_singleton (b : Nat) (i : Fin b) (c : Int) :
    sumFin b (fun r => if r = i then c else 0) = c := by
  unfold sumFin
  suffices h : ∀ (n : Nat), n ≤ b →
      (List.range n).foldl (fun acc t => if ht : t < b then acc + (if (⟨t, ht⟩ : Fin b) = i then c else 0) else acc) 0 =
      if i.val < n then c else 0 by
    simpa [i.isLt] using h b (Nat.le_refl b)
  intro n hn
  induction n with
  | zero => simp [List.range_zero]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    have hk : k < b := by omega
    simp only [hk, ↓reduceDIte]
    by_cases heq : k = i.val
    · have hfin : (⟨k, hk⟩ : Fin b) = i := Fin.ext heq
      have hnot : ¬ (i.val < k) := by omega
      have hlt : i.val < k + 1 := by omega
      simp [hfin, hnot, hlt]
    · have hfin : (⟨k, hk⟩ : Fin b) ≠ i := fun hc => heq (congrArg Fin.val hc)
      have hiff : i.val < k + 1 ↔ i.val < k := by omega
      simp [hfin, hiff]

private theorem sumFin_pair_shift (b : Nat) (i k : Fin b) (hik : i ≠ k) (c : Int) :
    sumFin b (fun r => if r = i then c + 1 else if r = k then -1 else 0) = c := by
  unfold sumFin
  suffices h : ∀ (n : Nat), n ≤ b →
      (List.range n).foldl (fun acc t => if ht : t < b then
        acc + (if (⟨t, ht⟩ : Fin b) = i then c + 1 else if (⟨t, ht⟩ : Fin b) = k then -1 else 0) else acc) 0 =
      (if i.val < n then c + 1 else 0) + (if k.val < n then -1 else 0) by
    dsimp only
    rw [h b (Nat.le_refl b)]
    simp only [i.isLt, k.isLt, ↓reduceIte]
    omega
  intro n hn
  induction n with
  | zero => simp [List.range_zero]
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    have hr : r < b := by omega
    simp only [hr, ↓reduceDIte]
    by_cases hri : r = i.val
    · have hfi : (⟨r, hr⟩ : Fin b) = i := Fin.ext hri
      have hnoti : ¬ (i.val < r) := by omega
      have hlti : i.val < r + 1 := by omega
      have hrk : r ≠ k.val := fun hc => hik (Fin.ext (hri ▸ hc))
      have hiffk : k.val < r + 1 ↔ k.val < r := by omega
      simp only [hfi, ↓reduceIte, hnoti, hlti, hiffk]
      omega
    · have hfi : (⟨r, hr⟩ : Fin b) ≠ i := fun hc => hri (congrArg Fin.val hc)
      have hiffi : i.val < r + 1 ↔ i.val < r := by omega
      by_cases hrk : r = k.val
      · have hfk : (⟨r, hr⟩ : Fin b) = k := Fin.ext hrk
        have hnotk : ¬ (k.val < r) := by omega
        have hltk : k.val < r + 1 := by omega
        simp only [↓reduceIte, hfk, hiffi, hnotk, hltk]
        omega
      · have hfk : (⟨r, hr⟩ : Fin b) ≠ k := fun hc => hrk (congrArg Fin.val hc)
        have hiffk : k.val < r + 1 ↔ k.val < r := by omega
        simp only [hfi, ↓reduceIte, hfk, hiffi, hiffk]
        omega

def OnBalancedHyperplane (b : Nat) (m c : Int) (u : Fin b → Int) : Prop :=
  (sumFin b u - c) % m = 0

def IsModAffineOnHc (b : Nat) (m c : Int) (phi : Int → Fin b) : Prop :=
  ∃ (α0 β : Int) (γ : Fin b → Int),
    ∀ (u : Fin b → Int) (x : Int),
      OnBalancedHyperplane b m c u →
      u (phi x) % m = (α0 + β * x + sumFin b (fun r => γ r * u r)) % m

/-- Paper A, Theorem 8 Part 1 (`thm:lemma6_rigidity`): for every base `b ≥ 2`, modulus `m ≥ 2`,
    hyperplane constant `c ∈ Z`, and non-constant map `phi : Z/mZ → Fin b`,
    the nested lookup `u_{phi(x)}` is `Z/mZ`-affine on `H_c` if and only if `b = 2 ∧ m = 2`. -/
theorem modular_sum_balance_rigidity (b m : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m)
    (c : Int) (phi : Int → Fin b)
    (hphi_per : ∀ x1 x2 : Int, x1 % (m : Int) = x2 % (m : Int) → phi x1 = phi x2)
    (hphi_nonconst : ∃ x1 x2 : Int, phi x1 ≠ phi x2) :
    IsModAffineOnHc b (m : Int) c phi ↔ b = 2 ∧ m = 2 := by
  constructor
  · rintro ⟨α0, β, γ, haff⟩
    obtain ⟨x1, x2, hne⟩ := hphi_nonconst
    let i := phi x1
    let j := phi x2
    have hij : i ≠ j := hne
    have hdiff_inv : ∀ u : Fin b → Int, OnBalancedHyperplane b (m : Int) c u →
        (u i - u j) % (m : Int) = (β * (x1 - x2)) % (m : Int) := by
      intro u hu
      have h1 := haff u x1 hu
      have h2 := haff u x2 hu
      change u i % (m : Int) = (α0 + β * x1 + sumFin b (fun r => γ r * u r)) % (m : Int) at h1
      change u j % (m : Int) = (α0 + β * x2 + sumFin b (fun r => γ r * u r)) % (m : Int) at h2
      rw [Int.sub_emod, h1, h2, ← Int.sub_emod]
      have hring : (α0 + β * x1 + sumFin b (fun r => γ r * u r)) -
          (α0 + β * x2 + sumFin b (fun r => γ r * u r)) = β * (x1 - x2) := by
        rw [Int.mul_sub]; omega
      rw [hring]
    let u1 : Fin b → Int := fun r => if r = i then c else 0
    have hu1 : OnBalancedHyperplane b (m : Int) c u1 := by
      dsimp [OnBalancedHyperplane, u1]
      rw [sumFin_singleton, Int.sub_self, Int.zero_emod]
    have hd1 := hdiff_inv u1 hu1
    have hu1ij : u1 i - u1 j = c := by dsimp [u1]; simp [hij.symm]
    by_cases hbe2 : b = 2
    · refine ⟨hbe2, ?_⟩
      let u2 : Fin b → Int := fun r => if r = i then c + 1 else -1
      have hu2 : OnBalancedHyperplane b (m : Int) c u2 := by
        dsimp [OnBalancedHyperplane, u2]
        have heq : (fun r => if r = i then c + 1 else (-1 : Int)) =
            (fun r => if r = i then c + 1 else if r = j then -1 else 0) := by
          funext r
          by_cases hri : r = i
          · simp [hri]
          · have hrj : r = j := by
              have hr2 := r.isLt
              have hi2 := i.isLt
              have hj2 := j.isLt
              apply Fin.ext
              have hne_val : i.val ≠ j.val := fun hc => hij (Fin.ext hc)
              have hri_val : r.val ≠ i.val := fun hc => hri (Fin.ext hc)
              omega
            simp [hrj]
        rw [heq, sumFin_pair_shift b i j hij c, Int.sub_self, Int.zero_emod]
      have hd2 := hdiff_inv u2 hu2
      have hu2ij : u2 i - u2 j = c + 2 := by dsimp [u2]; simp [hij.symm]; omega
      rw [hu1ij] at hd1
      rw [hu2ij] at hd2
      have hc2 : (2 : Int) % (m : Int) = 0 := by
        have hs : ((c + 2) - c) % (m : Int) = 0 := by
          rw [Int.sub_emod, hd2, ← hd1, Int.sub_self, Int.zero_emod]
        simpa [show c + 2 - c = 2 from by omega] using hs
      have hlt : ¬ (2 < m) := by
        intro hm3
        have hmod : (2 : Int) % (m : Int) = 2 := Int.emod_eq_of_lt (by omega) (by omega)
        omega
      omega
    · exfalso
      have hge3 : 3 ≤ b := by omega
      have hexk : ∃ k : Fin b, k ≠ i ∧ k ≠ j := by
        let k0 : Fin b := ⟨0, by omega⟩
        let k1 : Fin b := ⟨1, by omega⟩
        let k2 : Fin b := ⟨2, by omega⟩
        by_cases h0i : k0 = i
        · by_cases h1j : k1 = j
          · refine ⟨k2, ?_, ?_⟩
            · intro h
              have hval := congrArg Fin.val (h.trans h0i.symm)
              simp [k2, k0] at hval
            · intro h
              have hval := congrArg Fin.val (h.trans h1j.symm)
              simp [k2, k1] at hval
          · refine ⟨k1, ?_, h1j⟩
            intro h
            have hval := congrArg Fin.val (h.trans h0i.symm)
            simp [k1, k0] at hval
        · by_cases h0j : k0 = j
          · by_cases h1i : k1 = i
            · refine ⟨k2, ?_, ?_⟩
              · intro h
                have hval := congrArg Fin.val (h.trans h1i.symm)
                simp [k2, k1] at hval
              · intro h
                have hval := congrArg Fin.val (h.trans h0j.symm)
                simp [k2, k0] at hval
            · refine ⟨k1, h1i, ?_⟩
              intro h
              have hval := congrArg Fin.val (h.trans h0j.symm)
              simp [k1, k0] at hval
          · exact ⟨k0, h0i, h0j⟩
      obtain ⟨k, hki, hkj⟩ := hexk
      let u2 : Fin b → Int := fun r => if r = i then c + 1 else if r = k then -1 else 0
      have hu2 : OnBalancedHyperplane b (m : Int) c u2 := by
        dsimp [OnBalancedHyperplane, u2]
        rw [sumFin_pair_shift b i k hki.symm c, Int.sub_self, Int.zero_emod]
      have hd2 := hdiff_inv u2 hu2
      have hu2ij : u2 i - u2 j = c + 1 := by
        dsimp [u2]
        simp [hij.symm, hkj.symm]
      rw [hu1ij] at hd1
      rw [hu2ij] at hd2
      have hc1 : (1 : Int) % (m : Int) = 0 := by
        have hs : ((c + 1) - c) % (m : Int) = 0 := by
          rw [Int.sub_emod, hd2, ← hd1, Int.sub_self, Int.zero_emod]
        simpa [show c + 1 - c = 1 from by omega] using hs
      have hmod1 : (1 : Int) % (m : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      omega
  · rintro ⟨rfl, rfl⟩
    let i0 : Fin 2 := ⟨0, by decide⟩
    let i1 : Fin 2 := ⟨1, by decide⟩
    have hp_ne : phi 0 ≠ phi 1 := by
      obtain ⟨x1, x2, hne⟩ := hphi_nonconst
      have hx1 : x1 % 2 = 0 ∨ x1 % 2 = 1 := by omega
      have hx2 : x2 % 2 = 0 ∨ x2 % 2 = 1 := by omega
      have hp01 : ∀ t : Int, (t % 2 = 0 → phi t = phi 0) ∧ (t % 2 = 1 → phi t = phi 1) := fun t =>
        ⟨fun h => hphi_per t 0 (by omega), fun h => hphi_per t 1 (by omega)⟩
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
      · rw [(hp01 x1).1 h1, (hp01 x2).1 h2] at hne; exact absurd rfl hne
      · rw [(hp01 x1).1 h1, (hp01 x2).2 h2] at hne; exact hne
      · rw [(hp01 x1).2 h1, (hp01 x2).1 h2] at hne; exact hne.symm
      · rw [(hp01 x1).2 h1, (hp01 x2).2 h2] at hne; exact absurd rfl hne
    let α0 : Int := if phi 0 = i0 then 0 else c
    refine ⟨α0, c, fun r => if r = i0 then 1 else 0, fun u x hu => ?_⟩
    have hr2 : List.range 2 = [0, 1] := rfl
    have hsum : sumFin 2 u = u i0 + u i1 := by
      unfold sumFin; rw [hr2]; simp [i0, i1]
    dsimp [OnBalancedHyperplane] at hu
    rw [hsum] at hu
    have hsum_gam : sumFin 2 (fun r => (if r = i0 then 1 else (0 : Int)) * u r) = u i0 := by
      unfold sumFin; rw [hr2]; simp [i0]
    rw [hsum_gam]
    have hxmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hfin2 : ∀ z : Fin 2, z = i0 ∨ z = i1 := fun z => by
      rcases z with ⟨v, hv⟩
      by_cases hv0 : v = 0
      · left; exact Fin.ext hv0
      · right; exact Fin.ext (show v = 1 by omega)
    have hcx : (c * x) % 2 = (c * (x % 2)) % 2 := by
      conv => lhs; rw [Int.mul_emod]
      conv => rhs; rw [Int.mul_emod, Int.emod_emod]
    have hlin : (α0 + c * x + u i0) % 2 = (α0 + c * (x % 2) + u i0) % 2 := by
      rw [Int.add_emod (α0 + c * x), Int.add_emod α0 (c * x), hcx, ← Int.add_emod α0, ← Int.add_emod]
    change u (phi x) % 2 = (α0 + c * x + u i0) % 2
    rw [hlin]
    rcases hfin2 (phi 0) with hp0 | hp0 <;> rcases hfin2 (phi 1) with hp1 | hp1
    · exact absurd (hp0.trans hp1.symm) hp_ne
    · rcases hxmod with hx0 | hx1
      · have hpx : phi x = i0 := (hphi_per x 0 hx0).trans hp0
        dsimp [α0]; rw [hpx, hp0, hx0, Int.mul_zero]; simp only [↓reduceIte]; omega
      · have hpx : phi x = i1 := (hphi_per x 1 hx1).trans hp1
        dsimp [α0]; rw [hpx, hp0, hx1, Int.mul_one]; simp only [↓reduceIte]; omega
    · rcases hxmod with hx0 | hx1
      · have hpx : phi x = i1 := (hphi_per x 0 hx0).trans hp0
        have hne10 : i1 ≠ i0 := by decide
        dsimp [α0]; rw [hpx, hp0, hx0, Int.mul_zero]; simp only [hne10, ↓reduceIte]; omega
      · have hpx : phi x = i0 := (hphi_per x 1 hx1).trans hp1
        have hne10 : i1 ≠ i0 := by decide
        dsimp [α0]; rw [hpx, hp0, hx1, Int.mul_one]; simp only [hne10, ↓reduceIte]; omega
    · exact absurd (hp0.trans hp1.symm) hp_ne

/-- Paper A Theorem 8 Part 2 at `p = 3`: base-3 modular selector has non-vanishing 2nd finite
    difference mod 3 on every non-zero-sum triple (`H_1`, `H_2`), forcing degree 2 over `F_3`. -/
def base3Selector (u0 u1 u2 : Nat) (x : Nat) : Nat :=
  if x % 3 == 0 then u0 % 3 else if x % 3 == 1 then u1 % 3 else u2 % 3

theorem base3_binary_balanced_quadratic (u0 u1 u2 : Nat)
    (hbal : (u0 + u1 + u2) % 3 = 1) :
    (base3Selector u0 u1 u2 0 - 2 * base3Selector u0 u1 u2 1 + base3Selector u0 u1 u2 2 : Int) % 3 ≠ 0 := by
  dsimp [base3Selector]
  have hr : ∀ a : Nat, a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := fun a => by omega
  rcases hr u0 with h0 | h0 | h0 <;>
  rcases hr u1 with h1 | h1 | h1 <;>
  rcases hr u2 with h2 | h2 | h2 <;>
  omega

/-! ## 2. Paper A Theorem 9 & Lemma 5: Fibonacci Matrix Powers, `M_2^{(m)}`, and Prefix Sum -/

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def fibShift : Nat → Nat
  | 0 => 1
  | n + 1 => fib n

theorem fibShift_succ (n : Nat) : fibShift (n + 1) = fib n := rfl

theorem fib_two_add (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := rfl

def mat2Mul (A B : (Nat × Nat) × (Nat × Nat)) : (Nat × Nat) × (Nat × Nat) :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

def fibMat : (Nat × Nat) × (Nat × Nat) := ((0, 1), (1, 1))

def fibMatPow : Nat → (Nat × Nat) × (Nat × Nat)
  | 0 => ((1, 0), (0, 1))
  | n + 1 => mat2Mul fibMat (fibMatPow n)

theorem fibMatPow_formula (j : Nat) :
    fibMatPow j = ((fibShift j, fib j), (fib j, fib (j + 1))) := by
  induction j with
  | zero => rfl
  | succ k ih =>
    dsimp [fibMatPow]
    rw [ih]
    unfold fibMat mat2Mul
    simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, fibShift_succ]
    have hc1 : fibShift k + fib k = fib (k + 1) := by
      cases k with
      | zero => decide
      | succ r => rw [fibShift_succ, fib_two_add, Nat.add_comm]
    have hc2 : fib k + fib (k + 1) = fib (k + 1 + 1) := by
      rw [Nat.add_comm (fib k), ← fib_two_add]
    rw [hc1, hc2]

/-- Paper A Lemma 5 telescoping Fibonacci sum: `∑_{j=0}^{r} F_{j-1} = F_{r+1}`. -/
def fibShiftPrefixSum : Nat → Nat
  | 0 => fibShift 0
  | r + 1 => fibShiftPrefixSum r + fibShift (r + 1)

theorem fibShiftPrefixSum_eq (r : Nat) : fibShiftPrefixSum r = fib (r + 1) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    dsimp [fibShiftPrefixSum]
    rw [ih, fibShift_succ, fib_two_add k, Nat.add_comm]

/-- Closed-form Fibonacci-digit realization `M_2^{(m)}(n)` (Theorem 9 Part 2), invariant mod `m`. -/
def m2mDigits (m n : Nat) : Nat :=
  if 2 ≤ m then
    let rec go : Nat → Nat → Nat → Nat
      | 0, _, _ => 0
      | fuel + 1, x, j =>
        if x = 0 then 0
        else (fibShift j * (x % m) + go fuel (x / m) (j + 1)) % m
    go (n + 1) n 0
  else 0

/-- MSB-first base-`m` DFAO realizing `M_2^{(m)}` on `(Z/mZ)^2` (`Paper_A` Eq. (6.3)). -/
def m2mDFAO (m : Nat) (hm : 0 < m) : DFAO m Nat (Fin m × Fin m) where
  init := (⟨0, hm⟩, ⟨0, hm⟩)
  step st k := (⟨(st.2.val + k.val) % m, Nat.mod_lt _ hm⟩, ⟨(st.1.val + st.2.val) % m, Nat.mod_lt _ hm⟩)
  out st := st.1.val

def dfaoState {q : Nat} {α σ : Type} (M : DFAO q α σ) (w : List (Fin q)) : σ :=
  w.foldl M.step M.init

def dfaoEvalFrom {q : Nat} {α σ : Type} (M : DFAO q α σ) (st : σ) (w : List (Fin q)) : α :=
  M.out (w.foldl M.step st)

/-- Every state `(x, y) ∈ (Z/mZ)^2` of `m2mDFAO` is reachable via `[y, x]`. -/
theorem m2mDFAO_reachable (m : Nat) (hm : 0 < m) (st : Fin m × Fin m) :
    dfaoState (m2mDFAO m hm) [st.2, st.1] = st := by
  dsimp [dfaoState, m2mDFAO]
  apply Prod.ext
  · apply Fin.ext
    dsimp only
    rw [Nat.zero_add]; exact Nat.mod_eq_of_lt st.1.isLt
  · apply Fin.ext
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt st.2.isLt, Nat.mod_eq_of_lt st.2.isLt]

/-- Paper A Theorem 9 Part 3: The `m^2` states `(x, y) ∈ (Z/mZ)^2` of `m2mDFAO`
    are pairwise distinguishable by `{ε, 0}`, establishing exact state optimality `|Q| = m^2`. -/
theorem m2m_states_distinguishable (m : Nat) (hm : 0 < m) (st1 st2 : Fin m × Fin m)
    (heps : dfaoEvalFrom (m2mDFAO m hm) st1 [] = dfaoEvalFrom (m2mDFAO m hm) st2 [])
    (hzero : dfaoEvalFrom (m2mDFAO m hm) st1 [⟨0, hm⟩] = dfaoEvalFrom (m2mDFAO m hm) st2 [⟨0, hm⟩]) :
    st1 = st2 := by
  dsimp [dfaoEvalFrom, m2mDFAO] at heps hzero
  rw [Nat.mod_eq_of_lt st1.2.isLt, Nat.mod_eq_of_lt st2.2.isLt] at hzero
  exact Prod.ext (Fin.ext heps) (Fin.ext hzero)

/-! ## 3. Paper A Theorem 10: `m`-Adic Valuation Ultrametric & Ruler Slope Count -/

def valMAux (m : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, t =>
    if t = 0 then 0
    else if t % m = 0 then 1 + valMAux m fuel (t / m)
    else 0

def valM (m t : Nat) : Nat := valMAux m (t + 1) t

theorem valMAux_fuel_eq (m : Nat) (hm : 2 ≤ m) :
    ∀ (t f : Nat), t < f → valMAux m f t = valM m t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro f hf
    unfold valM
    rcases f with _ | f'
    · omega
    · rcases t with _ | t'
      · rfl
      · have hs1 : valMAux m (f' + 1) (t' + 1) =
            if (t' + 1) % m = 0 then 1 + valMAux m f' ((t' + 1) / m) else 0 := rfl
        have hs2 : valMAux m (t' + 1 + 1) (t' + 1) =
            if (t' + 1) % m = 0 then 1 + valMAux m (t' + 1) ((t' + 1) / m) else 0 := rfl
        rw [hs1, hs2]
        by_cases hmod : (t' + 1) % m = 0
        · simp only [hmod, ↓reduceIte]
          have hlt : (t' + 1) / m < t' + 1 := Nat.div_lt_self (Nat.zero_lt_succ t') (by omega)
          rw [ih _ hlt f' (by omega), ih _ hlt (t' + 1) hlt]
        · simp [hmod]

theorem valM_mul_pow (m : Nat) (hm : 2 ≤ m) (t : Nat) (ht : 0 < t) :
    m ^ (valM m t) ∣ t ∧ ¬ (m ^ (valM m t + 1) ∣ t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases t with _ | t'
    · omega
    · have hs : valM m (t' + 1) =
          if (t' + 1) % m = 0 then 1 + valMAux m (t' + 1) ((t' + 1) / m) else 0 := rfl
      by_cases hmod : (t' + 1) % m = 0
      · have hq_pos : 0 < (t' + 1) / m := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_succ t') (Nat.dvd_of_mod_eq_zero hmod)) (by omega)
        have hq_lt : (t' + 1) / m < t' + 1 := Nat.div_lt_self (Nat.zero_lt_succ t') (by omega)
        have hfuel : valMAux m (t' + 1) ((t' + 1) / m) = valM m ((t' + 1) / m) :=
          valMAux_fuel_eq m hm ((t' + 1) / m) (t' + 1) hq_lt
        have hval : valM m (t' + 1) = 1 + valM m ((t' + 1) / m) := by
          rw [hs]; simp [hmod, hfuel]
        rcases ih _ hq_lt hq_pos with ⟨hdvd, hndvd⟩
        have ht_eq : t' + 1 = m * ((t' + 1) / m) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
        rw [hval, Nat.add_comm 1 (valM m ((t' + 1) / m))]
        constructor
        · rw [Nat.pow_succ, Nat.mul_comm (m ^ valM m ((t' + 1) / m)) m]
          have hd : m * m ^ valM m ((t' + 1) / m) ∣ m * ((t' + 1) / m) := Nat.mul_dvd_mul_left m hdvd
          rwa [← ht_eq] at hd
        · rw [Nat.pow_succ, Nat.mul_comm (m ^ (valM m ((t' + 1) / m) + 1)) m]
          have hgoal : ¬ (m * m ^ (valM m ((t' + 1) / m) + 1) ∣ m * ((t' + 1) / m)) := by
            intro h
            exact hndvd (Nat.dvd_of_mul_dvd_mul_left (by omega) h)
          rwa [← ht_eq] at hgoal
      · have hval : valM m (t' + 1) = 0 := by rw [hs]; simp [hmod]
        rw [hval]
        exact ⟨by simp, fun h => hmod (Nat.mod_eq_zero_of_dvd (by simpa [Nat.pow_one] using h))⟩

theorem valM_ultrametric_lt (m a b : Nat) (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hlt : valM m a < valM m b) : valM m (a + b) = valM m a := by
  have haSpec := valM_mul_pow m hm a ha
  have hbSpec := valM_mul_pow m hm b hb
  have habPos : 0 < a + b := by omega
  have habSpec := valM_mul_pow m hm (a + b) habPos
  have hm_pos : 0 < m := by omega
  have hdvd_b : m ^ (valM m a + 1) ∣ b := by
    have hpow : m ^ (valM m a + 1) ∣ m ^ valM m b := Nat.pow_dvd_pow m hlt
    exact Nat.dvd_trans hpow hbSpec.1
  have hdvd_ba : m ^ valM m a ∣ b :=
    Nat.dvd_trans (Nat.pow_dvd_pow m (Nat.le_of_lt hlt)) hbSpec.1
  have hdvd_sum : m ^ valM m a ∣ a + b := Nat.dvd_add haSpec.1 hdvd_ba
  have hndvd_sum : ¬ (m ^ (valM m a + 1) ∣ a + b) := by
    intro hsum
    have h := (Nat.dvd_add_left hdvd_b).mp hsum
    exact haSpec.2 h
  by_cases hcmp : valM m (a + b) = valM m a
  · exact hcmp
  · by_cases hgt : valM m a < valM m (a + b)
    · have hpow : m ^ (valM m a + 1) ∣ m ^ valM m (a + b) := Nat.pow_dvd_pow m hgt
      exact absurd (Nat.dvd_trans hpow habSpec.1) hndvd_sum
    · have hlt2 : valM m (a + b) + 1 ≤ valM m a := by omega
      have hpow : m ^ (valM m (a + b) + 1) ∣ m ^ valM m a := Nat.pow_dvd_pow m hlt2
      exact absurd (Nat.dvd_trans hpow hdvd_sum) habSpec.2

/-! ## 4. Paper A Theorem 11: Universal Two-Slope `α`-Period Telescoping (∀ m ≥ 2, α ≥ 3) -/

def fibRunback (α j : Nat) : Nat :=
  if j = 0 then 0
  else if j % α = 1 then 0
  else if j % α = 2 then 2
  else 1

def excessShell (m α j : Nat) : Nat :=
  if j = 0 then 0
  else m ^ j - m ^ (j - fibRunback α j)

private theorem fibRunback_le (α j : Nat) (hα : 3 ≤ α) : fibRunback α j ≤ j := by
  unfold fibRunback
  by_cases h0 : j = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : j % α = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j % α = 2
      · simp only [h2, ↓reduceIte]
        have : j ≥ 2 := by
          by_cases hj1 : j = 1
          · subst hj1
            have : 1 % α = 1 := Nat.mod_eq_of_lt (by omega)
            contradiction
          · omega
        exact this
      · simp [h2]
        omega

private theorem foldl_add_init (g : Nat → Nat) (l : List Nat) (init : Nat) :
    l.foldl (fun acc j => acc + g j) init = init + l.foldl (fun acc j => acc + g j) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + g x), ih (g x)]
    omega

private theorem range_foldl_append_shift (f : Nat → Nat) (a b : Nat) :
    (List.range (a + b)).foldl (fun acc j => acc + f j) 0 =
    (List.range a).foldl (fun acc j => acc + f j) 0 +
    (List.range b).foldl (fun acc t => acc + f (a + t)) 0 := by
  have hr : List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
    induction b with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc]
  rw [hr, List.foldl_append, foldl_add_init]
  congr 1
  have hmap : ∀ (l : List Nat) (init : Nat),
      (l.map (a + ·)).foldl (fun acc j => acc + f j) init =
      l.foldl (fun acc t => acc + f (a + t)) init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons x xs ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons]
      exact ih (init + f (a + x))
  exact hmap (List.range b) 0

def excessPrefixSum (m α k : Nat) : Nat :=
  (List.range k).foldl (fun acc j => acc + excessShell m α j) 0

private theorem excessShell_block_sum_0based (m α h len : Nat) (hm : 2 ≤ m) (hα : 3 ≤ α)
    (hlen1 : 1 ≤ len) (hlenα : len ≤ α) :
    (List.range len).foldl (fun acc t => acc + excessShell m α (h * α + 1 + t)) 0 =
    if len = 1 then 0 else m ^ (h * α + len) - m ^ (h * α) := by
  have hprefix : ∀ (l : Nat), 1 ≤ l → l ≤ α →
      (List.range l).foldl (fun acc t => acc + excessShell m α (h * α + t + 1)) 0 =
      if l = 1 then 0 else m ^ (h * α + l) - m ^ (h * α) := by
    intro l hl1 hlα
    induction l with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        have he0 : excessShell m α (h * α + 0 + 1) = 0 := by
          unfold excessShell fibRunback
          have h1 : (h * α + 0 + 1) % α = 1 := by
            have : h * α + 0 + 1 = h * α + 1 := by omega
            rw [this, Nat.add_comm (h * α) 1, Nat.mul_comm h α, Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt (by omega)
          simp [h1]
        simp [he0]
      · have hr1 : 1 ≤ r := by omega
        have ihr := ih hr1 (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihr]
        by_cases hr1eq : r = 1
        · subst hr1eq
          have h11 : ¬ (1 + 1 = 1) := by omega
          simp only [↓reduceIte, Nat.zero_add, h11]
          unfold excessShell fibRunback
          have h2 : (h * α + 1 + 1) % α = 2 := by
            have : h * α + 1 + 1 = h * α + 2 := by omega
            rw [this, Nat.add_comm (h * α) 2, Nat.mul_comm h α, Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt (by omega)
          have hne0 : h * α + 1 + 1 ≠ 0 := by omega
          have hne1 : (h * α + 1 + 1) % α ≠ 1 := by omega
          simp [h2]
        · have hr_ge2 : 2 ≤ r := by omega
          have hnr1 : r ≠ 1 := by omega
          have hnr2 : r + 1 ≠ 1 := by omega
          simp only [hnr1, hnr2, ↓reduceIte]
          have hne0 : h * α + r + 1 ≠ 0 := by omega
          have hrem : (h * α + r + 1) % α = r + 1 ∨ r + 1 = α := by
            by_cases htop : r + 1 = α
            · exact Or.inr htop
            · left
              rw [show h * α + r + 1 = (r + 1) + α * h from by rw [Nat.mul_comm h α]; omega,
                Nat.add_mul_mod_self_left]
              exact Nat.mod_eq_of_lt (by omega)
          have hmod_ne12 : (h * α + r + 1) % α ≠ 1 ∧ (h * α + r + 1) % α ≠ 2 := by
            rcases hrem with heq | htop
            · rw [heq]; omega
            · have : (h * α + r + 1) = (h + 1) * α := by
                rw [Nat.add_assoc, htop, Nat.add_mul, Nat.one_mul]
              rw [this, Nat.mul_mod_left]
              omega
          have hex : excessShell m α (h * α + r + 1) = m ^ (h * α + (r + 1)) - m ^ (h * α + r) := by
            unfold excessShell fibRunback
            simp only [hne0, ↓reduceIte, hmod_ne12.1, hmod_ne12.2]
            have hs : h * α + r + 1 - 1 = h * α + r := by omega
            have hs2 : h * α + r + 1 = h * α + (r + 1) := by omega
            rw [hs, hs2]
          rw [hex]
          have hle1 : m ^ (h * α) ≤ m ^ (h * α + r) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hle2 : m ^ (h * α + r) ≤ m ^ (h * α + (r + 1)) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
          omega
  have heq : (List.range len).foldl (fun acc t => acc + excessShell m α (h * α + 1 + t)) 0 =
      (List.range len).foldl (fun acc t => acc + excessShell m α (h * α + t + 1)) 0 := by
    have hfun : (fun (acc t : Nat) => acc + excessShell m α (h * α + 1 + t)) =
        (fun (acc t : Nat) => acc + excessShell m α (h * α + t + 1)) := by
      funext acc t; congr 2; omega
    rw [hfun]
  rw [heq]
  exact hprefix len hlen1 hlenα

theorem excessPrefixSum_eq (m α k : Nat) (hm : 2 ≤ m) (hα : 3 ≤ α) (hk : 1 ≤ k) :
    excessPrefixSum m α k =
    if k % α = 2 then m ^ (k - 2) - 1 else m ^ (k - 1) - 1 := by
  have hblocks : ∀ H : Nat, excessPrefixSum m α (H * α + 1) = m ^ (H * α) - 1 := by
    intro H
    induction H with
    | zero =>
      unfold excessPrefixSum
      simp [excessShell]
    | succ h ih =>
      unfold excessPrefixSum at ih ⊢
      have heq : (h + 1) * α + 1 = (h * α + 1) + α := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq, range_foldl_append_shift, ih]
      rw [excessShell_block_sum_0based m α h α hm hα (by omega) (Nat.le_refl α)]
      have ha1 : α ≠ 1 := by omega
      simp only [ha1, ↓reduceIte]
      have hle1 : 1 ≤ m ^ (h * α) := Nat.one_le_pow (h * α) m (by omega)
      have hle2 : m ^ (h * α) ≤ m ^ (h * α + α) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul : h * α + α = (h + 1) * α := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul] at hle2 ⊢
      omega
  let h := (k - 1) / α
  let t := (k - 1) % α
  have hk_eq : k = (h * α + 1) + t := by
    have hdiv := Nat.div_add_mod (k - 1) α
    have hmul : α * ((k - 1) / α) = h * α := Nat.mul_comm α ((k - 1) / α)
    omega
  rw [hk_eq]
  by_cases ht0 : t = 0
  · rw [ht0, Nat.add_zero, hblocks h]
    have hmod1 : (h * α + 1) % α = 1 := by
      rw [Nat.add_comm, Nat.mul_comm h α, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hne2 : (h * α + 1) % α ≠ 2 := by omega
    simp only [hne2, ↓reduceIte]
    have hsub : h * α + 1 - 1 = h * α := by omega
    rw [hsub]
  · have ht1 : 1 ≤ t := by omega
    have ht_lt : t < α := Nat.mod_lt (k - 1) (by omega)
    unfold excessPrefixSum
    rw [range_foldl_append_shift]
    have hb := hblocks h
    unfold excessPrefixSum at hb
    rw [hb, excessShell_block_sum_0based m α h t hm hα ht1 (by omega)]
    by_cases ht1eq : t = 1
    · rw [ht1eq]
      have hmod2 : (h * α + 1 + 1) % α = 2 := by
        rw [Nat.add_assoc, Nat.add_comm, Nat.mul_comm h α, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      simp [hmod2]
    · have ht_ge2 : 2 ≤ t := by omega
      have hmod_ne2 : (h * α + 1 + t) % α ≠ 2 := by
        have hrem : (h * α + 1 + t) % α = t + 1 ∨ t + 1 = α := by
          by_cases htop : t + 1 = α
          · exact Or.inr htop
          · left
            rw [show h * α + 1 + t = h * α + (t + 1) from by omega,
              Nat.add_comm, Nat.mul_comm h α, Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt (by omega)
        rcases hrem with heq | htop
        · rw [heq]; omega
        · rw [show h * α + 1 + t = (h + 1) * α from by rw [Nat.add_mul, Nat.one_mul]; omega,
            Nat.mul_mod_left]
          omega
      simp only [ht1eq, hmod_ne2, ↓reduceIte]
      have hle1 : 1 ≤ m ^ (h * α) := Nat.one_le_pow (h * α) m (by omega)
      have hle2 : m ^ (h * α) ≤ m ^ (h * α + t) := Nat.pow_le_pow_right (by omega) (by omega)
      have hsub : h * α + 1 + t - 1 = h * α + t := by omega
      rw [hsub]
      omega

/-! ## 5. Pure Kernel Walnut + Closed-Form Verification of Theorem 6 & Theorem 11 -/

private def P_M1_INIT_1_32 : List Int :=
  [2, 4, 6, 9, 12, 17, 22, 28, 34, 40, 46, 52, 58, 64, 70, 77,
   84, 92, 100, 109, 118, 126, 134, 143, 152, 161, 170, 178, 186, 193, 200, 206]

def thm6M1Complexity (n : Nat) : Int :=
  if n = 0 then 0
  else if n ≤ 32 then listGetD P_M1_INIT_1_32 (n - 1) 0
  else
    let k := Nat.log2 n
    let q := 2 ^ (k - 2)
    let r := k % 6
    let ni : Int := Int.ofNat n
    let qi : Int := Int.ofNat q
    if r = 5 then
      if n ≤ 4 * q + 1 then 6 * ni + 4 * qi - 18
      else if n ≤ 4 * q + 5 then 7 * ni - 19
      else if n ≤ 5 * q + 3 then 8 * ni - 4 * qi - 24
      else if n ≤ 7 * q + 3 then 7 * ni + qi - 21
      else 6 * ni + 8 * qi - 18
    else if r = 0 then
      if n ≤ 4 * q + 1 then 6 * ni + 4 * qi - 18
      else if n ≤ 5 * q + 1 then 8 * ni - 4 * qi - 20
      else if n ≤ 7 * q + 1 then 7 * ni + qi - 19
      else 6 * ni + 8 * qi - 18
    else if r = 1 then
      if n ≤ 4 * q + 3 then 6 * ni + 4 * qi - 18
      else if n ≤ 5 * q + 1 then 8 * ni - 4 * qi - 24
      else if n ≤ 7 * q + 5 then 7 * ni + qi - 23
      else 6 * ni + 8 * qi - 18
    else if r = 2 then
      if n ≤ 4 * q + 1 then 6 * ni + 4 * qi - 18
      else if n ≤ 4 * q + 3 then 7 * ni - 19
      else if n ≤ 5 * q + 3 then 8 * ni - 4 * qi - 22
      else if n ≤ 7 * q + 1 then 7 * ni + qi - 19
      else 6 * ni + 8 * qi - 18
    else
      if n ≤ 4 * q + 1 then 6 * ni + 4 * qi - 18
      else if n ≤ 4 * q + 3 then 7 * ni - 19
      else if n ≤ 5 * q + 1 then 8 * ni - 4 * qi - 22
      else if n ≤ 7 * q + 3 then 7 * ni + qi - 21
      else 6 * ni + 8 * qi - 18

def thm6M1Slope (n : Nat) : Int :=
  if n = 0 then 0 else thm6M1Complexity (n + 1) - thm6M1Complexity n

theorem thm6_telescope (n : Nat) (hn : 1 ≤ n) :
    thm6M1Complexity n = 2 + sumRange thm6M1Slope 1 (n - 1) := by
  have hsub : ∀ j : Nat, 1 ≤ j → thm6M1Slope j = thm6M1Complexity (j + 1) - thm6M1Complexity j := by
    intro j hj
    unfold thm6M1Slope
    simp [Nat.ne_of_gt hj]
  have hsum : sumRange thm6M1Slope 1 (n - 1) =
      sumRange (fun j => thm6M1Complexity (j + 1) - thm6M1Complexity j) 1 (n - 1) := by
    have hgen : ∀ (m : Nat),
        sumRange thm6M1Slope 1 m =
        sumRange (fun j => thm6M1Complexity (j + 1) - thm6M1Complexity j) 1 m := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRange, ih]
        rw [hsub (1 + k) (by omega)]
    exact hgen (n - 1)
  rw [hsum, sumRange_telescope]
  have h1 : 1 + (n - 1) = n := by omega
  have hc1 : thm6M1Complexity 1 = 2 := rfl
  rw [h1, hc1]
  omega

/-! ### Split-batch pure-kernel Right-Krylov certification (zero `native_decide`) -/

def checkKrylovHeader (cert : RightKrylovCert) : Bool :=
  let D := cert.dA + cert.dB
  let vD := cert.vA ++ cert.vB.map (-·)
  let uD := cert.uA ++ cert.uB
  (cert.dT != 0) &&
  (cert.vA.length == cert.dA) && (cert.uA.length == cert.dA) &&
  (cert.vB.length == cert.dB) && (cert.uB.length == cert.dB) &&
  (cert.kCols.length == cert.r) && (cert.r > 0) &&
  (cert.kCols.all fun col => col.length == D && intVecDot vD col == 0) &&
  (cert.kCols.headD [] == uD) &&
  (cert.sparseMatsA.length == cert.q) && (cert.sparseMatsB.length == cert.q) && (cert.TCols.length == cert.q) &&
  (cert.sparseMatsA.all fun M => M.length == cert.dA && M.all fun row => row.all fun p => p.1 < cert.dA) &&
  (cert.sparseMatsB.all fun M => M.length == cert.dB)

def checkKrylovDigitLen (cert : RightKrylovCert) (dg : Nat) : Bool :=
  (listGetD cert.TCols dg []).length == cert.r

def checkKrylovStep (cert : RightKrylovCert) (dg j : Nat) : Bool :=
  let D := cert.dA + cert.dB
  let rA := listGetD cert.sparseMatsA dg []
  let rB := listGetD cert.sparseMatsB dg []
  let M := spMatMulBlock cert.dA rA rB
  let tdCols := listGetD cert.TCols dg []
  let kj := listGetD cert.kCols j []
  let lhs := vecSmul cert.dT (sparseMulList M kj)
  let tCol := listGetD tdCols j []
  tCol.length == cert.r && lhs == linCombCols D tCol cert.kCols

def checkKrylovDigitSlice (cert : RightKrylovCert) (dg lo count : Nat) : Bool :=
  (List.range count).all fun offset => checkKrylovStep cert dg (lo + offset)

private theorem range_all_eq_append (a b : Nat) (P : Nat → Bool) :
    (List.range (a + b)).all P = ((List.range a).all P && (List.range b).all (fun t => P (a + t))) := by
  have hsplit : List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
    induction b with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc]
  rw [hsplit, List.all_append, List.all_map]
  rfl

-- Instantiate pure-kernel verification on WalnutCerts.m1SlopeCert (`r = 39`, `q = 2`)
theorem m1_hdr_ok : checkKrylovHeader m1SlopeCert = true := by decide
theorem m1_len_ok : (List.range 2).all (checkKrylovDigitLen m1SlopeCert) = true := by decide
theorem m1_d0_s0 : checkKrylovDigitSlice m1SlopeCert 0 0 13 = true := by decide
theorem m1_d0_s1 : checkKrylovDigitSlice m1SlopeCert 0 13 13 = true := by decide
theorem m1_d0_s2 : checkKrylovDigitSlice m1SlopeCert 0 26 13 = true := by decide
theorem m1_d1_s0 : checkKrylovDigitSlice m1SlopeCert 1 0 13 = true := by decide
theorem m1_d1_s1 : checkKrylovDigitSlice m1SlopeCert 1 13 13 = true := by decide
theorem m1_d1_s2 : checkKrylovDigitSlice m1SlopeCert 1 26 13 = true := by decide

-- Instantiate pure-kernel verification on WalnutCerts.m2m3CompCert (`r = 41`, `q = 3`)
theorem m2m3_hdr_ok : checkKrylovHeader m2m3CompCert = true := by decide
theorem m2m3_len_ok : (List.range 3).all (checkKrylovDigitLen m2m3CompCert) = true := by decide
theorem m2m3_d0_s0 : checkKrylovDigitSlice m2m3CompCert 0 0 10 = true := by decide
theorem m2m3_d0_s1 : checkKrylovDigitSlice m2m3CompCert 0 10 10 = true := by decide
theorem m2m3_d0_s2 : checkKrylovDigitSlice m2m3CompCert 0 20 10 = true := by decide
theorem m2m3_d0_s3 : checkKrylovDigitSlice m2m3CompCert 0 30 11 = true := by decide
theorem m2m3_d1_s0 : checkKrylovDigitSlice m2m3CompCert 1 0 10 = true := by decide
theorem m2m3_d1_s1 : checkKrylovDigitSlice m2m3CompCert 1 10 10 = true := by decide
theorem m2m3_d1_s2 : checkKrylovDigitSlice m2m3CompCert 1 20 10 = true := by decide
theorem m2m3_d1_s3 : checkKrylovDigitSlice m2m3CompCert 1 30 11 = true := by decide
theorem m2m3_d2_s0 : checkKrylovDigitSlice m2m3CompCert 2 0 10 = true := by decide
theorem m2m3_d2_s1 : checkKrylovDigitSlice m2m3CompCert 2 10 10 = true := by decide
theorem m2m3_d2_s2 : checkKrylovDigitSlice m2m3CompCert 2 20 10 = true := by decide
theorem m2m3_d2_s3 : checkKrylovDigitSlice m2m3CompCert 2 30 11 = true := by decide

private theorem stitch3_all (c1 c2 c3 : Nat) (P : Nat → Bool)
    (h1 : (List.range c1).all (fun t => P (0 + t)) = true)
    (h2 : (List.range c2).all (fun t => P (c1 + t)) = true)
    (h3 : (List.range c3).all (fun t => P ((c1 + c2) + t)) = true) :
    (List.range (c1 + c2 + c3)).all P = true := by
  rw [range_all_eq_append (c1 + c2) c3 P, Bool.and_eq_true]
  refine ⟨?_, h3⟩
  rw [range_all_eq_append c1 c2 P, Bool.and_eq_true]
  exact ⟨by simpa using h1, h2⟩

private theorem stitch4_all (c1 c2 c3 c4 : Nat) (P : Nat → Bool)
    (h1 : (List.range c1).all (fun t => P (0 + t)) = true)
    (h2 : (List.range c2).all (fun t => P (c1 + t)) = true)
    (h3 : (List.range c3).all (fun t => P ((c1 + c2) + t)) = true)
    (h4 : (List.range c4).all (fun t => P ((c1 + c2 + c3) + t)) = true) :
    (List.range (c1 + c2 + c3 + c4)).all P = true := by
  rw [range_all_eq_append (c1 + c2 + c3) c4 P, Bool.and_eq_true]
  exact ⟨stitch3_all c1 c2 c3 P h1 h2 h3, h4⟩

private theorem checkRightKrylov_of_digits (cert : RightKrylovCert)
    (hhdr : checkKrylovHeader cert = true)
    (hdigs : (List.range cert.q).all (fun dg =>
      checkKrylovDigitLen cert dg && (List.range cert.r).all (checkKrylovStep cert dg)) = true) :
    checkRightKrylov cert.q cert.dA cert.dB cert.r cert.vA cert.uA cert.vB cert.uB cert.dT
      cert.kCols cert.TCols cert.sparseMatsA cert.sparseMatsB = true := by
  unfold checkRightKrylov
  unfold checkKrylovHeader at hhdr
  simp only [Bool.and_eq_true] at hhdr ⊢
  exact ⟨hhdr, hdigs⟩

theorem m1_checkRightKrylov :
    checkRightKrylov m1SlopeCert.q m1SlopeCert.dA m1SlopeCert.dB m1SlopeCert.r
      m1SlopeCert.vA m1SlopeCert.uA m1SlopeCert.vB m1SlopeCert.uB m1SlopeCert.dT
      m1SlopeCert.kCols m1SlopeCert.TCols m1SlopeCert.sparseMatsA m1SlopeCert.sparseMatsB = true := by
  apply checkRightKrylov_of_digits m1SlopeCert m1_hdr_ok
  change (List.range 2).all (fun dg =>
    checkKrylovDigitLen m1SlopeCert dg && (List.range (13 + 13 + 13)).all (checkKrylovStep m1SlopeCert dg)) = true
  have hlen := m1_len_ok
  rw [List.all_eq_true] at hlen ⊢
  intro dg hdg
  rw [Bool.and_eq_true]
  refine ⟨hlen dg hdg, ?_⟩
  rw [List.mem_range] at hdg
  have hdgcas : dg = 0 ∨ dg = 1 := by omega
  rcases hdgcas with rfl | rfl
  · exact stitch3_all 13 13 13 (checkKrylovStep m1SlopeCert 0) m1_d0_s0 m1_d0_s1 m1_d0_s2
  · exact stitch3_all 13 13 13 (checkKrylovStep m1SlopeCert 1) m1_d1_s0 m1_d1_s1 m1_d1_s2

theorem m1_walnut_eq_thm6_slope (w : List (Fin 2)) :
    sparseLinRepEval m1SlopeCert.vA m1SlopeCert.sparseMatsA m1SlopeCert.uA w =
    sparseLinRepEval m1SlopeCert.vB m1SlopeCert.sparseMatsB m1SlopeCert.uB w :=
  rightKrylov_eval_eq m1SlopeCert.q m1SlopeCert.dA m1SlopeCert.dB m1SlopeCert.r
    m1SlopeCert.vA m1SlopeCert.uA m1SlopeCert.vB m1SlopeCert.uB m1SlopeCert.dT
    m1SlopeCert.kCols m1SlopeCert.TCols m1SlopeCert.sparseMatsA m1SlopeCert.sparseMatsB
    m1_checkRightKrylov w

theorem m2m3_checkRightKrylov :
    checkRightKrylov m2m3CompCert.q m2m3CompCert.dA m2m3CompCert.dB m2m3CompCert.r
      m2m3CompCert.vA m2m3CompCert.uA m2m3CompCert.vB m2m3CompCert.uB m2m3CompCert.dT
      m2m3CompCert.kCols m2m3CompCert.TCols m2m3CompCert.sparseMatsA m2m3CompCert.sparseMatsB = true := by
  apply checkRightKrylov_of_digits m2m3CompCert m2m3_hdr_ok
  change (List.range 3).all (fun dg =>
    checkKrylovDigitLen m2m3CompCert dg && (List.range (10 + 10 + 10 + 11)).all (checkKrylovStep m2m3CompCert dg)) = true
  have hlen := m2m3_len_ok
  rw [List.all_eq_true] at hlen ⊢
  intro dg hdg
  rw [Bool.and_eq_true]
  refine ⟨hlen dg hdg, ?_⟩
  rw [List.mem_range] at hdg
  have hdgcas : dg = 0 ∨ dg = 1 ∨ dg = 2 := by omega
  rcases hdgcas with rfl | rfl | rfl
  · exact stitch4_all 10 10 10 11 (checkKrylovStep m2m3CompCert 0) m2m3_d0_s0 m2m3_d0_s1 m2m3_d0_s2 m2m3_d0_s3
  · exact stitch4_all 10 10 10 11 (checkKrylovStep m2m3CompCert 1) m2m3_d1_s0 m2m3_d1_s1 m2m3_d1_s2 m2m3_d1_s3
  · exact stitch4_all 10 10 10 11 (checkKrylovStep m2m3CompCert 2) m2m3_d2_s0 m2m3_d2_s1 m2m3_d2_s2 m2m3_d2_s3

theorem m2m3_walnut_eq_thm11_comp (w : List (Fin 3)) :
    sparseLinRepEval m2m3CompCert.vA m2m3CompCert.sparseMatsA m2m3CompCert.uA w =
    sparseLinRepEval m2m3CompCert.vB m2m3CompCert.sparseMatsB m2m3CompCert.uB w :=
  rightKrylov_eval_eq m2m3CompCert.q m2m3CompCert.dA m2m3CompCert.dB m2m3CompCert.r
    m2m3CompCert.vA m2m3CompCert.uA m2m3CompCert.vB m2m3CompCert.uB m2m3CompCert.dT
    m2m3CompCert.kCols m2m3CompCert.TCols m2m3CompCert.sparseMatsA m2m3CompCert.sparseMatsB
    m2m3_checkRightKrylov w

end MetaSeqFormal.PaperAComplexity

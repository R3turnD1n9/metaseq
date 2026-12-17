import MetaSeqFormal.Basic
import MetaSeqFormal.PaperAComplexity
import MetaSeqFormal.WalnutCertsCD

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

/-!
Formalization of Paper C Theorems 1–6:
- Theorem 1 (`thm:sum_bal_ab`): Binary sum-balanced abelian dichotomy (`ρ^ab(2m+1) ∈ {1,2}`,
  `ρ^ab(2m) ≤ 3`, constant-even-weight iff `2m`-periodic) and zero-carry base-3 abelian bound
  (`ρ^ab(L) ≤ 3` for all `L ≥ 1`).
- Theorem 2 (`thm:m2m_ab`): Cyclic AP-balanced block uniformity, universal full-coverage Parikh count
  identity `1 + ∑_{t=1}^{⌊m/2⌋} m(m+1-2t) = 1 + m⌊m²/4⌋`, and pure-kernel `decide` certification of
  the defective modulus `m = 8` (`Δ_8(c·8^e) = {0,1,2,4,6,7}`, dropping `129 → 113`) plus Table 1.
- Theorem 3 (`thm:unbounded_ab`): `w̄_3` extremal weight recurrences (`ρ^ab(2^e) = 2`,
  `Δ(4m+3) = 1 + Δ(m+1)`, envelope `⌊e/2⌋ + 2`) and `ā_2` 4-state 2-uniform morphism weight law
  (`W_e(3) = 0`, `W_e(1) = F_{e+1}`, `W_e(2) = F_{e+2}`).
- Theorem 4 (`thm:lucas_ap`): Generalized Lucas companion matrix `A_{P,Q}^j` power identity,
  degenerate `(m')^2`-state distinguishability on `(gℤ/mℤ)^2`, and universal base-`m` carry-telescope
  ruler difference law for all `m ≥ 2`, `P, Q, d ∈ ℤ`.
- Theorems 5 & 6 (`thm:c24_25`, `thm:c16_21`): Exact dyadic-shell perturbation boundary law,
  Cassaigne telescoping closed forms for `a_24`, `a_25`, `a_16`, `a_21`, and pure-kernel Walnut `.mpl`
  Right-Krylov certifications.
Zero `sorry`, zero `native_decide`.
-/

namespace MetaSeqFormal.PaperC

open MetaSeqFormal
open MetaSeqFormal.PaperAComplexity
open MetaSeqFormal.WalnutCerts
open MetaSeqFormal.WalnutCertsCD

/-! ## 1. Paper C, Theorem 1: Abelian Complexity of Sum-Balanced Sequences -/

def winSum (a : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => a i + winSum a (i + 1) L

theorem winSum_add (a : Nat → Nat) :
    ∀ (i L1 L2 : Nat), winSum a i (L1 + L2) = winSum a i L1 + winSum a (i + L1) L2 := by
  intro i L1 L2
  induction L1 generalizing i with
  | zero => simp [winSum]
  | succ k ih =>
    have hass : i + (k + 1) = (i + 1) + k := by omega
    simp only [Nat.succ_add, winSum]
    rw [ih (i + 1), hass]
    omega

theorem winSum_snoc (a : Nat → Nat) (i L : Nat) :
    winSum a i (L + 1) = winSum a i L + a (i + L) := by
  rw [winSum_add a i L 1]
  simp [winSum]

def IsBinarySumBalanced (a : Nat → Nat) : Prop :=
  (∀ n, a n ≤ 1) ∧ (∀ k, a (2 * k) + a (2 * k + 1) = 1)

theorem aligned_even_weight (a : Nat → Nat) (ha : IsBinarySumBalanced a) :
    ∀ k m : Nat, winSum a (2 * k) (2 * m) = m := by
  intro k m
  induction m generalizing k with
  | zero => rfl
  | succ r ih =>
    have h2 : 2 * (r + 1) = 2 + 2 * r := by omega
    rw [h2, winSum_add]
    have hpair : winSum a (2 * k) 2 = 1 := by
      simp [winSum, ha.2 k]
    have hnext : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [hpair, hnext, ih (k + 1)]
    omega

/-- Odd-length factor weights of any binary sum-balanced sequence lie in `{m, m+1}` (`ρ^ab(2m+1) ≤ 2`). -/
theorem sum_balanced_odd_weights (a : Nat → Nat) (ha : IsBinarySumBalanced a) :
    ∀ i m : Nat, m ≤ winSum a i (2 * m + 1) ∧ winSum a i (2 * m + 1) ≤ m + 1 := by
  intro i m
  by_cases hp : i % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
    subst hk
    rw [winSum_snoc, aligned_even_weight a ha k m]
    have hb := ha.1 (2 * k + 2 * m)
    omega
  · obtain ⟨k, hk⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
    subst hk
    have h2 : 2 * m + 1 = 1 + 2 * m := by omega
    rw [h2, winSum_add]
    have h1 : winSum a (2 * k + 1) 1 = a (2 * k + 1) := by simp [winSum]
    have hnext : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h1, hnext, aligned_even_weight a ha (k + 1) m]
    have hb := ha.1 (2 * k + 1)
    omega

/-- Even-length factor weights of any binary sum-balanced sequence lie in `{m-1, m, m+1}` (`ρ^ab(2m) ≤ 3`). -/
theorem sum_balanced_even_weights (a : Nat → Nat) (ha : IsBinarySumBalanced a) :
    ∀ i m : Nat, 1 ≤ m → m - 1 ≤ winSum a i (2 * m) ∧ winSum a i (2 * m) ≤ m + 1 := by
  intro i m hm
  by_cases hp : i % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
    subst hk
    rw [aligned_even_weight a ha k m]
    omega
  · obtain ⟨k, hk⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
    subst hk
    have h2 : 2 * m = 1 + (2 * (m - 1) + 1) := by omega
    rw [h2, winSum_add]
    have h1 : winSum a (2 * k + 1) 1 = a (2 * k + 1) := by simp [winSum]
    have hnext : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h1, hnext]
    have hodd := sum_balanced_odd_weights a ha (2 * (k + 1)) (m - 1)
    have hb := ha.1 (2 * k + 1)
    omega

/-- Even-length abelian complexity dichotomy: if `winSum a i (2*m)` takes only one value,
    then `a` is `2*m`-periodic. -/
theorem even_weight_const_imp_periodic (a : Nat → Nat) (m : Nat) (hm : 1 ≤ m)
    (hconst : ∀ i, winSum a i (2 * m) = m) :
    ∀ i, a (i + 2 * m) = a i := by
  intro i
  have hi := hconst i
  have hs := hconst (i + 1)
  obtain ⟨r, hr⟩ : ∃ r, 2 * m = r + 1 := ⟨2 * m - 1, by omega⟩
  have h1 : winSum a i (2 * m) = a i + winSum a (i + 1) r := by
    rw [hr]; rfl
  have h2 : winSum a (i + 1) (2 * m) = winSum a (i + 1) r + a (i + 2 * m) := by
    have hstep : winSum a (i + 1) (r + 1) = winSum a (i + 1) r + a (i + 1 + r) := winSum_snoc a (i + 1) r
    have hass : i + 1 + r = i + (r + 1) := by omega
    rw [hr, hstep, hass]
  omega

def IsBase3ZeroCarryBalanced (a : Nat → Nat) : Prop :=
  (∀ n, a n ≤ 1) ∧ (∀ k, a (3 * k) + a (3 * k + 1) + a (3 * k + 2) = 2)

theorem aligned_triple_weight (a : Nat → Nat) (ha : IsBase3ZeroCarryBalanced a) :
    ∀ k q : Nat, winSum a (3 * k) (3 * q) = 2 * q := by
  intro k q
  induction q generalizing k with
  | zero => rfl
  | succ r ih =>
    have h3 : 3 * (r + 1) = 3 + 3 * r := by omega
    rw [h3, winSum_add]
    have htri : winSum a (3 * k) 3 = 2 := by
      have hidx : 3 * k + 1 + 1 = 3 * k + 2 := by omega
      have ht : winSum a (3 * k) 3 = a (3 * k) + (a (3 * k + 1) + a (3 * k + 2)) := by
        simp [winSum]
      rw [ht]
      have hk2 := ha.2 k
      omega
    have hnext : 3 * k + 3 = 3 * (k + 1) := by omega
    rw [htri, hnext, ih (k + 1)]
    omega

/-- Theorem 1 Part 2 (`thm:sum_bal_ab`): for every zero-carry base-3 balanced sequence
    and every length `L ≥ 1`, all factor weights `winSum a i L` lie in at most three
    consecutive integers `[lo, lo + 2]`, so `ρ^ab(L) ≤ 3` for all `L ≥ 1`. -/
theorem base3_balanced_weight_interval_le_3 (a : Nat → Nat) (ha : IsBase3ZeroCarryBalanced a) :
    ∀ L : Nat, 1 ≤ L → ∃ lo : Nat, ∀ i : Nat, lo ≤ winSum a i L ∧ winSum a i L ≤ lo + 2 := by
  intro L hL
  let q := L / 3
  let r := L % 3
  have hLr : L = 3 * q + r := by omega
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hmod3 : ∀ i : Nat, i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := fun i => by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · -- L = 3q with q >= 1; weights lie in [2q - 1, 2q + 1]
    have hq1 : 1 ≤ q := by omega
    refine ⟨2 * q - 1, fun i => ?_⟩
    have hLq : L = 3 * q := by omega
    rw [hLq]
    rcases hmod3 i with hm0 | hm1 | hm2
    · obtain ⟨k, rfl⟩ : ∃ k, i = 3 * k := ⟨i / 3, by omega⟩
      rw [aligned_triple_weight a ha k q]; omega
    · obtain ⟨k, rfl⟩ : ∃ k, i = 3 * k + 1 := ⟨i / 3, by omega⟩
      have hsplit : 3 * q = 2 + (3 * (q - 1) + 1) := by omega
      rw [hsplit, winSum_add]
      have hpre : winSum a (3 * k + 1) 2 = a (3 * k + 1) + a (3 * k + 2) := by simp [winSum]
      have hidx : 3 * k + 1 + 2 = 3 * (k + 1) := by omega
      rw [hpre, hidx, winSum_snoc, aligned_triple_weight a ha (k + 1) (q - 1)]
      have hb0 := ha.1 (3 * k)
      have hsum := ha.2 k
      have hlast := ha.1 (3 * (k + 1) + 3 * (q - 1))
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, i = 3 * k + 2 := ⟨i / 3, by omega⟩
      have hsplit : 3 * q = 1 + (3 * (q - 1) + 2) := by omega
      rw [hsplit, winSum_add]
      have h1 : winSum a (3 * k + 2) 1 = a (3 * k + 2) := by simp [winSum]
      have hidx : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
      have htail : 3 * (q - 1) + 2 = 3 * (q - 1) + 2 := rfl
      rw [h1, hidx, winSum_add, aligned_triple_weight a ha (k + 1) (q - 1)]
      have h2 : winSum a (3 * (k + 1) + 3 * (q - 1)) 2 =
          a (3 * (k + q)) + a (3 * (k + q) + 1) := by
        have hx1 : 3 * (k + 1) + 3 * (q - 1) = 3 * (k + q) := by omega
        simp [winSum, hx1]
      rw [h2]
      have hb1 := ha.1 (3 * k + 2)
      have hb2 := ha.1 (3 * (k + q) + 2)
      have hsum2 := ha.2 (k + q)
      omega
  · -- L = 3q + 1; weights ALWAYS lie in [2q, 2q + 2]!
    by_cases hq0 : q = 0
    · have hL1 : L = 1 := by omega
      rw [hL1]
      refine ⟨0, fun i => ?_⟩
      have hw : winSum a i 1 = a i := by simp [winSum]
      have hb := ha.1 i
      rw [hw]; omega
    · have hq1 : 1 ≤ q := by omega
      refine ⟨2 * q, fun i => ?_⟩
      have hLq : L = 3 * q + 1 := by omega
      rw [hLq]
      rcases hmod3 i with hm0 | hm1 | hm2
      · obtain ⟨k, rfl⟩ : ∃ k, i = 3 * k := ⟨i / 3, by omega⟩
        rw [winSum_snoc, aligned_triple_weight a ha k q]
        have hb := ha.1 (3 * k + 3 * q)
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = 3 * k + 1 := ⟨i / 3, by omega⟩
        have hsplit : 3 * q + 1 = 2 + (3 * (q - 1) + 2) := by omega
        rw [hsplit, winSum_add]
        have hpre : winSum a (3 * k + 1) 2 = a (3 * k + 1) + a (3 * k + 2) := by simp [winSum]
        have hidx : 3 * k + 1 + 2 = 3 * (k + 1) := by omega
        rw [hpre, hidx, winSum_add, aligned_triple_weight a ha (k + 1) (q - 1)]
        have h2 : winSum a (3 * (k + 1) + 3 * (q - 1)) 2 =
            a (3 * (k + q)) + a (3 * (k + q) + 1) := by
          have hx1 : 3 * (k + 1) + 3 * (q - 1) = 3 * (k + q) := by omega
          have hx2 : 3 * (k + 1) + 3 * (q - 1) + 1 = 3 * (k + q) + 1 := by omega
          simp [winSum, hx1]
        rw [h2]
        have hb0 := ha.1 (3 * k)
        have hs0 := ha.2 k
        have hbn := ha.1 (3 * (k + q) + 2)
        have hsn := ha.2 (k + q)
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = 3 * k + 2 := ⟨i / 3, by omega⟩
        have hsplit : 3 * q + 1 = 1 + 3 * q := by omega
        rw [hsplit, winSum_add]
        have h1 : winSum a (3 * k + 2) 1 = a (3 * k + 2) := by simp [winSum]
        have hidx : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
        rw [h1, hidx, aligned_triple_weight a ha (k + 1) q]
        have hb := ha.1 (3 * k + 2)
        omega
  · -- L = 3q + 2; weights ALWAYS lie in [2q, 2q + 2] (even for q = 0)!
    refine ⟨2 * q, fun i => ?_⟩
    have hLq : L = 3 * q + 2 := by omega
    rw [hLq]
    rcases hmod3 i with hm0 | hm1 | hm2
    · obtain ⟨k, rfl⟩ : ∃ k, i = 3 * k := ⟨i / 3, by omega⟩
      rw [winSum_add, aligned_triple_weight a ha k q]
      have h2 : winSum a (3 * k + 3 * q) 2 = a (3 * (k + q)) + a (3 * (k + q) + 1) := by
        have hx : 3 * k + 3 * q = 3 * (k + q) := by omega
        simp [winSum, hx]
      rw [h2]
      have hbn := ha.1 (3 * (k + q) + 2)
      have hsn := ha.2 (k + q)
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, i = 3 * k + 1 := ⟨i / 3, by omega⟩
      have hsplit : 3 * q + 2 = 2 + 3 * q := by omega
      rw [hsplit, winSum_add]
      have hpre : winSum a (3 * k + 1) 2 = a (3 * k + 1) + a (3 * k + 2) := by simp [winSum]
      have hidx : 3 * k + 1 + 2 = 3 * (k + 1) := by omega
      rw [hpre, hidx, aligned_triple_weight a ha (k + 1) q]
      have hb0 := ha.1 (3 * k)
      have hs0 := ha.2 k
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, i = 3 * k + 2 := ⟨i / 3, by omega⟩
      have hsplit : 3 * q + 2 = 1 + (3 * q + 1) := by omega
      rw [hsplit, winSum_add]
      have h1 : winSum a (3 * k + 2) 1 = a (3 * k + 2) := by simp [winSum]
      have hidx : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
      rw [h1, hidx, winSum_snoc, aligned_triple_weight a ha (k + 1) q]
      have hb1 := ha.1 (3 * k + 2)
      have hb2 := ha.1 (3 * (k + 1) + 3 * q)
      omega

/-! ## 2. Paper C, Theorem 2: Parikh Decomposition & Defective Modulus `m = 8` of `M_2^{(m)}` -/

def IsCyclicAPBalanced (m : Nat) (a : Nat → Nat) : Prop :=
  ∀ k r : Nat, r < m → a (m * k + r) = (a (m * k) + r) % m

theorem cyclic_block_hits_all (m : Nat) (hm : 2 ≤ m) (a : Nat → Nat)
    (ha : IsCyclicAPBalanced m a) (k c : Nat) (hc : c < m) :
    ∃ r : Nat, r < m ∧ a (m * k + r) = c := by
  let x := a (m * k) % m
  let r := (m + c - x) % m
  have hxm : x < m := Nat.mod_lt _ (by omega)
  have hrm : r < m := Nat.mod_lt _ (by omega)
  refine ⟨r, hrm, ?_⟩
  rw [ha k r hrm]
  have hxmod : (a (m * k) + r) % m = (x + r) % m := by
    have ha1 : a (m * k) = m * (a (m * k) / m) + x := (Nat.div_add_mod (a (m * k)) m).symm
    have ha2 : a (m * k) + r = (x + r) + m * (a (m * k) / m) := by omega
    rw [ha2, Nat.add_mul_mod_self_left]
  rw [hxmod]
  by_cases hcx : c ≥ x
  · have hrc : r = c - x := by
      dsimp [r]
      have hm1 : m + c - x = m + (c - x) := by omega
      rw [hm1, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hrc]
    have hxsum : x + (c - x) = c := by omega
    rw [hxsum, Nat.mod_eq_of_lt hc]
  · have hrc : r = m + c - x := by
      dsimp [r]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hrc]
    have hxsum : x + (m + c - x) = m + c := by omega
    rw [hxsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hc]

def arcSumAux (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => arcSumAux m k + m * (m + 1 - 2 * (k + 1))

private theorem arcSumAux_eq (m : Nat) :
    ∀ k : Nat, k ≤ m / 2 → arcSumAux m k = m * (k * (m - k)) := by
  intro k
  induction k with
  | zero => intro _; simp [arcSumAux]
  | succ r ih =>
    intro hr
    simp only [arcSumAux]
    rw [ih (by omega)]
    rw [← Nat.mul_add]
    congr 1
    let a := m - (r + 1)
    have ha : m - r = a + 1 := by omega
    have hrle : r ≤ a := by omega
    have hstep : m + 1 - 2 * (r + 1) = a - r := by omega
    rw [ha, hstep, Nat.mul_succ, Nat.add_assoc]
    have hka : r + (a - r) = a := by omega
    rw [hka, ← Nat.succ_mul]

private theorem half_prod_eq_sq_div4 (m : Nat) :
    (m / 2) * (m - m / 2) = (m * m) / 4 := by
  let q := m / 2
  have hm_cases : m = 2 * q ∨ m = 2 * q + 1 := by omega
  rcases hm_cases with hm | hm
  · have hqeq : m / 2 = q := rfl
    have hsub : m - q = q := by omega
    have heq : (2 * q) * (2 * q) = 4 * (q * q) := by
      rw [Nat.mul_assoc 2 q (2 * q), Nat.mul_left_comm q 2 q, ← Nat.mul_assoc]
    rw [hqeq, hsub, hm, heq, Nat.mul_div_right _ (by decide)]
  · have hqeq : m / 2 = q := rfl
    have hsub : m - q = q + 1 := by omega
    have heq : (2 * q + 1) * (2 * q + 1) = 4 * (q * (q + 1)) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h1 : (2 * q) * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc 2 q (2 * q), Nat.mul_left_comm q 2 q, ← Nat.mul_assoc]
      have h2 : q * (q + 1) = q * q + q := Nat.mul_succ q q
      omega
    rw [hqeq, hsub, hm, heq]
    omega

/-- Theorem 2 Part 2 (`eq:m2m_ab_r0`): exact closed-form two-arc summation
    `1 + ∑_{t=1}^{⌊m/2⌋} m(m - 2t + 1) = 1 + m⌊m²/4⌋` for every `m ≥ 2`. -/
theorem thm2_full_coverage_sum (m : Nat) :
    1 + arcSumAux m (m / 2) = 1 + m * ((m * m) / 4) := by
  rw [arcSumAux_eq m (m / 2) (Nat.le_refl _), half_prod_eq_sq_div4 m]

private def overlapAux (m a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => overlapAux m a k + m * (a + 1 - 2 * (k + 1))

private theorem overlapAux_eq (m a : Nat) :
    ∀ k : Nat, k ≤ a / 2 → overlapAux m a k = m * (k * (a - k)) := by
  intro k
  induction k with
  | zero => intro _; simp [overlapAux]
  | succ r ih =>
    intro hr
    simp only [overlapAux]
    rw [ih (by omega), ← Nat.mul_add]
    congr 1
    let u := a - (r + 1)
    have hu : a - r = u + 1 := by omega
    have hru : r ≤ u := by omega
    have hstep : a + 1 - 2 * (r + 1) = u - r := by omega
    rw [hu, hstep, Nat.mul_succ, Nat.add_assoc]
    have hkr : r + (u - r) = u := by omega
    rw [hkr, ← Nat.succ_mul]

private theorem two_add_mul_sq_id00 (b d : Nat) :
    2 + (2 * b + 1) * (2 * (b + d + 1) + 1) + 2 * ((d + 1) * (d + 1)) =
    2 * (b * (b + 1)) + (2 * ((b + d + 1) * (b + d + 1)) + 2 * (b + d + 1) + 3) := by
  have e1 : (2 * b + 1) * (2 * (b + d + 1) + 1) =
      4 * (b * b) + 4 * (b * d) + 8 * b + 2 * d + 3 := by
    have ha : 2 * (b + d + 1) + 1 = 2 * b + (2 * d + 3) := by omega
    rw [ha, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
    have hbb : (2 * b) * (2 * b) = 4 * (b * b) := by
      rw [Nat.mul_assoc 2 b (2 * b), Nat.mul_left_comm b 2 b, ← Nat.mul_assoc]
    have hbd2 : (2 * b) * (2 * d) = 4 * (b * d) := by
      rw [Nat.mul_assoc 2 b (2 * d), Nat.mul_left_comm b 2 d, ← Nat.mul_assoc]
    have hbd3 : (2 * b) * 3 = 6 * b := by omega
    rw [hbb, hbd2, hbd3]; omega
  have e2 : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have e3 : b * (b + 1) = b * b + b := by rw [Nat.mul_add, Nat.mul_one]
  have e4 : (b + d + 1) * (b + d + 1) = b * b + 2 * (b * d) + d * d + 2 * b + 2 * d + 1 := by
    have hx : b + d + 1 = b + (d + 1) := by omega
    rw [hx, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm (d + 1) b, Nat.mul_add, e2]
    omega
  rw [e1, e2, e3, e4]; omega

private theorem two_add_mul_sq_id01 (b d : Nat) :
    1 + b * (2 * (b + d) + 1) + d * (d + 1) =
    b * b + ((b + d) * (b + d) + (b + d) + 1) := by
  have e1 : b * (2 * (b + d) + 1) = 2 * (b * b) + 2 * (b * d) + b := by
    have ha : 2 * (b + d) + 1 = 2 * b + (2 * d + 1) := by omega
    rw [ha, Nat.mul_add, Nat.mul_add, Nat.mul_comm b (2 * b), Nat.mul_assoc 2 b b]
    rw [Nat.mul_comm b (2 * d), Nat.mul_assoc 2 d b, Nat.mul_comm d b]
    omega
  have e2 : d * (d + 1) = d * d + d := by rw [Nat.mul_add, Nat.mul_one]
  have e3 : (b + d) * (b + d) = b * b + 2 * (b * d) + d * d := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d b]; omega
  rw [e1, e2, e3]; omega

private theorem two_add_mul_sq_id10 (b d : Nat) :
    1 + (2 * b + 1) * (b + d + 1) + d * (d + 1) =
    (b + 1) * b + ((b + d + 1) * (b + d + 1) + 1) := by
  have e1 : (2 * b + 1) * (b + d + 1) = 2 * (b * b) + 2 * (b * d) + 3 * b + d + 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (2 * b) b,
      ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc 2 b b,
      Nat.mul_assoc 2 b d, Nat.mul_one]
    omega
  have e2 : d * (d + 1) = d * d + d := by rw [Nat.mul_add, Nat.mul_one]
  have e3 : (b + 1) * b = b * b + b := by rw [Nat.add_mul, Nat.one_mul]
  have e4 : (b + d + 1) * (b + d + 1) = b * b + 2 * (b * d) + d * d + 2 * b + 2 * d + 1 := by
    have hx : b + d + 1 = b + (d + 1) := by omega
    have ed : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [hx, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm (d + 1) b, Nat.mul_add, ed]
    omega
  rw [e1, e2, e3, e4]; omega

private theorem two_add_mul_sq_id11 (b d : Nat) :
    1 + 2 * (b + d + 1) * b + (d + 1) * (d + 1) =
    b * b + ((b + d + 1) * (b + d + 1) + 1) := by
  have e1 : 2 * (b + d + 1) * b = 2 * (b * b) + 2 * (b * d) + 2 * b := by
    have h1 : 2 * (b + d + 1) = 2 * b + 2 * d + 2 := by omega
    rw [h1, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 b b, Nat.mul_assoc 2 d b, Nat.mul_comm d b]
  have e2 : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have e3 : (b + d + 1) * (b + d + 1) = b * b + 2 * (b * d) + d * d + 2 * b + 2 * d + 1 := by
    have hx : b + d + 1 = b + (d + 1) := by omega
    rw [hx, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm (d + 1) b, Nat.mul_add, e2]
    omega
  rw [e1, e2, e3]; omega

/-- Theorem 1 Part 2 (`eq:m2m_ab_q0`): sum of single-arc, disjoint two-arc, and
    overlapping `1^p 2^k 1^q` vector counts equals `m + m(r-1)(m-1)/2 - m ⌊r/2⌋ ⌊(r-1)/2⌋`
    for all `m ≥ 2` and `1 ≤ r < m`. -/
def parikhQ0SumCount (m r : Nat) : Nat :=
  m + (m * (r - 1) * (m - 1 - r)) / 2 + overlapAux m r (r / 2)

def parikhQ0Closed (m r : Nat) : Nat :=
  m + (m * (r - 1) * (m - 1)) / 2 - m * ((r / 2) * ((r - 1) / 2))

theorem thm2_q0_parikh_sum (m r : Nat) (hr1 : 1 ≤ r) (hrm : r < m) :
    parikhQ0SumCount m r = parikhQ0Closed m r := by
  unfold parikhQ0SumCount parikhQ0Closed
  rw [overlapAux_eq m r (r / 2) (Nat.le_refl _)]
  by_cases hm2 : m % 2 = 0 <;> by_cases hr2 : r % 2 = 0
  · obtain ⟨a, ha⟩ : ∃ a, m = 2 * a := ⟨m / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, r = 2 * (b + 1) := ⟨r / 2 - 1, by omega⟩
    have hdiv_r : r / 2 = b + 1 := by omega
    have hdiv_rm1 : (r - 1) / 2 = b := by omega
    have hrm_half : r - r / 2 = b + 1 := by omega
    have hd1 : (m * (r - 1) * (m - 1 - r)) / 2 = a * (2 * b + 1) * (2 * a - 2 * b - 3) := by
      have hx : m * (r - 1) * (m - 1 - r) = 2 * (a * (2 * b + 1) * (2 * a - 2 * b - 3)) := by
        rw [ha, hb]
        have h1 : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
        have h2 : 2 * a - 1 - 2 * (b + 1) = 2 * a - 2 * b - 3 := by omega
        rw [h1, h2]; simp only [Nat.mul_assoc]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hd2 : (m * (r - 1) * (m - 1)) / 2 = a * (2 * b + 1) * (2 * a - 1) := by
      have hx : m * (r - 1) * (m - 1) = 2 * (a * (2 * b + 1) * (2 * a - 1)) := by
        rw [ha, hb]
        have h1 : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
        rw [h1]; simp only [Nat.mul_assoc]
      rw [hx, Nat.mul_div_right _ (by decide)]
    rw [hd1, hd2, hrm_half, hdiv_r, hdiv_rm1, ha]
    have hl : 2 * a - 1 = (2 * a - 2 * b - 3) + (2 * b + 2) := by omega
    have hid : a * (2 * b + 1) * (2 * a - 1) =
        a * (2 * b + 1) * (2 * a - 2 * b - 3) + a * (2 * b + 1) * (2 * b + 2) := by
      rw [hl, Nat.mul_add]
    have hid2 : 2 * a * ((b + 1) * (b + 1)) + 2 * a * ((b + 1) * b) =
        a * (2 * b + 1) * (2 * b + 2) := by
      have he1 : (b + 1) * (b + 1) + (b + 1) * b = (b + 1) * (2 * b + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have he2 : 2 * a * ((b + 1) * (b + 1)) + 2 * a * ((b + 1) * b) =
          2 * a * ((b + 1) * (2 * b + 1)) := by rw [← Nat.mul_add, he1]
      rw [he2]
      have he3 : 2 * (b + 1) = 2 * b + 2 := by omega
      calc 2 * a * ((b + 1) * (2 * b + 1))
          = a * 2 * ((b + 1) * (2 * b + 1)) := by rw [Nat.mul_comm 2 a]
        _ = a * ((2 * (b + 1)) * (2 * b + 1)) := by simp only [Nat.mul_assoc]
        _ = a * ((2 * b + 2) * (2 * b + 1)) := by rw [he3]
        _ = a * ((2 * b + 1) * (2 * b + 2)) := by rw [Nat.mul_comm (2 * b + 2) (2 * b + 1)]
        _ = a * (2 * b + 1) * (2 * b + 2) := by rw [Nat.mul_assoc]
    have hle : 2 * a * ((b + 1) * b) ≤ 2 * a + a * (2 * b + 1) * (2 * a - 1) := by omega
    omega
  · obtain ⟨a, ha⟩ : ∃ a, m = 2 * a := ⟨m / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, r = 2 * b + 1 := ⟨r / 2, by omega⟩
    have hdiv_r : r / 2 = b := by omega
    have hdiv_rm1 : (r - 1) / 2 = b := by omega
    have hrm_half : r - r / 2 = b + 1 := by omega
    have hd1 : (m * (r - 1) * (m - 1 - r)) / 2 = 2 * a * b * (2 * a - 2 * b - 2) := by
      have hx : m * (r - 1) * (m - 1 - r) = 2 * (2 * a * b * (2 * a - 2 * b - 2)) := by
        rw [ha, hb]
        have h1 : 2 * b + 1 - 1 = 2 * b := by omega
        have h2 : 2 * a - 1 - (2 * b + 1) = 2 * a - 2 * b - 2 := by omega
        rw [h1, h2]
        rw [Nat.mul_assoc 2 a (2 * b), Nat.mul_left_comm a 2 b, ← Nat.mul_assoc 2 a b,
          Nat.mul_assoc 2 (2 * a * b) (2 * a - 2 * b - 2)]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hd2 : (m * (r - 1) * (m - 1)) / 2 = 2 * a * b * (2 * a - 1) := by
      have hx : m * (r - 1) * (m - 1) = 2 * (2 * a * b * (2 * a - 1)) := by
        rw [ha, hb]
        have h1 : 2 * b + 1 - 1 = 2 * b := by omega
        rw [h1]
        calc 2 * a * (2 * b) * (2 * a - 1)
            = 2 * (a * (2 * b) * (2 * a - 1)) := by simp only [Nat.mul_assoc]
          _ = 2 * (2 * a * b * (2 * a - 1)) := by
            rw [Nat.mul_left_comm a 2 b]; simp only [Nat.mul_assoc]
      rw [hx, Nat.mul_div_right _ (by decide)]
    rw [hd1, hd2, hrm_half, hdiv_r, hdiv_rm1, ha]
    have hl : 2 * a - 1 = (2 * a - 2 * b - 2) + (2 * b + 1) := by omega
    have hid : 2 * a * b * (2 * a - 1) =
        2 * a * b * (2 * a - 2 * b - 2) + 2 * a * b * (2 * b + 1) := by
      rw [hl, Nat.mul_add]
    have hid2 : 2 * a * (b * (b + 1)) + 2 * a * (b * b) = 2 * a * b * (2 * b + 1) := by
      have he1 : b * (b + 1) + b * b = b * (2 * b + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [← Nat.mul_add, he1]; simp only [Nat.mul_assoc]
    have hle : 2 * a * (b * b) ≤ 2 * a + 2 * a * b * (2 * a - 1) := by omega
    omega
  · obtain ⟨a, ha⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, r = 2 * (b + 1) := ⟨r / 2 - 1, by omega⟩
    have hdiv_r : r / 2 = b + 1 := by omega
    have hdiv_rm1 : (r - 1) / 2 = b := by omega
    have hrm_half : r - r / 2 = b + 1 := by omega
    have hd1 : (m * (r - 1) * (m - 1 - r)) / 2 = (2 * a + 1) * (2 * b + 1) * (a - b - 1) := by
      have hx : m * (r - 1) * (m - 1 - r) = 2 * ((2 * a + 1) * (2 * b + 1) * (a - b - 1)) := by
        rw [ha, hb]
        have h1 : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
        have h2 : 2 * a + 1 - 1 - 2 * (b + 1) = 2 * (a - b - 1) := by omega
        rw [h1, h2, Nat.mul_left_comm ((2 * a + 1) * (2 * b + 1)) 2 (a - b - 1)]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hd2 : (m * (r - 1) * (m - 1)) / 2 = (2 * a + 1) * (2 * b + 1) * a := by
      have hx : m * (r - 1) * (m - 1) = 2 * ((2 * a + 1) * (2 * b + 1) * a) := by
        rw [ha, hb]
        have h1 : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
        have h2 : 2 * a + 1 - 1 = 2 * a := by omega
        rw [h1, h2, Nat.mul_left_comm ((2 * a + 1) * (2 * b + 1)) 2 a]
      rw [hx, Nat.mul_div_right _ (by decide)]
    rw [hd1, hd2, hrm_half, hdiv_r, hdiv_rm1, ha]
    have ha_sub : a = (a - b - 1) + (b + 1) := by omega
    have hid : (2 * a + 1) * (2 * b + 1) * a =
        (2 * a + 1) * (2 * b + 1) * (a - b - 1) + (2 * a + 1) * (2 * b + 1) * (b + 1) := by
      have hrw := congrArg ((2 * a + 1) * (2 * b + 1) * ·) ha_sub
      rw [Nat.mul_add ((2 * a + 1) * (2 * b + 1))] at hrw
      exact hrw
    have hid2 : (2 * a + 1) * ((b + 1) * (b + 1)) + (2 * a + 1) * ((b + 1) * b) =
        (2 * a + 1) * (2 * b + 1) * (b + 1) := by
      have he1 : (b + 1) * (b + 1) + (b + 1) * b = (b + 1) * (2 * b + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [← Nat.mul_add, he1, Nat.mul_comm (b + 1) (2 * b + 1)]; simp only [Nat.mul_assoc]
    have hle : (2 * a + 1) * ((b + 1) * b) ≤ (2 * a + 1) + (2 * a + 1) * (2 * b + 1) * a := by omega
    omega
  · obtain ⟨a, ha⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, r = 2 * b + 1 := ⟨r / 2, by omega⟩
    have hdiv_r : r / 2 = b := by omega
    have hdiv_rm1 : (r - 1) / 2 = b := by omega
    have hrm_half : r - r / 2 = b + 1 := by omega
    have hd1 : (m * (r - 1) * (m - 1 - r)) / 2 = (2 * a + 1) * b * (2 * a - 2 * b - 1) := by
      have hx : m * (r - 1) * (m - 1 - r) = 2 * ((2 * a + 1) * b * (2 * a - 2 * b - 1)) := by
        rw [ha, hb]
        have h1 : 2 * b + 1 - 1 = 2 * b := by omega
        have h2 : 2 * a + 1 - 1 - (2 * b + 1) = 2 * a - 2 * b - 1 := by omega
        rw [h1, h2, Nat.mul_left_comm (2 * a + 1) 2 b, Nat.mul_assoc 2 ((2 * a + 1) * b)]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hd2 : (m * (r - 1) * (m - 1)) / 2 = (2 * a + 1) * b * (2 * a) := by
      have hx : m * (r - 1) * (m - 1) = 2 * ((2 * a + 1) * b * (2 * a)) := by
        rw [ha, hb]
        have h1 : 2 * b + 1 - 1 = 2 * b := by omega
        have h2 : 2 * a + 1 - 1 = 2 * a := by omega
        rw [h1, h2, Nat.mul_left_comm (2 * a + 1) 2 b, Nat.mul_assoc 2 ((2 * a + 1) * b)]
      rw [hx, Nat.mul_div_right _ (by decide)]
    rw [hd1, hd2, hrm_half, hdiv_r, hdiv_rm1, ha]
    have ha2 : 2 * a = (2 * a - 2 * b - 1) + (2 * b + 1) := by omega
    have hid : (2 * a + 1) * b * (2 * a) =
        (2 * a + 1) * b * (2 * a - 2 * b - 1) + (2 * a + 1) * b * (2 * b + 1) := by
      have hrw := congrArg ((2 * a + 1) * b * ·) ha2
      rw [Nat.mul_add ((2 * a + 1) * b)] at hrw
      exact hrw
    have hid2 : (2 * a + 1) * (b * (b + 1)) + (2 * a + 1) * (b * b) =
        (2 * a + 1) * b * (2 * b + 1) := by
      have he1 : b * (b + 1) + b * b = b * (2 * b + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [← Nat.mul_add, he1]; simp only [Nat.mul_assoc]
    have hle : (2 * a + 1) * (b * b) ≤ (2 * a + 1) + (2 * a + 1) * b * (2 * a) := by omega
    omega

/-- Theorem 1 Part 2 (`eq:m2m_ab_qr`): adding negative-entry difference vectors
    `∑_{t=1}^{⌊(m-r)/2⌋} m(m - 2t - r + 1)` to `parikhQ0SumCount` yields `(3.6)`
    for all `m ≥ 2` and `1 ≤ r < m`. -/
def parikhQrSumCount (m r : Nat) : Nat :=
  parikhQ0SumCount m r + overlapAux m (m - r) ((m - r) / 2)

def parikhQrClosed (m r : Nat) : Nat :=
  if m % 2 = 1 then (m * (m * m - 2 * m + 5)) / 4
  else if r % 2 = 1 then (m * (m * m - 2 * m + 4)) / 4
  else (m * (m * m - 2 * m + 6)) / 4

private theorem qr_scale_id (K u v w r : Nat) (hle : v ≤ u) (hid : u + w = v + r) :
    K * u - K * v + K * w = K * r := by
  have hkv : K * v ≤ K * u := Nat.mul_le_mul_left K hle
  have hkid := congrArg (K * ·) hid
  rw [Nat.mul_add K u w, Nat.mul_add K v r] at hkid
  omega

theorem thm2_qr_parikh_sum (m r : Nat) (hr1 : 1 ≤ r) (hrm : r < m) :
    parikhQrSumCount m r = parikhQrClosed m r := by
  unfold parikhQrSumCount parikhQrClosed
  rw [thm2_q0_parikh_sum m r hr1 hrm, overlapAux_eq m (m - r) ((m - r) / 2) (Nat.le_refl _)]
  unfold parikhQ0Closed
  rw [half_prod_eq_sq_div4 (m - r)]
  by_cases hm2 : m % 2 = 0 <;> by_cases hr2 : r % 2 = 0
  · obtain ⟨a, ha⟩ : ∃ a, m = 2 * (a + 1) := ⟨m / 2 - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, r = 2 * (b + 1) := ⟨r / 2 - 1, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, a = b + d + 1 := ⟨a - b - 1, by omega⟩
    have hm1_f : m % 2 ≠ 1 := by omega
    have hr1_f : r % 2 ≠ 1 := by omega
    simp only [hm1_f, ↓reduceIte, hr1_f]
    have hd1 : (m * (r - 1) * (m - 1)) / 2 = (a + 1) * ((2 * b + 1) * (2 * a + 1)) := by
      have hx : m * (r - 1) * (m - 1) = 2 * ((a + 1) * ((2 * b + 1) * (2 * a + 1))) := by
        rw [ha, hb]
        have hx1 : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
        have hx2 : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
        rw [hx1, hx2]; simp only [Nat.mul_assoc]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hd2 : (r / 2) * ((r - 1) / 2) = b * (b + 1) := by
      rw [hb]
      have hx1 : (2 * (b + 1)) / 2 = b + 1 := by omega
      have hx2 : (2 * (b + 1) - 1) / 2 = b := by omega
      rw [hx1, hx2, Nat.mul_comm]
    have hd3 : ((m - r) * (m - r)) / 4 = (d + 1) * (d + 1) := by
      have hmr : m - r = 2 * (d + 1) := by omega
      have hx : (m - r) * (m - r) = 4 * ((d + 1) * (d + 1)) := by
        rw [hmr, Nat.mul_assoc 2 (d + 1), Nat.mul_left_comm (d + 1) 2 (d + 1), ← Nat.mul_assoc]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hd4 : (m * (m * m - 2 * m + 6)) / 4 = (a + 1) * (2 * (a * a) + 2 * a + 3) := by
      have hsq : m * m = 4 * (a * a) + 8 * a + 4 := by
        rw [ha, Nat.mul_assoc 2 (a + 1), Nat.mul_left_comm (a + 1) 2 (a + 1), ← Nat.mul_assoc]
        have h1 : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        rw [h1, Nat.mul_add, Nat.mul_add]; omega
      have hm2' : 2 * m = 4 * a + 4 := by rw [ha]; omega
      have hsub : m * m - 2 * m + 6 = 2 * (2 * (a * a) + 2 * a + 3) := by
        have hr : 2 * (2 * (a * a) + 2 * a + 3) = 4 * (a * a) + 4 * a + 6 := by
          rw [Nat.mul_add, Nat.mul_add]
          have h22 : 2 * (2 * (a * a)) = 4 * (a * a) := by
            rw [← Nat.mul_assoc 2 2 (a * a)]
          rw [h22]; omega
        rw [hsq, hm2', hr]; omega
      have hx : m * (m * m - 2 * m + 6) = 4 * ((a + 1) * (2 * (a * a) + 2 * a + 3)) := by
        rw [hsub, ha, Nat.mul_assoc 2 (a + 1), Nat.mul_left_comm (a + 1) 2 _, ← Nat.mul_assoc]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hlt2 : 2 * (b * (b + 1)) ≤ (2 * b + 1) * (2 * (b + d + 1) + 1) := by
      have h1 : b ≤ 2 * b + 1 := by omega
      have h2 : b + 1 ≤ b + d + 1 := by omega
      have hlt : b * (b + 1) ≤ (2 * b + 1) * (b + d + 1) := by
        calc b * (b + 1) ≤ (2 * b + 1) * (b + 1) := Nat.mul_le_mul_right _ h1
          _ ≤ (2 * b + 1) * (b + d + 1) := Nat.mul_le_mul_left _ h2
      have hs : (2 * b + 1) * (2 * (b + d + 1) + 1) =
          (2 * b + 1) * (2 * (b + d + 1)) + (2 * b + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have hs2 : (2 * b + 1) * (2 * (b + d + 1)) = 2 * ((2 * b + 1) * (b + d + 1)) := by
        rw [Nat.mul_left_comm (2 * b + 1) 2 (b + d + 1)]
      omega
    have hle : 2 * (b * (b + 1)) ≤ 2 + (2 * b + 1) * (2 * (b + d + 1) + 1) := by omega
    rw [hd1, hd2, hd3, hd4, ha, hd]
    have hbd : b + d + 1 + 1 = b + d + 2 := by omega
    rw [hbd]
    have hK1 : 2 * (b + d + 2) + (b + d + 2) * ((2 * b + 1) * (2 * (b + d + 1) + 1)) =
        (b + d + 2) * (2 + (2 * b + 1) * (2 * (b + d + 1) + 1)) := by
      rw [Nat.mul_add (b + d + 2) 2 _, Nat.mul_comm (b + d + 2) 2]
    have hm1 : 2 * (b + d + 2) * (b * (b + 1)) = (b + d + 2) * (2 * (b * (b + 1))) := by
      rw [Nat.mul_comm 2 (b + d + 2), Nat.mul_assoc]
    have hm2' : 2 * (b + d + 2) * ((d + 1) * (d + 1)) = (b + d + 2) * (2 * ((d + 1) * (d + 1))) := by
      rw [Nat.mul_comm 2 (b + d + 2), Nat.mul_assoc]
    rw [hK1, hm1, hm2']
    exact qr_scale_id (b + d + 2) _ _ _ _ hle (two_add_mul_sq_id00 b d)
  · obtain ⟨a, ha⟩ : ∃ a, m = 2 * (a + 1) := ⟨m / 2 - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, r = 2 * b + 1 := ⟨r / 2, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
    have hm1_f : m % 2 ≠ 1 := by omega
    have hr1_t : r % 2 = 1 := by omega
    simp only [hm1_f, ↓reduceIte, hr1_t]
    have hd1 : (m * (r - 1) * (m - 1)) / 2 = 2 * (a + 1) * (b * (2 * a + 1)) := by
      have hx : m * (r - 1) * (m - 1) = 2 * (2 * (a + 1) * (b * (2 * a + 1))) := by
        rw [ha, hb]
        have hx1 : 2 * b + 1 - 1 = 2 * b := by omega
        have hx2 : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
        rw [hx1, hx2, Nat.mul_left_comm (2 * (a + 1)) 2 b,
          Nat.mul_assoc 2 (2 * (a + 1) * b) (2 * a + 1),
          Nat.mul_assoc (2 * (a + 1)) b (2 * a + 1)]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hd2 : (r / 2) * ((r - 1) / 2) = b * b := by
      rw [hb]
      have hx1 : (2 * b + 1) / 2 = b := by omega
      have hx2 : (2 * b + 1 - 1) / 2 = b := by omega
      rw [hx1, hx2]
    have hd3 : ((m - r) * (m - r)) / 4 = d * (d + 1) := by
      have hmr : m - r = 2 * d + 1 := by omega
      have hx : (m - r) * (m - r) = 4 * (d * (d + 1)) + 1 := by
        rw [hmr, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hdd : (2 * d) * (2 * d) = 4 * (d * d) := by
          rw [Nat.mul_assoc 2 d (2 * d), Nat.mul_left_comm d 2 d, ← Nat.mul_assoc]
        have hdp : d * (d + 1) = d * d + d := by rw [Nat.mul_add, Nat.mul_one]
        rw [hdd, hdp]; omega
      rw [hx]; omega
    have hd4 : (m * (m * m - 2 * m + 4)) / 4 = 2 * (a + 1) * (a * a + a + 1) := by
      have hsq : m * m = 4 * (a * a) + 8 * a + 4 := by
        rw [ha, Nat.mul_assoc 2 (a + 1), Nat.mul_left_comm (a + 1) 2 (a + 1), ← Nat.mul_assoc]
        have h1 : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        rw [h1, Nat.mul_add, Nat.mul_add]; omega
      have hm2' : 2 * m = 4 * a + 4 := by rw [ha]; omega
      have hsub : m * m - 2 * m + 4 = 4 * (a * a + a + 1) := by
        have hr : 4 * (a * a + a + 1) = 4 * (a * a) + 4 * a + 4 := by rw [Nat.mul_add, Nat.mul_add]
        rw [hsq, hm2', hr]; omega
      have hx : m * (m * m - 2 * m + 4) = 4 * (2 * (a + 1) * (a * a + a + 1)) := by
        rw [hsub, Nat.mul_left_comm m 4 _, ha]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hle : b * b ≤ 1 + b * (2 * (b + d) + 1) := by
      have h1 : b ≤ 2 * (b + d) + 1 := by omega
      have h2 : b * b ≤ b * (2 * (b + d) + 1) := Nat.mul_le_mul_left b h1
      omega
    rw [hd1, hd2, hd3, hd4, ha, hd]
    have hK1 : 2 * (b + d + 1) + 2 * (b + d + 1) * (b * (2 * (b + d) + 1)) =
        (2 * (b + d + 1)) * (1 + b * (2 * (b + d) + 1)) := by
      rw [Nat.mul_add (2 * (b + d + 1)) 1 _, Nat.mul_one]
    rw [hK1]
    exact qr_scale_id (2 * (b + d + 1)) _ _ _ _ hle (two_add_mul_sq_id01 b d)
  · obtain ⟨a, ha⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, r = 2 * (b + 1) := ⟨r / 2 - 1, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, a = b + d + 1 := ⟨a - b - 1, by omega⟩
    have hm1_t : m % 2 = 1 := by omega
    simp only [hm1_t, ↓reduceIte]
    have hd1 : (m * (r - 1) * (m - 1)) / 2 = (2 * a + 1) * ((2 * b + 1) * a) := by
      have hx : m * (r - 1) * (m - 1) = 2 * ((2 * a + 1) * ((2 * b + 1) * a)) := by
        rw [ha, hb]
        have hx1 : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
        have hx2 : 2 * a + 1 - 1 = 2 * a := by omega
        rw [hx1, hx2, Nat.mul_assoc (2 * a + 1) (2 * b + 1) (2 * a),
          Nat.mul_left_comm (2 * b + 1) 2 a, Nat.mul_left_comm (2 * a + 1) 2 ((2 * b + 1) * a)]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hd2 : (r / 2) * ((r - 1) / 2) = (b + 1) * b := by
      rw [hb]
      have hx1 : (2 * (b + 1)) / 2 = b + 1 := by omega
      have hx2 : (2 * (b + 1) - 1) / 2 = b := by omega
      rw [hx1, hx2]
    have hd3 : ((m - r) * (m - r)) / 4 = d * (d + 1) := by
      have hmr : m - r = 2 * d + 1 := by omega
      have hx : (m - r) * (m - r) = 4 * (d * (d + 1)) + 1 := by
        rw [hmr, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hdd : (2 * d) * (2 * d) = 4 * (d * d) := by
          rw [Nat.mul_assoc 2 d (2 * d), Nat.mul_left_comm d 2 d, ← Nat.mul_assoc]
        have hdp : d * (d + 1) = d * d + d := by rw [Nat.mul_add, Nat.mul_one]
        rw [hdd, hdp]; omega
      rw [hx]; omega
    have hd4 : (m * (m * m - 2 * m + 5)) / 4 = (2 * a + 1) * (a * a + 1) := by
      have hsq : m * m = 4 * (a * a) + 4 * a + 1 := by
        rw [ha, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have haa : (2 * a) * (2 * a) = 4 * (a * a) := by
          rw [Nat.mul_assoc 2 a (2 * a), Nat.mul_left_comm a 2 a, ← Nat.mul_assoc]
        rw [haa]; omega
      have hm2' : 2 * m = 4 * a + 2 := by rw [ha]; omega
      have haa1 : 1 ≤ a * a := Nat.mul_pos (by omega) (by omega)
      have hsub : m * m - 2 * m + 5 = 4 * (a * a + 1) := by
        have hr : 4 * (a * a + 1) = 4 * (a * a) + 4 := by rw [Nat.mul_add]
        rw [hsq, hm2', hr]; omega
      have hx : m * (m * m - 2 * m + 5) = 4 * ((2 * a + 1) * (a * a + 1)) := by
        rw [hsub, Nat.mul_left_comm m 4 _, ha]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hle : (b + 1) * b ≤ 1 + (2 * b + 1) * (b + d + 1) := by
      have h1 : b + 1 ≤ b + d + 1 := by omega
      have h2 : b ≤ 2 * b + 1 := by omega
      have hp : (b + 1) * b ≤ (2 * b + 1) * (b + d + 1) := by
        calc (b + 1) * b ≤ (b + d + 1) * (2 * b + 1) := Nat.mul_le_mul h1 h2
          _ = (2 * b + 1) * (b + d + 1) := Nat.mul_comm _ _
      omega
    rw [hd1, hd2, hd3, hd4, ha, hd]
    have hK1 : (2 * (b + d + 1) + 1) + (2 * (b + d + 1) + 1) * ((2 * b + 1) * (b + d + 1)) =
        (2 * (b + d + 1) + 1) * (1 + (2 * b + 1) * (b + d + 1)) := by
      rw [Nat.mul_add (2 * (b + d + 1) + 1) 1 _, Nat.mul_one]
    rw [hK1]
    exact qr_scale_id (2 * (b + d + 1) + 1) _ _ _ _ hle (two_add_mul_sq_id10 b d)
  · obtain ⟨a, ha⟩ : ∃ a, m = 2 * a + 1 := ⟨m / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, r = 2 * b + 1 := ⟨r / 2, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, a = b + d + 1 := ⟨a - b - 1, by omega⟩
    have hm1_t : m % 2 = 1 := by omega
    simp only [hm1_t, ↓reduceIte]
    have hd1 : (m * (r - 1) * (m - 1)) / 2 = (2 * a + 1) * (b * (2 * a)) := by
      have hx : m * (r - 1) * (m - 1) = 2 * ((2 * a + 1) * (b * (2 * a))) := by
        rw [ha, hb]
        have hx1 : 2 * b + 1 - 1 = 2 * b := by omega
        have hx2 : 2 * a + 1 - 1 = 2 * a := by omega
        rw [hx1, hx2, Nat.mul_left_comm (2 * a + 1) 2 b,
          Nat.mul_assoc 2 ((2 * a + 1) * b) (2 * a), Nat.mul_assoc (2 * a + 1) b (2 * a)]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hd2 : (r / 2) * ((r - 1) / 2) = b * b := by
      rw [hb]
      have hx1 : (2 * b + 1) / 2 = b := by omega
      have hx2 : (2 * b + 1 - 1) / 2 = b := by omega
      rw [hx1, hx2]
    have hd3 : ((m - r) * (m - r)) / 4 = (d + 1) * (d + 1) := by
      have hmr : m - r = 2 * (d + 1) := by omega
      have hx : (m - r) * (m - r) = 4 * ((d + 1) * (d + 1)) := by
        rw [hmr, Nat.mul_assoc 2 (d + 1), Nat.mul_left_comm (d + 1) 2 (d + 1), ← Nat.mul_assoc]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have hd4 : (m * (m * m - 2 * m + 5)) / 4 = (2 * a + 1) * (a * a + 1) := by
      have hsq : m * m = 4 * (a * a) + 4 * a + 1 := by
        rw [ha, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have haa : (2 * a) * (2 * a) = 4 * (a * a) := by
          rw [Nat.mul_assoc 2 a (2 * a), Nat.mul_left_comm a 2 a, ← Nat.mul_assoc]
        rw [haa]; omega
      have hm2' : 2 * m = 4 * a + 2 := by rw [ha]; omega
      have haa1 : 1 ≤ a * a := Nat.mul_pos (by omega) (by omega)
      have hsub : m * m - 2 * m + 5 = 4 * (a * a + 1) := by
        have hr : 4 * (a * a + 1) = 4 * (a * a) + 4 := by rw [Nat.mul_add]
        rw [hsq, hm2', hr]; omega
      have hx : m * (m * m - 2 * m + 5) = 4 * ((2 * a + 1) * (a * a + 1)) := by
        rw [hsub, Nat.mul_left_comm m 4 _, ha]
      rw [hx, Nat.mul_div_right _ (by decide)]
    have h1 : b ≤ 2 * (b + d + 1) := by omega
    have hp : b * b ≤ b * (2 * (b + d + 1)) := Nat.mul_le_mul_left b h1
    have hle : b * b ≤ 1 + b * (2 * (b + d + 1)) := by omega
    have h2b : 2 * (b + d + 1) * b = b * (2 * (b + d + 1)) := Nat.mul_comm _ b
    have hid := two_add_mul_sq_id11 b d
    rw [h2b] at hid
    rw [hd1, hd2, hd3, hd4, ha, hd]
    have hK1 : (2 * (b + d + 1) + 1) + (2 * (b + d + 1) + 1) * (b * (2 * (b + d + 1))) =
        (2 * (b + d + 1) + 1) * (1 + b * (2 * (b + d + 1))) := by
      rw [Nat.mul_add (2 * (b + d + 1) + 1) 1 _, Nat.mul_one]
    rw [hK1]
    exact qr_scale_id (2 * (b + d + 1) + 1) _ _ _ _ hle hid

-- Defective modulus `m = 8` carry transducer (Pisano period `π(8) = 12`) & Parikh count (`decide`)
private def fibMod8 : List Nat := [0, 1, 1, 2, 3, 5, 0, 5, 5, 2, 7, 1]

private def stepTrans8 (st : Nat × Nat × Nat) (qdig : Nat) : List (Nat × Nat × Nat) :=
  let (pos, car, df) := st
  let fi := listGetD fibMod8 pos 0
  let npos := (pos + 1) % 12
  (List.range 8).map fun c =>
    let s := c + qdig + car
    (npos, s / 8, (df + fi * ((8 + (s % 8) - c) % 8)) % 8)

private def pushUniq {α : Type} [DecidableEq α] (xs : List α) (x : α) : List α :=
  if x ∈ xs then xs else x :: xs

private def mergeUniq {α : Type} [DecidableEq α] (xs ys : List α) : List α :=
  ys.foldl pushUniq xs

private def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSortedNat x ys

private def sortUniqNat (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertSortedNat x acc) []

private def incRangeVec (base : List Nat) (start len : Nat) : List Nat :=
  (List.range 8).map fun i =>
    let cur := listGetD base i 0
    let inArc :=
      ((start ≤ i) && (i < start + len)) ||
      ((start + len > 8) && (i < (start + len) % 8))
    if inArc then cur + 1 else cur

private def subRangeVec (base : List Nat) (start len : Nat) : List Nat :=
  (List.range 8).map fun i =>
    let cur := listGetD base i 0
    let inArc :=
      ((start ≤ i) && (i < start + len)) ||
      ((start + len > 8) && (i < (start + len) % 8))
    if inArc then cur - 1 else cur

private structure Buckets9 where
  b00 : List (List Nat) := []
  b01 : List (List Nat) := []
  b02 : List (List Nat) := []
  b10 : List (List Nat) := []
  b11 : List (List Nat) := []
  b12 : List (List Nat) := []
  b20 : List (List Nat) := []
  b21 : List (List Nat) := []
  b22 : List (List Nat) := []

private def pushBucket9 (bk : Buckets9) (v : List Nat) : Buckets9 :=
  match v with
  | a :: b :: _ =>
    if a == 0 then
      if b == 0 then { bk with b00 := pushUniq bk.b00 v }
      else if b == 1 then { bk with b01 := pushUniq bk.b01 v }
      else { bk with b02 := pushUniq bk.b02 v }
    else if a == 1 then
      if b == 0 then { bk with b10 := pushUniq bk.b10 v }
      else if b == 1 then { bk with b11 := pushUniq bk.b11 v }
      else { bk with b12 := pushUniq bk.b12 v }
    else
      if b == 0 then { bk with b20 := pushUniq bk.b20 v }
      else if b == 1 then { bk with b21 := pushUniq bk.b21 v }
      else { bk with b22 := pushUniq bk.b22 v }
  | _ => bk

/-- Exact Parikh count `|P_<(8, q, 0) ∪ P_≥(8, q, 0)|` as a function of `Δ_8(q)`. -/
def parikhCountM2m8 (deltaSet : List Nat) : Nat :=
  let bk := (List.range 8).foldl (fun acc s =>
    (List.range 8).foldl (fun acc2 x =>
      deltaSet.foldl (fun acc3 d =>
        let y := (x + d) % 8
        let v := incRangeVec (subRangeVec (List.replicate 8 1) x s) y s
        pushBucket9 acc3 v) acc2) acc) ({} : Buckets9)
  bk.b00.length + bk.b01.length + bk.b02.length +
  bk.b10.length + bk.b11.length + bk.b12.length +
  bk.b20.length + bk.b21.length + bk.b22.length

def sumRangeNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => sumRangeNat f s + f s

/-- Exact carry-chain Fibonacci sum identity used in Theorem 1(3):
    `∑_{j=e+1}^{e+s} F_j + F_{e+2} = F_{e+s+2}` for all `e, s ∈ ℕ`. -/
theorem fib_carry_sum_identity (e s : Nat) :
    sumRangeNat (fun j => fib (e + 1 + j)) s + fib (e + 2) = fib (e + s + 2) := by
  induction s with
  | zero => simp [sumRangeNat]
  | succ k ih =>
    simp only [sumRangeNat]
    have hs1 : e + 1 + k = e + k + 1 := by omega
    have hs2 : e + (k + 1) + 2 = (e + k + 2) + 1 := by omega
    have hfib : fib (e + (k + 1) + 2) = fib (e + k + 2) + fib (e + k + 1) := by
      have hh : e + (k + 1) + 2 = (e + k + 1) + 2 := by omega
      rw [hh, fib_two_add]
    rw [hs1, hfib]
    omega

private theorem fibMod8_step_ok :
    ((List.range 12).all fun i =>
      listGetD fibMod8 ((i + 2) % 12) 0 == (listGetD fibMod8 ((i + 1) % 12) 0 + listGetD fibMod8 i 0) % 8) = true := by
  decide

private theorem fib_mod8_eq_aux :
    ∀ n : Nat, fib n % 8 = listGetD fibMod8 (n % 12) 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · decide
    · decide
    · have hk1 : fib (k + 1) % 8 = listGetD fibMod8 ((k + 1) % 12) 0 := ih (k + 1) (by omega)
      have hk0 : fib k % 8 = listGetD fibMod8 (k % 12) 0 := ih k (by omega)
      rw [fib_two_add, Nat.add_mod, hk1, hk0]
      have hrem : k % 12 < 12 := Nat.mod_lt k (by decide)
      have hok := (List.all_eq_true.mp fibMod8_step_ok) (k % 12) (List.mem_range.mpr hrem)
      have hmod1 : (k % 12 + 1) % 12 = (k + 1) % 12 := by omega
      have hmod2 : (k % 12 + 2) % 12 = (k + 2) % 12 := by omega
      rw [beq_iff_eq] at hok
      rw [hmod1, hmod2] at hok
      exact hok.symm

theorem fib_mod8_eq (n : Nat) :
    fib n % 8 = listGetD fibMod8 (n % 12) 0 := fib_mod8_eq_aux n

/-- Exact carry transducer computing `Δ_8(c · 8^e)` starting at base-8 position `ePos % 12`. -/
def delta8SingleDigitAt (c ePos : Nat) : List Nat :=
  let pos0 := ePos % 12
  let s1 := mergeUniq [] (stepTrans8 (pos0, 0, 0) c)
  let initZero := (s1.filter (fun p => p.2.1 == 0)).map (fun p => p.2.2)
  let initCar1 := mergeUniq [] (s1.filter (fun p => p.2.1 == 1))
  let rec go : Nat → List (Nat × Nat × Nat) → List Nat → List Nat
    | 0, _, finals => sortUniqNat finals
    | k + 1, active, finals =>
      let newFin := active.foldl (fun f st =>
        (stepTrans8 st 0).foldl (fun f2 p => if p.2.1 == 0 then pushUniq f2 p.2.2 else f2) f) finals
      let nextAct := active.foldl (fun a st =>
        (stepTrans8 st 0).foldl (fun a2 p => if p.2.1 == 1 then pushUniq a2 p else a2) a) []
      go k nextAct newFin
  go 14 initCar1 initZero

def delta8SingleDigit (c : Nat) : List Nat := delta8SingleDigitAt c 0

def tau8 (c e : Nat) : Nat :=
  (8 + (c * listGetD fibMod8 (e % 12) 0) % 8 - listGetD fibMod8 ((e + 2) % 12) 0) % 8

def coset8 (t : Nat) : List Nat :=
  sortUniqNat ([0, 1, 2, 3, 5, 7].map fun u => (t + u) % 8)

private theorem m8_coset_table_ok :
    ((List.range 12).all fun ePos =>
      (List.range 7).all fun idx =>
        let c := idx + 1
        let d := delta8SingleDigitAt c ePos
        d == coset8 (tau8 c ePos) && d.length == 6) = true := by
  decide

private theorem m8_parikh_three_level_ok :
    ((List.range 8).all fun t =>
      parikhCountM2m8 (coset8 t) ==
        (if t == 3 || t == 7 then 113 else if t == 0 || t == 6 then 121 else 129)) = true := by
  decide

private theorem tau8_periodic12 (c e : Nat) : tau8 c (e % 12) = tau8 c e := by
  unfold tau8
  have h1 : (e % 12) % 12 = e % 12 := by omega
  have h2 : (e % 12 + 2) % 12 = (e + 2) % 12 := by omega
  rw [h1, h2]

/-- Theorem 1 Part 3 (fixed universal coset-shift law across all `e ∈ ℕ` and `1 ≤ c ≤ 7`):
    `Δ_8(c · 8^e) = τ(c, e) + {0, 1, 2, 3, 5, 7} (mod 8)` of exact cardinality `6`. -/
theorem thm2_m8_coset_shift_all (e c : Nat) (hc1 : 1 ≤ c) (hc7 : c ≤ 7) :
    delta8SingleDigitAt c (e % 12) = coset8 (tau8 c e) ∧
    (delta8SingleDigitAt c (e % 12)).length = 6 := by
  have he : e % 12 < 12 := Nat.mod_lt e (by decide)
  have hcidx : c - 1 < 7 := by omega
  have hrow := (List.all_eq_true.mp m8_coset_table_ok) (e % 12) (List.mem_range.mpr he)
  have hcell := (List.all_eq_true.mp hrow) (c - 1) (List.mem_range.mpr hcidx)
  have hc_eq : (c - 1) + 1 = c := by omega
  dsimp only at hcell
  rw [hc_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hcell
  have hd_eq : delta8SingleDigitAt c (e % 12) = delta8SingleDigitAt c (e % 12) := rfl
  have hm12 : (e % 12) % 12 = e % 12 := by omega
  have hdelta_eq : delta8SingleDigitAt c e = delta8SingleDigitAt c (e % 12) := by
    unfold delta8SingleDigitAt; rw [hm12]
  rw [tau8_periodic12] at hcell
  exact hcell

/-- Theorem 1 Part 3 (three-level Parikh split at `m = 8`):
    `ρ^ab(8 c · 8^e) ∈ {113, 121, 129}` determined by `τ(c, e) = (c F_e - F_{e+2}) mod 8`
    for all `e ∈ ℕ` and `1 ≤ c ≤ 7`. -/
theorem thm2_m8_three_level_law (e c : Nat) (hc1 : 1 ≤ c) (hc7 : c ≤ 7) :
    parikhCountM2m8 (delta8SingleDigitAt c (e % 12)) =
      (if tau8 c e == 3 || tau8 c e == 7 then 113
       else if tau8 c e == 0 || tau8 c e == 6 then 121
       else 129) := by
  have hcos := (thm2_m8_coset_shift_all e c hc1 hc7).1
  rw [hcos]
  have ht : tau8 c e < 8 := by unfold tau8; exact Nat.mod_lt _ (by decide)
  have htok := (List.all_eq_true.mp m8_parikh_three_level_ok) (tau8 c e) (List.mem_range.mpr ht)
  rw [beq_iff_eq] at htok
  exact htok

theorem thm2_m8_q16_level_121 :
    tau8 2 1 = 0 ∧
    delta8SingleDigitAt 2 1 = [0, 1, 2, 3, 5, 7] ∧
    parikhCountM2m8 (delta8SingleDigitAt 2 1) = 121 := by
  decide

theorem thm2_m8_single_digit_delta :
    ((List.range 7).all fun idx => delta8SingleDigit (idx + 1) == [0, 1, 2, 4, 6, 7]) = true := by
  decide

theorem thm2_m8_parikh_drop_113 :
    parikhCountM2m8 [0, 1, 2, 4, 6, 7] = 113 ∧
    parikhCountM2m8 [0, 1, 2, 3, 4, 5, 6, 7] = 129 := by
  decide

/-- Cyclic interval predicate `i ∈ {start, ..., start + len - 1} mod m` for `start < m`, `len ≤ m`, `i < m`. -/
def inArc (m start len i : Nat) : Prop :=
  (start ≤ i ∧ i < start + len) ∨ (m < start + len ∧ i < start + len - m)

instance (m start len i : Nat) : Decidable (inArc m start len i) := by
  unfold inArc; infer_instance

/-- Shifted cyclic-interval difference `1 + I_m(y, s)(i) - I_m(x, s)(i) ∈ {0, 1, 2}` at index `i`. -/
def shiftedArcDiff (m x y s i : Nat) : Nat :=
  1 + (if inArc m y s i then 1 else 0) - (if inArc m x s i then 1 else 0)

def modAddLin (m u v : Nat) : Nat :=
  if u + v < m then u + v else u + v - m

def modSubLin (m u v : Nat) : Nat :=
  if v ≤ u then u - v else u + m - v

private theorem shiftedArcDiff_eq_iff_prop (m x y s a b t i : Nat)
    (hdisj : ¬(inArc m a t i ∧ inArc m b t i)) :
    shiftedArcDiff m x y s i = shiftedArcDiff m b a t i ↔
      ((inArc m y s i ∧ ¬inArc m x s i) ↔ inArc m a t i) ∧
      ((¬inArc m y s i ∧ inArc m x s i) ↔ inArc m b t i) := by
  unfold shiftedArcDiff
  by_cases hy : inArc m y s i <;> by_cases hx : inArc m x s i <;>
  by_cases ha : inArc m a t i <;> by_cases hb : inArc m b t i <;>
  simp [hy, hx, ha, hb] at hdisj ⊢

private theorem inArc_rise_iff (m c s i : Nat) (hc : c < m) (hs1 : 1 ≤ s) (hsm : s < m) (hi : i < m) :
    (inArc m c s i ∧ ¬inArc m c s (if i = 0 then m - 1 else i - 1)) ↔ i = c := by
  by_cases hi0 : i = 0 <;> simp [hi0] <;> (unfold inArc; omega)

private theorem inArc_fall_iff (m c s i : Nat) (hc : c < m) (hs1 : 1 ≤ s) (hsm : s < m) (hi : i < m) :
    (¬inArc m c s i ∧ inArc m c s (if i = 0 then m - 1 else i - 1)) ↔
      i = (if c + s < m then c + s else c + s - m) := by
  by_cases hi0 : i = 0 <;> by_cases hcs : c + s < m <;>
    simp [hi0, hcs] <;> (unfold inArc; omega)

private theorem prop_drop_x {Yx Yp Xx Xp A0 Ap B0 Bp : Prop}
    (hx1 : Xx) (hx2 : ¬Xp) (hnot : ¬(Yx ∧ ¬Yp))
    (h1 : ((Yx ∧ ¬Xx) ↔ A0) ∧ ((¬Yx ∧ Xx) ↔ B0))
    (h2 : ((Yp ∧ ¬Xp) ↔ Ap) ∧ ((¬Yp ∧ Xp) ↔ Bp)) :
    (Ap ∧ ¬A0) ∨ (B0 ∧ ¬Bp) := by
  by_cases hy1 : Yx <;> by_cases hy2 : Yp
  · exact Or.inl ⟨h2.1.mp ⟨hy2, hx2⟩, fun ha0 => (h1.1.mpr ha0).2 hx1⟩
  · exact False.elim (hnot ⟨hy1, hy2⟩)
  · exact Or.inl ⟨h2.1.mp ⟨hy2, hx2⟩, fun ha0 => (h1.1.mpr ha0).2 hx1⟩
  · exact Or.inr ⟨h1.2.mp ⟨hy1, hx1⟩, fun hbp => hx2 (h2.2.mpr hbp).2⟩

private theorem prop_rise_y {Yx Yp Xy Xp A0 Ap B0 Bp : Prop}
    (hy1 : Yx) (hy2 : ¬Yp) (hnot : ¬(Xy ∧ ¬Xp))
    (h1 : ((Yx ∧ ¬Xy) ↔ A0) ∧ ((¬Yx ∧ Xy) ↔ B0))
    (h2 : ((Yp ∧ ¬Xp) ↔ Ap) ∧ ((¬Yp ∧ Xp) ↔ Bp)) :
    (A0 ∧ ¬Ap) ∨ (Bp ∧ ¬B0) := by
  by_cases hx1 : Xy <;> by_cases hx2 : Xp
  · exact Or.inr ⟨h2.2.mp ⟨hy2, hx2⟩, fun hb0 => (h1.2.mpr hb0).1 hy1⟩
  · exact False.elim (hnot ⟨hx1, hx2⟩)
  · exact Or.inl ⟨h1.1.mp ⟨hy1, hx1⟩, fun hap => hy2 (h2.1.mpr hap).1⟩
  · exact Or.inl ⟨h1.1.mp ⟨hy1, hx1⟩, fun hap => hy2 (h2.1.mpr hap).1⟩

private theorem prop_fall_x {Yx Yp Xx Xp A0 Ap B0 Bp : Prop}
    (hx1 : ¬Xx) (hx2 : Xp) (hnot : ¬(¬Yx ∧ Yp))
    (h1 : ((Yx ∧ ¬Xx) ↔ A0) ∧ ((¬Yx ∧ Xx) ↔ B0))
    (h2 : ((Yp ∧ ¬Xp) ↔ Ap) ∧ ((¬Yp ∧ Xp) ↔ Bp)) :
    (A0 ∧ ¬Ap) ∨ (Bp ∧ ¬B0) := by
  by_cases hy1 : Yx <;> by_cases hy2 : Yp
  · exact Or.inl ⟨h1.1.mp ⟨hy1, hx1⟩, fun hap => (h2.1.mpr hap).2 hx2⟩
  · exact Or.inl ⟨h1.1.mp ⟨hy1, hx1⟩, fun hap => (h2.1.mpr hap).2 hx2⟩
  · exact False.elim (hnot ⟨hy1, hy2⟩)
  · exact Or.inr ⟨h2.2.mp ⟨hy2, hx2⟩, fun hb0 => hx1 (h1.2.mpr hb0).2⟩

/-- Theorem 1(3) exact 4-representation characterization at origin `a = 0` (`b = d`):
    for every `m ≥ 2`, `1 ≤ t ≤ d` with `d + t ≤ m`, and `x, y < m`, `1 ≤ s < m`,
    `I_m(y, s) - I_m(x, s) = I_m(0, t) - I_m(d, t)` holds if and only if
    `(x, y, s)` is one of `(d, 0, t)`, `(t, (d+t) mod m, m-t)`, `(d, (d+t) mod m, m-d)`, `(t, 0, d)`. -/
theorem thm1_four_reps_zero_iff
    (m t d x y s : Nat)
    (ht1 : 1 ≤ t) (htd : t ≤ d) (hdtm : d + t ≤ m)
    (hx : x < m) (hy : y < m) (hs1 : 1 ≤ s) (hsm : s < m) :
    (∀ i < m, shiftedArcDiff m x y s i = shiftedArcDiff m d 0 t i) ↔
      (x = d ∧ y = 0 ∧ s = t) ∨
      (x = t ∧ y = (if d + t < m then d + t else 0) ∧ s = m - t) ∨
      (x = d ∧ y = (if d + t < m then d + t else 0) ∧ s = m - d) ∨
      (x = t ∧ y = 0 ∧ s = d) := by
  have hprop :
      (∀ i < m, shiftedArcDiff m x y s i = shiftedArcDiff m d 0 t i) ↔
      (∀ i < m,
        ((inArc m y s i ∧ ¬inArc m x s i) ↔ inArc m 0 t i) ∧
        ((¬inArc m y s i ∧ inArc m x s i) ↔ inArc m d t i)) := by
    constructor
    · intro h i hi
      exact (shiftedArcDiff_eq_iff_prop m x y s 0 d t i (by unfold inArc; omega)).mp (h i hi)
    · intro h i hi
      exact (shiftedArcDiff_eq_iff_prop m x y s 0 d t i (by unfold inArc; omega)).mpr (h i hi)
  rw [hprop]
  constructor
  · intro h
    have hxy : x ≠ y := by
      intro heq; subst heq
      have h0 := (h 0 (by omega)).1
      unfold inArc at h0; omega
    have hx_choices : x = t ∨ x = d := by
      let xp := if x = 0 then m - 1 else x - 1
      have hxp_lt : xp < m := by dsimp [xp]; by_cases hx0 : x = 0 <;> simp [hx0] <;> omega
      have hrx := (inArc_rise_iff m x s x hx hs1 hsm hx).mpr rfl
      have hnry : ¬(inArc m y s x ∧ ¬inArc m y s xp) := by
        dsimp [xp]; rw [inArc_rise_iff m y s x hy hs1 hsm hx]; exact hxy
      have hdrop := prop_drop_x hrx.1 hrx.2 hnry (h x hx) (h xp hxp_lt)
      dsimp [xp] at hdrop
      unfold inArc at hdrop
      by_cases hx0 : x = 0 <;> simp [hx0] at hdrop <;> omega
    have hy_choices : y = 0 ∨ y = (if d + t < m then d + t else 0) := by
      let yp := if y = 0 then m - 1 else y - 1
      have hyp_lt : yp < m := by dsimp [yp]; by_cases hy0 : y = 0 <;> simp [hy0] <;> omega
      have hry := (inArc_rise_iff m y s y hy hs1 hsm hy).mpr rfl
      have hnrx : ¬(inArc m x s y ∧ ¬inArc m x s yp) := by
        dsimp [yp]; rw [inArc_rise_iff m x s y hx hs1 hsm hy]; exact Ne.symm hxy
      have hrise := prop_rise_y hry.1 hry.2 hnrx (h y hy) (h yp hyp_lt)
      dsimp [yp] at hrise
      unfold inArc at hrise
      by_cases hy0 : y = 0 <;> by_cases hdt : d + t < m <;>
        simp [hy0, hdt] at hrise ⊢ <;> omega
    obtain ⟨xa, hxa_def⟩ : ∃ xa, xa = (if x + s < m then x + s else x + s - m) := ⟨_, rfl⟩
    have hxa_lt : xa < m := by rw [hxa_def]; by_cases hxs : x + s < m <;> simp [hxs] <;> omega
    have hxaya : xa ≠ (if y + s < m then y + s else y + s - m) := by
      rw [hxa_def]; by_cases hxs : x + s < m <;> by_cases hys : y + s < m <;>
        simp [hxs, hys] <;> omega
    have hxa_choices : xa = 0 ∨ xa = (if d + t < m then d + t else 0) := by
      let xap := if xa = 0 then m - 1 else xa - 1
      have hxap_lt : xap < m := by dsimp [xap]; by_cases hxa0 : xa = 0 <;> simp [hxa0] <;> omega
      have hfx := (inArc_fall_iff m x s xa hx hs1 hsm hxa_lt).mpr hxa_def
      have hnfy : ¬(¬inArc m y s xa ∧ inArc m y s xap) := by
        dsimp [xap]; rw [inArc_fall_iff m y s xa hy hs1 hsm hxa_lt]; exact hxaya
      have hrise := prop_fall_x hfx.1 hfx.2 hnfy (h xa hxa_lt) (h xap hxap_lt)
      dsimp [xap] at hrise
      unfold inArc at hrise
      by_cases hxa0 : xa = 0 <;> by_cases hdt : d + t < m <;>
        simp [hxa0, hdt] at hrise ⊢ <;> omega
    rw [hxa_def] at hxa_choices
    rcases hx_choices with hx_eq | hx_eq
    · subst x
      have hs_choices : s = m - t ∨ s = d := by
        by_cases hxs : t + s < m <;> by_cases hdt : d + t < m <;>
          simp [hxs, hdt] at hxa_choices <;> omega
      rcases hs_choices with hs_eq | hs_eq <;> subst s <;> rcases hy_choices with hy_eq | hy_eq <;> subst y
      · have hd_chk := h d (by omega)
        unfold inArc at hd_chk; omega
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      · by_cases hdt : d + t < m
        · have hdt_chk := (h (d + t) hdt).1
          unfold inArc at hdt_chk
          simp [hdt] at hdt_chk
          omega
        · simp [hdt]
    · subst x
      have hs_choices : s = m - d ∨ s = t := by
        by_cases hxs : d + s < m <;> by_cases hdt : d + t < m <;>
          simp [hxs, hdt] at hxa_choices <;> omega
      rcases hs_choices with hs_eq | hs_eq <;> subst s <;> rcases hy_choices with hy_eq | hy_eq <;> subst y
      · by_cases hdt : d + t < m
        · have hm_chk := h (m - 1) (by omega)
          unfold inArc at hm_chk
          omega
        · simp [hdt]
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · by_cases hdt : d + t < m
        · have hdt_chk := (h (d + t) hdt).1
          unfold inArc at hdt_chk
          simp [hdt] at hdt_chk
          omega
        · simp [hdt]
  · intro hrep i hi
    by_cases hdt : d + t < m <;> simp [hdt] at hrep
    all_goals
      rcases hrep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (unfold inArc; omega)

private theorem inArc_shift_iff (m a c s i : Nat) (ha : a < m) (hc : c < m) (hsm : s ≤ m) (hi : i < m) :
    inArc m (modAddLin m a c) s i ↔ inArc m c s (modSubLin m i a) := by
  unfold inArc modAddLin modSubLin
  by_cases hac : a + c < m <;> by_cases hai : a ≤ i <;> simp [hac, hai] <;> omega

private theorem shiftedArcDiff_shift (m a x y s i : Nat)
    (ha : a < m) (hx : x < m) (hy : y < m) (hsm : s ≤ m) (hi : i < m) :
    shiftedArcDiff m (modAddLin m a x) (modAddLin m a y) s i =
      shiftedArcDiff m x y s (modSubLin m i a) := by
  have h1 := inArc_shift_iff m a y s i ha hy hsm hi
  have h2 := inArc_shift_iff m a x s i ha hx hsm hi
  unfold shiftedArcDiff
  by_cases hy1 : inArc m (modAddLin m a y) s i <;>
  by_cases hx1 : inArc m (modAddLin m a x) s i <;>
  simp [hy1, hx1, ← h1, ← h2]

private theorem modAdd_modSub_cancel (m a u : Nat) (ha : a < m) (hu : u < m) :
    modAddLin m a (modSubLin m u a) = u := by
  unfold modAddLin modSubLin
  by_cases hau : a ≤ u <;> simp only [hau, ↓reduceIte] <;> (try split) <;> omega

private theorem modSub_modAdd_cancel (m a v : Nat) (ha : a < m) (hv : v < m) :
    modSubLin m (modAddLin m a v) a = v := by
  unfold modAddLin modSubLin
  by_cases hav : a + v < m <;> simp only [hav, ↓reduceIte] <;> (try split) <;> omega

private theorem modSub_lt (m u a : Nat) (ha : a < m) (hu : u < m) : modSubLin m u a < m := by
  unfold modSubLin; by_cases hau : a ≤ u <;> simp [hau] <;> omega

private theorem modAdd_lt (m a v : Nat) (ha : a < m) (hv : v < m) : modAddLin m a v < m := by
  unfold modAddLin; by_cases hav : a + v < m <;> simp [hav] <;> omega

/-- Theorem 1(3) exact 4-representation characterization for arbitrary `a < m` and `b = (a + d) mod m`:
    `I_m(y, s) - I_m(x, s) = I_m(a, t) - I_m(b, t)` (`1 ≤ s < m`) holds exclusively at
    `(x, y, s) ∈ {(b, a, t), (a+t, b+t, m-t), (b, b+t, m-d), (a+t, a, d)} mod m`. -/
theorem thm1_four_reps_general_iff
    (m a t d x y s : Nat)
    (ha : a < m) (ht1 : 1 ≤ t) (htd : t ≤ d) (hdtm : d + t ≤ m)
    (hx : x < m) (hy : y < m) (hs1 : 1 ≤ s) (hsm : s < m) :
    (∀ i < m, shiftedArcDiff m x y s i = shiftedArcDiff m (modAddLin m a d) a t i) ↔
      (x = modAddLin m a d ∧ y = a ∧ s = t) ∨
      (x = modAddLin m a t ∧ y = modAddLin m a (if d + t < m then d + t else 0) ∧ s = m - t) ∨
      (x = modAddLin m a d ∧ y = modAddLin m a (if d + t < m then d + t else 0) ∧ s = m - d) ∨
      (x = modAddLin m a t ∧ y = a ∧ s = d) := by
  have hd_lt : d < m := by omega
  have ht_lt : t < m := by omega
  have hdt_lt : (if d + t < m then d + t else 0) < m := by
    by_cases hdt : d + t < m <;> simp [hdt] <;> omega
  have ha0 : modAddLin m a 0 = a := by unfold modAddLin; simp [ha]
  have hreduce :
      (∀ i < m, shiftedArcDiff m x y s i = shiftedArcDiff m (modAddLin m a d) a t i) ↔
      (∀ u < m, shiftedArcDiff m (modSubLin m x a) (modSubLin m y a) s u = shiftedArcDiff m d 0 t u) := by
    constructor
    · intro h u hu
      have hi_lt : modAddLin m a u < m := modAdd_lt m a u ha hu
      have hi := h (modAddLin m a u) hi_lt
      have hL := shiftedArcDiff_shift m a (modSubLin m x a) (modSubLin m y a) s (modAddLin m a u)
        ha (modSub_lt m x a ha hx) (modSub_lt m y a ha hy) (by omega) hi_lt
      rw [modAdd_modSub_cancel m a x ha hx, modAdd_modSub_cancel m a y ha hy,
          modSub_modAdd_cancel m a u ha hu] at hL
      have hR := shiftedArcDiff_shift m a d 0 t (modAddLin m a u)
        ha hd_lt (by omega) (by omega) hi_lt
      rw [ha0, modSub_modAdd_cancel m a u ha hu] at hR
      rw [← hL, ← hR]; exact hi
    · intro h i hi
      have hL := shiftedArcDiff_shift m a (modSubLin m x a) (modSubLin m y a) s i
        ha (modSub_lt m x a ha hx) (modSub_lt m y a ha hy) (by omega) hi
      rw [modAdd_modSub_cancel m a x ha hx, modAdd_modSub_cancel m a y ha hy] at hL
      have hR := shiftedArcDiff_shift m a d 0 t i ha hd_lt (by omega) (by omega) hi
      rw [ha0] at hR
      rw [hL, hR]; exact h (modSubLin m i a) (modSub_lt m i a ha hi)
  rw [hreduce, thm1_four_reps_zero_iff m t d (modSubLin m x a) (modSubLin m y a) s
    ht1 htd hdtm (modSub_lt m x a ha hx) (modSub_lt m y a ha hy) hs1 hsm]
  have eq_iff : ∀ v < m, ∀ z < m, (modSubLin m z a = v ↔ z = modAddLin m a v) := by
    intro v hv z hz
    constructor
    · intro h; rw [← h, modAdd_modSub_cancel m a z ha hz]
    · intro h; rw [h, modSub_modAdd_cancel m a v ha hv]
  rw [eq_iff d hd_lt x hx, eq_iff 0 (by omega) y hy, ha0,
      eq_iff t ht_lt x hx, eq_iff (if d + t < m then d + t else 0) hdt_lt y hy]

/-- Parikh count `1 + m * |{(t, d) : D(t, d) ∩ Δ_m(q) ≠ ∅}|` at `r = 0` via `D(t, d) = {t, m-t, d, m-d}`. -/
def defectFormulaR0 (m : Nat) (deltaSet : List Nat) : Nat :=
  let keptPairs := ((List.range (m / 2)).map (· + 1)).foldl (fun acc t =>
    ((List.range (m - 2 * t + 1)).map (· + t)).foldl (fun acc2 d =>
      let hits := (t ∈ deltaSet) || ((m - t) ∈ deltaSet) || (d ∈ deltaSet) || ((m - d) ∈ deltaSet)
      if hits then acc2 + 1 else acc2) acc) 0
  1 + m * keptPairs

theorem rem1_defect_formula_m8_m11_m12 :
    defectFormulaR0 8 [0, 1, 2, 4, 6, 7] = 113 ∧
    defectFormulaR0 8 [0, 1, 2, 3, 5, 7] = 121 ∧
    defectFormulaR0 8 [1, 2, 3, 4, 5, 7] = 129 ∧
    defectFormulaR0 11 [0, 1, 2, 4, 7, 9, 10] = 265 ∧
    defectFormulaR0 12 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11] = 433 := by
  decide

/-! ## 3. Paper C, Theorem 3: `w̄_3` and `ā_2` Unbounded Abelian Complexity -/

def w3ExtAux : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | _ + 1, 0 => (0, 0)
  | _ + 1, 1 => (1, 0)
  | fuel + 1, k + 2 =>
    let L := k + 2
    let m := L / 2
    if L % 2 = 0 then
      let pq := w3ExtAux fuel m
      (2 * m - pq.2, 2 * m - pq.1)
    else
      let pq1 := w3ExtAux fuel m
      let pq2 := w3ExtAux fuel (m + 1)
      (2 * m + 1 - pq1.2, 2 * m + 1 - pq2.1)

def w3Ext (L : Nat) : Nat × Nat := w3ExtAux (L + 1) L

theorem w3ExtAux_fuel_eq : ∀ (L f : Nat), L < f → w3ExtAux f L = w3Ext L := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro f hf
    unfold w3Ext
    rcases f with _ | f'
    · omega
    · rcases L with _ | _ | k
      · rfl
      · rfl
      · have hs1 : w3ExtAux (f' + 1) (k + 2) =
            let m := (k + 2) / 2
            if (k + 2) % 2 = 0 then
              let pq := w3ExtAux f' m
              (2 * m - pq.2, 2 * m - pq.1)
            else
              let pq1 := w3ExtAux f' m
              let pq2 := w3ExtAux f' (m + 1)
              (2 * m + 1 - pq1.2, 2 * m + 1 - pq2.1) := rfl
        have hs2 : w3ExtAux (k + 2 + 1) (k + 2) =
            let m := (k + 2) / 2
            if (k + 2) % 2 = 0 then
              let pq := w3ExtAux (k + 2) m
              (2 * m - pq.2, 2 * m - pq.1)
            else
              let pq1 := w3ExtAux (k + 2) m
              let pq2 := w3ExtAux (k + 2) (m + 1)
              (2 * m + 1 - pq1.2, 2 * m + 1 - pq2.1) := rfl
        rw [hs1, hs2]
        by_cases hp : (k + 2) % 2 = 0
        · simp only [hp, ↓reduceIte]
          have hlt : (k + 2) / 2 < k + 2 := by omega
          rw [ih _ hlt f' (by omega), ih _ hlt (k + 2) hlt]
        · simp only [hp, ↓reduceIte]
          have hlt1 : (k + 2) / 2 < k + 2 := by omega
          have hlt2 : (k + 2) / 2 + 1 < k + 2 := by omega
          rw [ih _ hlt1 f' (by omega), ih _ hlt1 (k + 2) hlt1]
          rw [ih _ hlt2 f' (by omega), ih _ hlt2 (k + 2) hlt2]

private theorem w3Ext_unfold_step (k : Nat) :
    w3Ext (k + 2) =
      let m := (k + 2) / 2
      if (k + 2) % 2 = 0 then
        let pq := w3ExtAux (k + 2) m
        (2 * m - pq.2, 2 * m - pq.1)
      else
        let pq1 := w3ExtAux (k + 2) m
        let pq2 := w3ExtAux (k + 2) (m + 1)
        (2 * m + 1 - pq1.2, 2 * m + 1 - pq2.1) := rfl

theorem w3Ext_even (m : Nat) (hm : 1 ≤ m) :
    w3Ext (2 * m) = (2 * m - (w3Ext m).2, 2 * m - (w3Ext m).1) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 2 := ⟨2 * m - 2, by omega⟩
  rw [hk, w3Ext_unfold_step k]
  have hk2 : k + 2 = 2 * m := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  have hmod : (2 * m) % 2 = 0 := by omega
  rw [hk2]
  simp only [hmod, ↓reduceIte, hdiv, w3ExtAux_fuel_eq m (2 * m) (by omega)]

theorem w3Ext_odd (m : Nat) (hm : 1 ≤ m) :
    w3Ext (2 * m + 1) = (2 * m + 1 - (w3Ext m).2, 2 * m + 1 - (w3Ext (m + 1)).1) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m + 1 = k + 2 := ⟨2 * m - 1, by omega⟩
  rw [hk, w3Ext_unfold_step k]
  have hk2 : k + 2 = 2 * m + 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  rw [hk2]
  simp only [hmod, ↓reduceIte, hdiv]
  rw [w3ExtAux_fuel_eq m (2 * m + 1) (by omega), w3ExtAux_fuel_eq (m + 1) (2 * m + 1) (by omega)]

theorem w3Ext_mono_and_bounds :
    ∀ n : Nat,
      ((w3Ext n).2 ≤ (w3Ext n).1 ∧ (w3Ext n).1 ≤ n) ∧
      ((w3Ext n).1 ≤ (w3Ext (n + 1)).1 ∧ (w3Ext (n + 1)).1 ≤ (w3Ext n).1 + 1) ∧
      ((w3Ext n).2 ≤ (w3Ext (n + 1)).2 ∧ (w3Ext (n + 1)).2 ≤ (w3Ext n).2 + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · refine ⟨by decide, by decide, by decide⟩
    · refine ⟨by decide, by decide, by decide⟩
    · by_cases hp : (k + 2) % 2 = 0
      · obtain ⟨m, hm2⟩ : ∃ m, k + 2 = 2 * m := ⟨(k + 2) / 2, by omega⟩
        have hm1 : 1 ≤ m := by omega
        have he1 : ((w3Ext (k + 2)).2 ≤ (w3Ext (k + 2)).1 ∧ (w3Ext (k + 2)).1 ≤ k + 2) ∧
            ((w3Ext (k + 2)).1 ≤ (w3Ext (k + 2 + 1)).1 ∧ (w3Ext (k + 2 + 1)).1 ≤ (w3Ext (k + 2)).1 + 1) ∧
            ((w3Ext (k + 2)).2 ≤ (w3Ext (k + 2 + 1)).2 ∧ (w3Ext (k + 2 + 1)).2 ≤ (w3Ext (k + 2)).2 + 1) := by
          rw [hm2, w3Ext_even m hm1, w3Ext_odd m hm1]
          have ihm := ih m (by omega)
          omega
        exact he1
      · obtain ⟨m, hm2⟩ : ∃ m, k + 2 = 2 * m + 1 := ⟨(k + 2) / 2, by omega⟩
        have hm1 : 1 ≤ m := by omega
        have he2 : ((w3Ext (k + 2)).2 ≤ (w3Ext (k + 2)).1 ∧ (w3Ext (k + 2)).1 ≤ k + 2) ∧
            ((w3Ext (k + 2)).1 ≤ (w3Ext (k + 2 + 1)).1 ∧ (w3Ext (k + 2 + 1)).1 ≤ (w3Ext (k + 2)).1 + 1) ∧
            ((w3Ext (k + 2)).2 ≤ (w3Ext (k + 2 + 1)).2 ∧ (w3Ext (k + 2 + 1)).2 ≤ (w3Ext (k + 2)).2 + 1) := by
          rw [hm2]
          have h2m2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
          rw [h2m2, w3Ext_odd m hm1, w3Ext_even (m + 1) (by omega)]
          have ihm := ih m (by omega)
          have ihmp := ih (m + 1) (by omega)
          omega
        exact he2

theorem w3Ext_bounds (L : Nat) : (w3Ext L).2 ≤ (w3Ext L).1 ∧ (w3Ext L).1 ≤ L :=
  (w3Ext_mono_and_bounds L).1

def w3Spread (L : Nat) : Nat := (w3Ext L).1 - (w3Ext L).2

theorem w3_spread_even (m : Nat) (hm : 1 ≤ m) : w3Spread (2 * m) = w3Spread m := by
  unfold w3Spread
  rw [w3Ext_even m hm]
  have hb := w3Ext_bounds m
  omega

theorem w3_spread_pow2 (e : Nat) : w3Spread (2 ^ e) = 1 := by
  induction e with
  | zero => decide
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [Nat.pow_succ, Nat.mul_comm, w3_spread_even (2 ^ r) hpos, ih]

theorem w3_spread_4m_plus_3 (m : Nat) : w3Spread (4 * m + 3) = 1 + w3Spread (m + 1) := by
  by_cases hm0 : m = 0
  · subst hm0; decide
  · have hm1 : 1 ≤ m := by omega
    have h4m3 : 4 * m + 3 = 2 * (2 * m + 1) + 1 := by omega
    have h2m2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    unfold w3Spread
    rw [h4m3, w3Ext_odd (2 * m + 1) (by omega), h2m2, w3Ext_odd m hm1, w3Ext_even (m + 1) (by omega)]
    have hb1 := w3Ext_bounds m
    have hb2 := w3Ext_bounds (m + 1)
    have hm1p := (w3Ext_mono_and_bounds m).2.1
    have h2b := w3Ext_bounds (2 * m + 1)
    omega

def w3MaxSpreadPow2 : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.max (w3MaxSpreadPow2 n) (w3Spread (n + 1))

theorem w3_envelope_certified :
    ((List.range 8).all fun e => w3MaxSpreadPow2 (2 ^ e) == e / 2 + 1) = true := by
  decide

/-- Theorem 3 Part 2 (`thm:unbounded_ab`): `4`-state `2`-uniform morphism coding for `ā_2 = a_2 mod 2`:
    `σ(0) = 01, σ(1) = 23, σ(2) = 12, σ(3) = 33`, `τ = (0, 1, 1, 0)`. -/
def sigmaA2 : Fin 4 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | ⟨1, _⟩ => (⟨2, by decide⟩, ⟨3, by decide⟩)
  | ⟨2, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | ⟨3, _⟩ => (⟨3, by decide⟩, ⟨3, by decide⟩)

def tauA2 : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0

def morphBlockWeight : Nat → Fin 4 → Nat
  | 0, s => tauA2 s
  | e + 1, s =>
    let p := sigmaA2 s
    morphBlockWeight e p.1 + morphBlockWeight e p.2

theorem a2_weight_state3 : ∀ e : Nat, morphBlockWeight e ⟨3, by decide⟩ = 0 := by
  intro e
  induction e with
  | zero => rfl
  | succ k ih =>
    change morphBlockWeight k ⟨3, by decide⟩ + morphBlockWeight k ⟨3, by decide⟩ = 0
    rw [ih]

theorem a2_weights_fib :
    ∀ e : Nat,
      morphBlockWeight e ⟨1, by decide⟩ = fib (e + 1) ∧
      morphBlockWeight e ⟨2, by decide⟩ = fib (e + 2) := by
  intro e
  induction e with
  | zero => decide
  | succ k ih =>
    have hs1 : morphBlockWeight (k + 1) ⟨1, by decide⟩ =
        morphBlockWeight k ⟨2, by decide⟩ + morphBlockWeight k ⟨3, by decide⟩ := rfl
    have hs2 : morphBlockWeight (k + 1) ⟨2, by decide⟩ =
        morphBlockWeight k ⟨1, by decide⟩ + morphBlockWeight k ⟨2, by decide⟩ := rfl
    rw [hs1, hs2, a2_weight_state3 k, ih.1, ih.2, Nat.add_zero]
    refine ⟨rfl, ?_⟩
    rw [fib_two_add (k + 1), Nat.add_comm]

private theorem fib_pos_succ : ∀ n : Nat, 1 ≤ fib (n + 1)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have h1 : 1 ≤ fib (k + 2) := fib_pos_succ (k + 1)
    have hf : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
    change 1 ≤ fib (k + 3)
    rw [hf]
    omega

theorem a2_weight_state0 (e : Nat) :
    morphBlockWeight e ⟨0, by decide⟩ = fib (e + 2) - 1 := by
  induction e with
  | zero => decide
  | succ k ih =>
    have hs0 : morphBlockWeight (k + 1) ⟨0, by decide⟩ =
        morphBlockWeight k ⟨0, by decide⟩ + morphBlockWeight k ⟨1, by decide⟩ := rfl
    have hw1 : morphBlockWeight k ⟨1, by decide⟩ = fib (k + 1) := (a2_weights_fib k).1
    have hf1 : 1 ≤ fib (k + 2) := fib_pos_succ (k + 1)
    have hf2 : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
    change morphBlockWeight (k + 1) ⟨0, by decide⟩ = fib (k + 3) - 1
    rw [hs0, ih, hw1, hf2]
    omega

/-- Legal length-2 factors of `x = σ^ω(0)`: `{01, 12, 23, 31, 32, 33}` (omitting `21, 22`). -/
def legalPairsA2 : List (Fin 4 × Fin 4) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩),
   (⟨3, by decide⟩, ⟨1, by decide⟩),
   (⟨3, by decide⟩, ⟨2, by decide⟩),
   (⟨3, by decide⟩, ⟨3, by decide⟩)]

theorem sigmaA2_legalPairs_closed :
    (⟨0, by decide⟩, ⟨1, by decide⟩) ∈ legalPairsA2 ∧
    (⟨2, by decide⟩, ⟨1, by decide⟩) ∉ legalPairsA2 ∧
    (⟨2, by decide⟩, ⟨2, by decide⟩) ∉ legalPairsA2 ∧
    (legalPairsA2.all fun (a, b) =>
      let pa := sigmaA2 a
      let pb := sigmaA2 b
      ((pa.1, pa.2) ∈ legalPairsA2) &&
      ((pa.2, pb.1) ∈ legalPairsA2) &&
      ((pb.1, pb.2) ∈ legalPairsA2)) = true := by
  decide

def morphWord : Nat → Fin 4 → List Nat
  | 0, s => [tauA2 s]
  | e + 1, s =>
    let p := sigmaA2 s
    morphWord e p.1 ++ morphWord e p.2

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem morphWord_len (e : Nat) (s : Fin 4) : (morphWord e s).length = 2 ^ e := by
  induction e generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [morphWord, List.length_append, ih, Nat.pow_succ]
    omega

private theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp only [List.cons_append, listSum, ih]; omega

theorem morphWord_sum (e : Nat) (s : Fin 4) :
    listSum (morphWord e s) = morphBlockWeight e s := by
  induction e generalizing s with
  | zero => simp [morphWord, morphBlockWeight, listSum]
  | succ k ih =>
    simp only [morphWord, morphBlockWeight, listSum_append, ih]

private theorem listSum_drop_le (xs : List Nat) (k : Nat) :
    listSum (xs.drop k) ≤ listSum xs := by
  induction xs generalizing k with
  | nil => simp [listSum]
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ r =>
      simp only [List.drop_succ_cons, listSum]
      have h := ih r
      omega

private theorem listSum_take_le (xs : List Nat) (k : Nat) :
    listSum (xs.take k) ≤ listSum xs := by
  induction xs generalizing k with
  | nil => simp [listSum]
  | cons x xs ih =>
    cases k with
    | zero => simp [listSum]
    | succ r =>
      simp only [List.take_succ_cons, listSum]
      have h := ih r
      omega

private theorem listSum_drop_append_of_le (xs ys : List Nat) (k : Nat) (hk : k ≤ xs.length) :
    (xs ++ ys).drop k = xs.drop k ++ ys := by
  rw [List.drop_append]
  have h0 : k - xs.length = 0 := by omega
  rw [h0, List.drop_zero]

private theorem take_append_of_le_len (xs ys : List Nat) (k : Nat) (hk : k ≤ xs.length) :
    (xs ++ ys).take k = xs.take k := by
  rw [List.take_append]
  have h0 : k - xs.length = 0 := by omega
  rw [h0, List.take_zero, List.append_nil]

private theorem drop_append_add_of_le (xs ys : List Nat) (k L : Nat)
    (hx : xs.length = L) (hk : k ≤ L) :
    ((xs ++ ys).drop k).take L = xs.drop k ++ ys.take k := by
  rw [listSum_drop_append_of_le xs ys k (by omega), List.take_append]
  have hl : (xs.drop k).length = L - k := by rw [List.length_drop, hx]
  have hle : (xs.drop k).length ≤ L := by omega
  have h1 : (xs.drop k).take L = xs.drop k := List.take_of_length_le hle
  have h2 : L - (xs.drop k).length = k := by omega
  rw [h1, h2]

private theorem drop_split_mid (xs ys : List Nat) (k : Nat) (hx : xs.length ≤ k) :
    (xs ++ ys).drop k = ys.drop (k - xs.length) := by
  rw [List.drop_append]
  have hd : xs.drop k = [] := List.drop_of_length_le hx
  rw [hd, List.nil_append]

private theorem a2_cross_block_pair12 (e k : Nat) (hk : k ≤ 2 ^ e) :
    listSum (((morphWord e ⟨1, by decide⟩ ++ morphWord e ⟨2, by decide⟩).drop k).take (2 ^ e)) ≤
      fib (e + 2) := by
  cases e with
  | zero =>
    have hk0 : k = 0 ∨ k = 1 := by omega
    rcases hk0 with rfl | rfl <;> decide
  | succ m =>
    have hw1 : morphWord (m + 1) ⟨1, by decide⟩ =
        morphWord m ⟨2, by decide⟩ ++ morphWord m ⟨3, by decide⟩ := rfl
    have hw2 : morphWord (m + 1) ⟨2, by decide⟩ =
        morphWord m ⟨1, by decide⟩ ++ morphWord m ⟨2, by decide⟩ := rfl
    have hlen0 : (morphWord m ⟨2, by decide⟩).length = 2 ^ m := morphWord_len m _
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    by_cases hk_hi : 2 ^ m ≤ k
    · have hconcat :
          morphWord (m + 1) ⟨1, by decide⟩ ++ morphWord (m + 1) ⟨2, by decide⟩ =
          morphWord m ⟨2, by decide⟩ ++ (morphWord m ⟨3, by decide⟩ ++ morphWord (m + 1) ⟨2, by decide⟩) := by
        rw [hw1, List.append_assoc]
      rw [hconcat]
      have hdrop :
          (morphWord m ⟨2, by decide⟩ ++ (morphWord m ⟨3, by decide⟩ ++ morphWord (m + 1) ⟨2, by decide⟩)).drop k =
          (morphWord m ⟨3, by decide⟩ ++ morphWord (m + 1) ⟨2, by decide⟩).drop (k - 2 ^ m) := by
        rw [← hlen0]
        exact drop_split_mid _ _ k (by omega)
      calc listSum (((morphWord m ⟨2, by decide⟩ ++ (morphWord m ⟨3, by decide⟩ ++ morphWord (m + 1) ⟨2, by decide⟩)).drop k).take (2 ^ (m + 1)))
          ≤ listSum ((morphWord m ⟨2, by decide⟩ ++ (morphWord m ⟨3, by decide⟩ ++ morphWord (m + 1) ⟨2, by decide⟩)).drop k) :=
            listSum_take_le _ _
        _ = listSum ((morphWord m ⟨3, by decide⟩ ++ morphWord (m + 1) ⟨2, by decide⟩).drop (k - 2 ^ m)) := by rw [hdrop]
        _ ≤ listSum (morphWord m ⟨3, by decide⟩ ++ morphWord (m + 1) ⟨2, by decide⟩) := listSum_drop_le _ _
        _ = morphBlockWeight m ⟨3, by decide⟩ + morphBlockWeight (m + 1) ⟨2, by decide⟩ := by
            rw [listSum_append, morphWord_sum, morphWord_sum]
        _ = fib (m + 1 + 2) := by
            rw [a2_weight_state3 m, (a2_weights_fib (m + 1)).2, Nat.zero_add]
    · have hk_lt : k < 2 ^ m := by omega
      rw [drop_append_add_of_le (morphWord (m + 1) ⟨1, by decide⟩) (morphWord (m + 1) ⟨2, by decide⟩)
          k (2 ^ (m + 1)) (morphWord_len _ _) hk]
      rw [hw1, hw2, listSum_drop_append_of_le _ _ k (by omega)]
      rw [take_append_of_le_len (morphWord m ⟨1, by decide⟩) (morphWord m ⟨2, by decide⟩) k
          (by rw [morphWord_len]; omega)]
      rw [listSum_append, listSum_append]
      have h1 : listSum ((morphWord m ⟨2, by decide⟩).drop k) ≤ morphBlockWeight m ⟨2, by decide⟩ := by
        rw [← morphWord_sum]; exact listSum_drop_le _ _
      have h2 : listSum ((morphWord m ⟨1, by decide⟩).take k) ≤ morphBlockWeight m ⟨1, by decide⟩ := by
        rw [← morphWord_sum]; exact listSum_take_le _ _
      have h3 : listSum (morphWord m ⟨3, by decide⟩) = 0 := by
        rw [morphWord_sum, a2_weight_state3]
      have hw12 := a2_weights_fib m
      have hfib : fib (m + 1 + 2) = fib (m + 2) + fib (m + 1) := fib_two_add (m + 1)
      omega

private theorem fib_le_succ (n : Nat) : fib n ≤ fib (n + 1) := by
  cases n with
  | zero => decide
  | succ k => rw [fib_two_add]; omega

private theorem a2_cross_block_all :
    ∀ e : Nat, ∀ p ∈ legalPairsA2, ∀ k ≤ 2 ^ e,
      listSum (((morphWord e p.1 ++ morphWord e p.2).drop k).take (2 ^ e)) ≤ fib (e + 2) := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro p hp k hk
    have hpair_cases :
        p = (⟨0, by decide⟩, ⟨1, by decide⟩) ∨
        p = (⟨1, by decide⟩, ⟨2, by decide⟩) ∨
        p = (⟨2, by decide⟩, ⟨3, by decide⟩) ∨
        p = (⟨3, by decide⟩, ⟨1, by decide⟩) ∨
        p = (⟨3, by decide⟩, ⟨2, by decide⟩) ∨
        p = (⟨3, by decide⟩, ⟨3, by decide⟩) := by
      simp only [legalPairsA2, List.mem_cons, List.mem_nil_iff, or_false] at hp
      exact hp
    rcases hpair_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases e with _ | _ | m
      · have hk0 : k = 0 ∨ k = 1 := by omega
        rcases hk0 with rfl | rfl <;> decide
      · have hk1 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk1 with rfl | rfl | rfl <;> decide
      · rw [drop_append_add_of_le (morphWord (m + 2) ⟨0, by decide⟩) (morphWord (m + 2) ⟨1, by decide⟩)
            k (2 ^ (m + 2)) (morphWord_len _ _) hk]
        have hpow2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
        have hpow1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
        have hA : morphWord (m + 2) ⟨0, by decide⟩ =
            morphWord (m + 1) ⟨0, by decide⟩ ++ morphWord (m + 1) ⟨1, by decide⟩ := rfl
        have hB : morphWord (m + 2) ⟨1, by decide⟩ =
            morphWord (m + 1) ⟨2, by decide⟩ ++ morphWord (m + 1) ⟨3, by decide⟩ := rfl
        by_cases hk_hi : 2 ^ (m + 1) ≤ k
        · rw [hA, drop_split_mid (morphWord (m + 1) ⟨0, by decide⟩) (morphWord (m + 1) ⟨1, by decide⟩) k
              (by rw [morphWord_len]; omega)]
          rw [listSum_append]
          have hd : listSum ((morphWord (m + 1) ⟨1, by decide⟩).drop (k - (morphWord (m + 1) ⟨0, by decide⟩).length)) ≤
              morphBlockWeight (m + 1) ⟨1, by decide⟩ := by
            rw [← morphWord_sum]; exact listSum_drop_le _ _
          have ht : listSum ((morphWord (m + 2) ⟨1, by decide⟩).take k) ≤
              morphBlockWeight (m + 2) ⟨1, by decide⟩ := by
            rw [← morphWord_sum]; exact listSum_take_le _ _
          have hw1 : morphBlockWeight (m + 1) ⟨1, by decide⟩ = fib (m + 2) := (a2_weights_fib (m + 1)).1
          have hw2 : morphBlockWeight (m + 2) ⟨1, by decide⟩ = fib (m + 3) := (a2_weights_fib (m + 2)).1
          have hfib : fib (m + 2 + 2) = fib (m + 3) + fib (m + 2) := fib_two_add (m + 2)
          have hfgoal : fib (m + 1 + 1 + 2) = fib (m + 2 + 2) := rfl
          have hlen_eq : (morphWord (m + 1) ⟨0, by decide⟩).length = 2 ^ (m + 1) := morphWord_len _ _
          omega
        · rw [hA, hB, listSum_append]
          have hlenA : (morphWord (m + 1) ⟨0, by decide⟩).length = 2 ^ (m + 1) := morphWord_len _ _
          have hlenB : (morphWord (m + 1) ⟨2, by decide⟩).length = 2 ^ (m + 1) := morphWord_len _ _
          rw [listSum_drop_append_of_le _ _ k (by omega)]
          rw [take_append_of_le_len _ _ k (by omega)]
          have hA0 : morphWord (m + 1) ⟨0, by decide⟩ =
              morphWord m ⟨0, by decide⟩ ++ morphWord m ⟨1, by decide⟩ := rfl
          have hB0 : morphWord (m + 1) ⟨2, by decide⟩ =
              morphWord m ⟨1, by decide⟩ ++ morphWord m ⟨2, by decide⟩ := rfl
          rw [listSum_append, hA0, hB0]
          by_cases hk_mid : k ≤ 2 ^ m
          · have hlen0m : (morphWord m ⟨0, by decide⟩).length = 2 ^ m := morphWord_len _ _
            have hlen1m : (morphWord m ⟨1, by decide⟩).length = 2 ^ m := morphWord_len _ _
            rw [listSum_drop_append_of_le _ _ k (by omega)]
            rw [take_append_of_le_len _ _ k (by omega)]
            rw [listSum_append]
            have hih01 := ih m (by omega) (⟨0, by decide⟩, ⟨1, by decide⟩)
              (by simp [legalPairsA2]) k hk_mid
            dsimp only at hih01
            rw [drop_append_add_of_le _ _ k (2 ^ m) (morphWord_len m ⟨0, by decide⟩) hk_mid,
              listSum_append] at hih01
            have hw1 : listSum (morphWord m ⟨1, by decide⟩) = fib (m + 1) := by
              rw [morphWord_sum]; exact (a2_weights_fib m).1
            have hw11 : listSum (morphWord (m + 1) ⟨1, by decide⟩) = fib (m + 2) := by
              rw [morphWord_sum]; exact (a2_weights_fib (m + 1)).1
            have hf3 : fib (m + 3) = fib (m + 2) + fib (m + 1) := fib_two_add (m + 1)
            have hf4 : fib (m + 2 + 2) = fib (m + 3) + fib (m + 2) := fib_two_add (m + 2)
            have hfgoal : fib (m + 1 + 1 + 2) = fib (m + 2 + 2) := rfl
            omega
          · have ht_le : k - 2 ^ m ≤ 2 ^ m := by omega
            have hleft : (morphWord m ⟨0, by decide⟩).length = 2 ^ m := morphWord_len m _
            have hlen1m : (morphWord m ⟨1, by decide⟩).length = 2 ^ m := morphWord_len m _
            rw [drop_split_mid (morphWord m ⟨0, by decide⟩) (morphWord m ⟨1, by decide⟩) k (by omega), hleft]
            have htake : (morphWord m ⟨1, by decide⟩ ++ morphWord m ⟨2, by decide⟩).take k =
                morphWord m ⟨1, by decide⟩ ++ (morphWord m ⟨2, by decide⟩).take (k - 2 ^ m) := by
              rw [List.take_append]
              have htake1 : (morphWord m ⟨1, by decide⟩).take k = morphWord m ⟨1, by decide⟩ :=
                List.take_of_length_le (by omega)
              rw [htake1, hlen1m]
            rw [htake, listSum_append]
            have hp12 := a2_cross_block_pair12 m (k - 2 ^ m) ht_le
            rw [drop_append_add_of_le _ _ (k - 2 ^ m) (2 ^ m) (morphWord_len m ⟨1, by decide⟩) ht_le,
              listSum_append] at hp12
            have hw1 : listSum (morphWord m ⟨1, by decide⟩) = fib (m + 1) := by
              rw [morphWord_sum]; exact (a2_weights_fib m).1
            have hw11 : listSum (morphWord (m + 1) ⟨1, by decide⟩) = fib (m + 2) := by
              rw [morphWord_sum]; exact (a2_weights_fib (m + 1)).1
            have hf3 : fib (m + 3) = fib (m + 2) + fib (m + 1) := fib_two_add (m + 1)
            have hf4 : fib (m + 2 + 2) = fib (m + 3) + fib (m + 2) := fib_two_add (m + 2)
            have hfgoal : fib (m + 1 + 1 + 2) = fib (m + 2 + 2) := rfl
            omega
    · exact a2_cross_block_pair12 e k hk
    · calc listSum (((morphWord e ⟨2, by decide⟩ ++ morphWord e ⟨3, by decide⟩).drop k).take (2 ^ e))
          ≤ listSum ((morphWord e ⟨2, by decide⟩ ++ morphWord e ⟨3, by decide⟩).drop k) := listSum_take_le _ _
        _ ≤ listSum (morphWord e ⟨2, by decide⟩ ++ morphWord e ⟨3, by decide⟩) := listSum_drop_le _ _
        _ = morphBlockWeight e ⟨2, by decide⟩ + morphBlockWeight e ⟨3, by decide⟩ := by
            rw [listSum_append, morphWord_sum, morphWord_sum]
        _ = fib (e + 2) := by rw [a2_weight_state3, (a2_weights_fib e).2, Nat.add_zero]
    · calc listSum (((morphWord e ⟨3, by decide⟩ ++ morphWord e ⟨1, by decide⟩).drop k).take (2 ^ e))
          ≤ listSum ((morphWord e ⟨3, by decide⟩ ++ morphWord e ⟨1, by decide⟩).drop k) := listSum_take_le _ _
        _ ≤ listSum (morphWord e ⟨3, by decide⟩ ++ morphWord e ⟨1, by decide⟩) := listSum_drop_le _ _
        _ = morphBlockWeight e ⟨3, by decide⟩ + morphBlockWeight e ⟨1, by decide⟩ := by
            rw [listSum_append, morphWord_sum, morphWord_sum]
        _ ≤ fib (e + 2) := by
            rw [a2_weight_state3, (a2_weights_fib e).1, Nat.zero_add]
            exact fib_le_succ (e + 1)
    · calc listSum (((morphWord e ⟨3, by decide⟩ ++ morphWord e ⟨2, by decide⟩).drop k).take (2 ^ e))
          ≤ listSum ((morphWord e ⟨3, by decide⟩ ++ morphWord e ⟨2, by decide⟩).drop k) := listSum_take_le _ _
        _ ≤ listSum (morphWord e ⟨3, by decide⟩ ++ morphWord e ⟨2, by decide⟩) := listSum_drop_le _ _
        _ = morphBlockWeight e ⟨3, by decide⟩ + morphBlockWeight e ⟨2, by decide⟩ := by
            rw [listSum_append, morphWord_sum, morphWord_sum]
        _ = fib (e + 2) := by rw [a2_weight_state3, (a2_weights_fib e).2, Nat.zero_add]
    · calc listSum (((morphWord e ⟨3, by decide⟩ ++ morphWord e ⟨3, by decide⟩).drop k).take (2 ^ e))
          ≤ listSum ((morphWord e ⟨3, by decide⟩ ++ morphWord e ⟨3, by decide⟩).drop k) := listSum_take_le _ _
        _ ≤ listSum (morphWord e ⟨3, by decide⟩ ++ morphWord e ⟨3, by decide⟩) := listSum_drop_le _ _
        _ = 0 := by rw [listSum_append, morphWord_sum, a2_weight_state3]
        _ ≤ fib (e + 2) := Nat.zero_le _

/-- Theorem 2 Part 2 (fixed inductive proof over legal pairs `{01, 12, 23, 31, 32, 33}`):
    every length-`2^e` factor straddling `morphWord e a ++ morphWord e b` for any legal
    pair `(a, b) ∈ legalPairsA2` has weight at most `F_{e+2}` for all `e ∈ ℕ`. -/
theorem a2_cross_block_window_le_fib (e : Nat) (a b : Fin 4)
    (hab : (a, b) ∈ legalPairsA2) (k : Nat) (hk : k ≤ 2 ^ e) :
    listSum (((morphWord e a ++ morphWord e b).drop k).take (2 ^ e)) ≤ fib (e + 2) :=
  a2_cross_block_all e (a, b) hab k hk

/-- Explicit 5-dimensional integer linear representation and unimodular `1 ⊕ 2 ⊕ 2`
    block-triangularization for `ρ^ab_{ā_2}` in Theorem 2 Part 2. -/
def intMatMul (A B : List (List Int)) : List (List Int) :=
  let BT := transposeList B
  A.map fun row => BT.map fun col => intVecDot row col

def intMatId (d : Nat) : List (List Int) :=
  (List.range d).map fun i => (List.range d).map fun j => if i == j then 1 else 0

def a2AbV : List Int := [1, 1, 2, 1, 3]
def a2AbU : List Int := [1, 0, 0, 0, 0]

def a2AbM0 : List (List Int) :=
  [[0, 0, 0, -1, -1],
   [1, 0, 1,  0,  0],
   [0, 0, -1, 0,  0],
   [0, 1, 0,  2,  1],
   [0, 0, 1,  0,  1]]

def a2AbM1 : List (List Int) :=
  [[0, 0, 1, 0, 0],
   [0, 0, 0, 1, 0],
   [1, 0, 1, 0, 1],
   [0, 0, 0, 0, 0],
   [0, 1, 0, 1, 1]]

def a2AbP : List (List Int) :=
  [[-1,  0, -2, 1, 0],
   [-1,  1, -3, 0, 1],
   [ 0, -1,  1, 0, 0],
   [ 0, -1,  0, 0, 0],
   [ 1,  1,  2, 0, 0]]

def a2AbPInv : List (List Int) :=
  [[0, 0, -2,  3, 1],
   [0, 0,  0, -1, 0],
   [0, 0,  1, -1, 0],
   [1, 0,  0,  1, 1],
   [0, 1,  1,  1, 1]]

def a2AbB0 : List (List Int) :=
  [[1, -2, 2, 0,  3],
   [0,  0, 1, 0, -1],
   [0,  1, 0, 0, -1],
   [0,  0, 0, 0,  1],
   [0,  0, 0, 1,  1]]

def a2AbB1 : List (List Int) :=
  [[0, 1, -3, -2, 1],
   [0, 0,  0,  0, 0],
   [0, 0,  1,  1, 0],
   [0, 0,  0,  0, 1],
   [0, 0,  0,  1, 1]]

theorem a2_ab_explicit_block_tri :
    intMatMul a2AbP a2AbPInv = intMatId 5 ∧
    intMatMul a2AbPInv a2AbP = intMatId 5 ∧
    intMatMul [a2AbV] a2AbM0 = [a2AbV] ∧
    intMatMul (intMatMul a2AbPInv a2AbM0) a2AbP = a2AbB0 ∧
    intMatMul (intMatMul a2AbPInv a2AbM1) a2AbP = a2AbB1 := by
  decide

private def midC0 : List (List Int) := [[0, 1], [1, 0]]
private def midC1 : List (List Int) := [[0, 0], [0, 1]]
private def midSemigroup : List (List (List Int)) :=
  [midC0,
   midC1,
   intMatId 2,
   [[0, 1], [0, 0]],
   [[0, 0], [1, 0]],
   [[1, 0], [0, 0]],
   [[0, 0], [0, 0]]]

private def entryInMinusOneZeroOne (M : List (List Int)) : Bool :=
  M.all fun row => row.all fun x => (x == -1) || (x == 0) || (x == 1)

theorem a2_ab_middle_semigroup_bounded :
    (midSemigroup.all fun M =>
      entryInMinusOneZeroOne M &&
      (intMatMul M midC0 ∈ midSemigroup) &&
      (intMatMul M midC1 ∈ midSemigroup)) = true := by
  decide

/-! ## 4. Paper C, Theorem 4: Generalized Lucas Companion-Matrix Family `M_{P,Q,d}^{(m)}` -/

def intMat2Mul (A B : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

def lucasMat (P Q : Int) : (Int × Int) × (Int × Int) := ((0, 1), (-Q, P))

def lucasMatPow (P Q : Int) : Nat → (Int × Int) × (Int × Int)
  | 0 => ((1, 0), (0, 1))
  | j + 1 => intMat2Mul (lucasMat P Q) (lucasMatPow P Q j)

def lucasW (P Q : Int) : Nat → Int
  | 0 => 1
  | 1 => 0
  | j + 2 => P * lucasW P Q (j + 1) - Q * lucasW P Q j

private theorem lucasMatPow_step (P Q : Int) (j : Nat) :
    lucasMatPow P Q (j + 1) =
      (((lucasMatPow P Q j).2.1, (lucasMatPow P Q j).2.2),
       (-Q * (lucasMatPow P Q j).1.1 + P * (lucasMatPow P Q j).2.1,
        -Q * (lucasMatPow P Q j).1.2 + P * (lucasMatPow P Q j).2.2)) := by
  simp [lucasMatPow, intMat2Mul, lucasMat]

theorem lucasMat_cayley_hamilton (P Q : Int) (j : Nat) :
    (lucasMatPow P Q (j + 2)).1.1 = P * (lucasMatPow P Q (j + 1)).1.1 - Q * (lucasMatPow P Q j).1.1 ∧
    (lucasMatPow P Q (j + 2)).1.2 = P * (lucasMatPow P Q (j + 1)).1.2 - Q * (lucasMatPow P Q j).1.2 ∧
    (lucasMatPow P Q (j + 2)).2.1 = P * (lucasMatPow P Q (j + 1)).2.1 - Q * (lucasMatPow P Q j).2.1 ∧
    (lucasMatPow P Q (j + 2)).2.2 = P * (lucasMatPow P Q (j + 1)).2.2 - Q * (lucasMatPow P Q j).2.2 := by
  have h1 := lucasMatPow_step P Q j
  have h2 := lucasMatPow_step P Q (j + 1)
  have he11 : (lucasMatPow P Q (j + 1)).1.1 = (lucasMatPow P Q j).2.1 := by rw [h1]
  have he12 : (lucasMatPow P Q (j + 1)).1.2 = (lucasMatPow P Q j).2.2 := by rw [h1]
  have he21 : (lucasMatPow P Q (j + 1)).2.1 = -Q * (lucasMatPow P Q j).1.1 + P * (lucasMatPow P Q j).2.1 := by rw [h1]
  have he22 : (lucasMatPow P Q (j + 1)).2.2 = -Q * (lucasMatPow P Q j).1.2 + P * (lucasMatPow P Q j).2.2 := by rw [h1]
  have hf11 : (lucasMatPow P Q (j + 2)).1.1 = (lucasMatPow P Q (j + 1)).2.1 := by rw [h2]
  have hf12 : (lucasMatPow P Q (j + 2)).1.2 = (lucasMatPow P Q (j + 1)).2.2 := by rw [h2]
  have hf21 : (lucasMatPow P Q (j + 2)).2.1 = -Q * (lucasMatPow P Q (j + 1)).1.1 + P * (lucasMatPow P Q (j + 1)).2.1 := by rw [h2]
  have hf22 : (lucasMatPow P Q (j + 2)).2.2 = -Q * (lucasMatPow P Q (j + 1)).1.2 + P * (lucasMatPow P Q (j + 1)).2.2 := by rw [h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf11, he21, he11, Int.neg_mul]; omega
  · rw [hf12, he22, he12, Int.neg_mul]; omega
  · rw [hf21, he11, Int.neg_mul]; omega
  · rw [hf22, he12, Int.neg_mul]; omega

theorem lucasMatPow_topLeft_eq_w (P Q : Int) :
    ∀ j : Nat, (lucasMatPow P Q j).1.1 = lucasW P Q j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | r
    · rfl
    · rfl
    · have ch := (lucasMat_cayley_hamilton P Q r).1
      rw [ch, ih (r + 1) (by omega), ih r (by omega)]
      rfl

def lucasStepState (P Q d : Int) (st : Int × Int) (k : Int) : Int × Int :=
  (st.2 + d * k, -Q * st.1 + P * st.2)

/-- Theorem 3 Part 1 (`thm:lucas_ap`): two base-`m` steps from `s(0) = (0, 0)` along `n = m y' + x'`
    reach exact state `(d x', -Q d y')`. -/
theorem lucas_two_step_state_eq (P Q d x' y' : Int) :
    lucasStepState P Q d (lucasStepState P Q d (0, 0) y') x' = (d * x', -Q * (d * y')) := by
  simp [lucasStepState]

/-- Theorem 4 Part 2 (`thm:lucas_ap`): for any modulus `m = g * m'` (`g ≥ 1`, `m' ≥ 2`),
    the `(m')^2` states `(g*x, g*y)` (`0 ≤ x, y < m'`) in `(Z/mZ)^2` are pairwise distinguishable
    by `{ε, 0}`. -/
theorem lucas_degenerate_states_distinguishable (g m' : Nat) (hg : 1 ≤ g)
    (x1 y1 x2 y2 : Nat) (hx1 : x1 < m') (hy1 : y1 < m') (hx2 : x2 < m') (hy2 : y2 < m')
    (heps : (g * x1) % (g * m') = (g * x2) % (g * m'))
    (hzero : (g * y1) % (g * m') = (g * y2) % (g * m')) :
    x1 = x2 ∧ y1 = y2 := by
  have hx : g * x1 < g * m' := Nat.mul_lt_mul_of_pos_left hx1 hg
  have hx' : g * x2 < g * m' := Nat.mul_lt_mul_of_pos_left hx2 hg
  have hy : g * y1 < g * m' := Nat.mul_lt_mul_of_pos_left hy1 hg
  have hy' : g * y2 < g * m' := Nat.mul_lt_mul_of_pos_left hy2 hg
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at heps
  rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy'] at hzero
  exact ⟨Nat.eq_of_mul_eq_mul_left hg heps, Nat.eq_of_mul_eq_mul_left hg hzero⟩

/-- Theorem 4 Part 3 (`thm:lucas_ap`): carry-propagation ruler first-difference identity
    for `M_{P,Q,d}^{(m)}` across all `m ∈ ℤ`, `P, Q, d ∈ ℤ`, and valuation `r`:
    replacing trailing digits `0..r-1` from `m-1` to `0` and incrementing `d_r → d_r + 1`
    changes the weighted digit sum by `d * ∑_{j=0}^r w_j (mod m)`. -/
def intPrefixSum (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | r + 1 => intPrefixSum f r + f (r + 1)

theorem lucas_carry_diff_eq_ruler (m : Int) (P Q d dr : Int) (r : Nat) :
    ((d * lucasW P Q r * (dr + 1) -
      (d * lucasW P Q r * dr + d * (m - 1) * (if r = 0 then 0 else intPrefixSum (lucasW P Q) (r - 1)))) % m) =
    ((d * intPrefixSum (lucasW P Q) r) % m) := by
  cases r with
  | zero =>
    simp only [↓reduceIte, intPrefixSum, Int.mul_zero, Int.add_zero]
    rw [Int.mul_add, Int.mul_one]
    have hs : d * lucasW P Q 0 * dr + d * lucasW P Q 0 - d * lucasW P Q 0 * dr = d * lucasW P Q 0 := by omega
    rw [hs]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    let w := lucasW P Q (k + 1)
    let S := intPrefixSum (lucasW P Q) k
    have hstep : intPrefixSum (lucasW P Q) (k + 1) = S + w := rfl
    rw [hstep]
    have h1 : d * w * (dr + 1) - (d * w * dr + d * (m - 1) * S) = d * (S + w) - m * (d * S) := by
      have hm1 : d * (m - 1) * S = m * (d * S) - d * S := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul, ← Int.mul_assoc, Int.mul_comm d m, Int.mul_assoc]
      have hw1 : d * w * (dr + 1) = d * w * dr + d * w := by rw [Int.mul_add, Int.mul_one]
      have hd1 : d * (S + w) = d * S + d * w := Int.mul_add d S w
      omega
    rw [h1, Int.sub_eq_add_neg]
    have hneg : -(m * (d * S)) = m * (-(d * S)) := (Int.mul_neg m (d * S)).symm
    rw [hneg]
    exact Int.add_mul_emod_self_left (d * (S + w)) m (-(d * S))

/-! ## 5. Paper C, Theorems 5 & 6: Dyadic-Shell Perturbation & Closed-Form Telescoping -/

def ilog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 0
  | fuel + 1, k + 2 => 1 + ilog2Aux fuel ((k + 2) / 2)

def ilog2 (n : Nat) : Nat := ilog2Aux (n + 1) n

theorem ilog2Aux_fuel_eq : ∀ (n f : Nat), n < f → ilog2Aux f n = ilog2 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf
    unfold ilog2
    rcases f with _ | f'
    · omega
    · rcases n with _ | _ | k
      · rfl
      · rfl
      · have hs1 : ilog2Aux (f' + 1) (k + 2) = 1 + ilog2Aux f' ((k + 2) / 2) := rfl
        have hs2 : ilog2Aux (k + 2 + 1) (k + 2) = 1 + ilog2Aux (k + 2) ((k + 2) / 2) := rfl
        have hlt : (k + 2) / 2 < k + 2 := by omega
        rw [hs1, hs2, ih _ hlt f' (by omega), ih _ hlt (k + 2) hlt]

theorem ilog2_step (n : Nat) (hn : 2 ≤ n) : ilog2 n = 1 + ilog2 (n / 2) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [hk]
  change 1 + ilog2Aux (k + 2) ((k + 2) / 2) = 1 + ilog2 ((k + 2) / 2)
  rw [ilog2Aux_fuel_eq ((k + 2) / 2) (k + 2) (by omega)]

theorem ilog2_bounds : ∀ n : Nat, 1 ≤ n → 2 ^ ilog2 n ≤ n ∧ n < 2 ^ (ilog2 n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; decide
    · have h2 : 2 ≤ n := by omega
      have hdiv_pos : 1 ≤ n / 2 := by omega
      have hdiv_lt : n / 2 < n := by omega
      have hind := ih (n / 2) hdiv_lt hdiv_pos
      rw [ilog2_step n h2, Nat.add_comm 1 (ilog2 (n / 2))]
      rw [Nat.pow_succ (2 : Nat) (ilog2 (n / 2)), Nat.pow_succ (2 : Nat) (ilog2 (n / 2) + 1)]
      omega

theorem ilog2_unique (m k : Nat) (hlo : 2 ^ k ≤ m) (hhi : m < 2 ^ (k + 1)) :
    ilog2 m = k := by
  have hm1 : 1 ≤ m := by
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  have hb := ilog2_bounds m hm1
  by_cases hlt : ilog2 m < k
  · have hle : 2 ^ (ilog2 m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  · by_cases hgt : k < ilog2 m
    · have hle : 2 ^ (k + 1) ≤ 2 ^ ilog2 m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    · omega

theorem ilog2_succ_dichotomy (n : Nat) (hn : 1 ≤ n) :
    (n + 1 = 2 ^ (ilog2 n + 1) ∧ ilog2 (n + 1) = ilog2 n + 1) ∨
    (n + 1 < 2 ^ (ilog2 n + 1) ∧ ilog2 (n + 1) = ilog2 n) := by
  have hb := ilog2_bounds n hn
  by_cases heq : n + 1 = 2 ^ (ilog2 n + 1)
  · left
    refine ⟨heq, ilog2_unique (n + 1) (ilog2 n + 1) (by omega) ?_⟩
    have hp : 1 ≤ 2 ^ (ilog2 n + 1) := Nat.one_le_pow _ 2 (by decide)
    rw [heq, Nat.pow_succ]
    omega
  · right
    have hlt : n + 1 < 2 ^ (ilog2 n + 1) := by omega
    exact ⟨hlt, ilog2_unique (n + 1) (ilog2 n) (by omega) hlt⟩

def eps3 (n : Nat) : Bool :=
  if n = 0 then false else (ilog2 n % 3 == 1)

/-- Theorem 5 Part 1 (`thm:c24_25`, `eq:diff_24_25`): the dyadic-shell perturbation `ε(n)`
    satisfies `ε(n+1) ≠ ε(n)` (`n ≥ 1`) iff `n + 1 = 2^m` with `3 ∤ m`. -/
theorem eps3_diff_iff (n : Nat) (hn : 1 ≤ n) :
    (eps3 (n + 1) != eps3 n) = true ↔
      (n + 1 = 2 ^ (ilog2 n + 1) ∧ (ilog2 n + 1) % 3 ≠ 0) := by
  have hn1 : n + 1 ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  simp only [eps3, hn1, hn0, ↓reduceIte]
  rcases ilog2_succ_dichotomy n hn with ⟨heq, hk⟩ | ⟨hlt, hk⟩
  · rw [hk, heq]
    have hm3 : ilog2 n % 3 = 0 ∨ ilog2 n % 3 = 1 ∨ ilog2 n % 3 = 2 := by omega
    rcases hm3 with hm | hm | hm
    · have hm1 : (ilog2 n + 1) % 3 = 1 := by omega
      simp [hm, hm1]
    · have hm1 : (ilog2 n + 1) % 3 = 2 := by omega
      simp [hm, hm1]
    · have hm1 : (ilog2 n + 1) % 3 = 0 := by omega
      simp [hm, hm1]
  · rw [hk]
    have hne : n + 1 ≠ 2 ^ (ilog2 n + 1) := by omega
    simp only [bne_self_eq_false]
    constructor
    · intro h; exact absurd h (by decide)
    · intro ⟨hc, _⟩; exact absurd hc hne

private def initA24List : List Int := [2, 4, 6, 10, 14, 17, 20, 22, 24, 28, 32, 36, 40, 44, 48, 50]

def thm5A24Complexity (n : Nat) : Int :=
  if n = 0 then 0
  else if n ≤ 16 then listGetD initA24List (n - 1) 0
  else
    let k := ilog2 n
    let q := 2 ^ (k - 2)
    let r := k % 3
    let ni : Int := Int.ofNat n
    let qi : Int := Int.ofNat q
    if r = 0 then
      if n ≤ 4 * q + 1 then 2 * ni + 4 * qi - 2
      else if n ≤ 7 * q + 1 then 4 * ni - 4 * qi - 4
      else 2 * ni + 10 * qi - 2
    else if r = 1 then
      if n ≤ 4 * q + 1 then 2 * ni + 5 * qi - 2
      else if n ≤ 7 * q + 1 then 4 * ni - 3 * qi - 4
      else 3 * ni + 4 * qi - 3
    else
      if n ≤ 6 * q + 1 then 3 * ni + 2 * qi - 3
      else 2 * ni + 8 * qi - 2

def thm5A24Slope (n : Nat) : Int :=
  if n = 0 then 0 else thm5A24Complexity (n + 1) - thm5A24Complexity n

theorem thm5_a24_telescope (n : Nat) (hn : 1 ≤ n) :
    thm5A24Complexity n = 2 + sumRange thm5A24Slope 1 (n - 1) := by
  have hsub : ∀ j : Nat, 1 ≤ j → thm5A24Slope j = thm5A24Complexity (j + 1) - thm5A24Complexity j := by
    intro j hj
    unfold thm5A24Slope
    simp [Nat.ne_of_gt hj]
  have hsum : sumRange thm5A24Slope 1 (n - 1) =
      sumRange (fun j => thm5A24Complexity (j + 1) - thm5A24Complexity j) 1 (n - 1) := by
    have hgen : ∀ (m : Nat),
        sumRange thm5A24Slope 1 m =
        sumRange (fun j => thm5A24Complexity (j + 1) - thm5A24Complexity j) 1 m := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRange, ih]
        rw [hsub (1 + k) (by omega)]
    exact hgen (n - 1)
  rw [hsum, sumRange_telescope]
  have h1 : 1 + (n - 1) = n := by omega
  have hc1 : thm5A24Complexity 1 = 2 := rfl
  rw [h1, hc1]
  omega

private def initA25List : List Int :=
  [2, 4, 6, 8, 10, 14, 18, 22, 26, 31, 36, 40, 44, 46, 48, 50,
   52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82] ++
  [84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128, 132, 136, 140, 144,
   148, 152, 156, 160, 164, 168, 172, 176, 180, 184, 188, 192, 196, 200, 204, 208]

def thm5A25Complexity (n : Nat) : Int :=
  if n = 0 then 0
  else if n ≤ 64 then listGetD initA25List (n - 1) 0
  else
    let k := ilog2 n
    let u := 2 ^ (k - 4)
    let r := k % 3
    let ni : Int := Int.ofNat n
    let ui : Int := Int.ofNat u
    if r = 0 then
      if n ≤ 16 * u + 1 then 4 * ni - 11 * ui - 4
      else if n ≤ 19 * u + 1 then 5 * ni - 27 * ui - 5
      else if n ≤ 24 * u + 1 then 4 * ni - 8 * ui - 4
      else 2 * ni + 40 * ui - 2
    else if r = 1 then
      2 * ni + 20 * ui - 2
    else
      if n ≤ 16 * u + 1 then 2 * ni + 10 * ui - 2
      else 4 * ni - 22 * ui - 4

def thm5A25Slope (n : Nat) : Int :=
  if n = 0 then 0 else thm5A25Complexity (n + 1) - thm5A25Complexity n

theorem thm5_a25_telescope (n : Nat) (hn : 1 ≤ n) :
    thm5A25Complexity n = 2 + sumRange thm5A25Slope 1 (n - 1) := by
  have hsub : ∀ j : Nat, 1 ≤ j → thm5A25Slope j = thm5A25Complexity (j + 1) - thm5A25Complexity j := by
    intro j hj
    unfold thm5A25Slope
    simp [Nat.ne_of_gt hj]
  have hsum : sumRange thm5A25Slope 1 (n - 1) =
      sumRange (fun j => thm5A25Complexity (j + 1) - thm5A25Complexity j) 1 (n - 1) := by
    have hgen : ∀ (m : Nat),
        sumRange thm5A25Slope 1 m =
        sumRange (fun j => thm5A25Complexity (j + 1) - thm5A25Complexity j) 1 m := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRange, ih]
        rw [hsub (1 + k) (by omega)]
    exact hgen (n - 1)
  rw [hsum, sumRange_telescope]
  have h1 : 1 + (n - 1) = n := by omega
  have hc1 : thm5A25Complexity 1 = 2 := rfl
  rw [h1, hc1]
  omega

/-! ### Split-batch pure-kernel Right-Krylov certification of Walnut `.mpl` linear reps (zero `native_decide`) -/

private theorem range_all_eq_append_cd (a b : Nat) (P : Nat → Bool) :
    (List.range (a + b)).all P = ((List.range a).all P && (List.range b).all (fun t => P (a + t))) := by
  have hsplit : List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
    induction b with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc]
  rw [hsplit, List.all_append, List.all_map]
  rfl

private theorem stitch2_all (c1 c2 : Nat) (P : Nat → Bool)
    (h1 : (List.range c1).all (fun t => P (0 + t)) = true)
    (h2 : (List.range c2).all (fun t => P (c1 + t)) = true) :
    (List.range (c1 + c2)).all P = true := by
  rw [range_all_eq_append_cd c1 c2 P, Bool.and_eq_true]
  exact ⟨by simpa using h1, h2⟩

private theorem stitch4_all_cd (c1 c2 c3 c4 : Nat) (P : Nat → Bool)
    (h1 : (List.range c1).all (fun t => P (0 + t)) = true)
    (h2 : (List.range c2).all (fun t => P (c1 + t)) = true)
    (h3 : (List.range c3).all (fun t => P ((c1 + c2) + t)) = true)
    (h4 : (List.range c4).all (fun t => P ((c1 + c2 + c3) + t)) = true) :
    (List.range (c1 + c2 + c3 + c4)).all P = true := by
  rw [range_all_eq_append_cd (c1 + c2 + c3) c4 P, Bool.and_eq_true]
  refine ⟨?_, h4⟩
  rw [range_all_eq_append_cd (c1 + c2) c3 P, Bool.and_eq_true]
  exact ⟨stitch2_all c1 c2 P h1 h2, h3⟩

private theorem stitch5_all_cd (c1 c2 c3 c4 c5 : Nat) (P : Nat → Bool)
    (h1 : (List.range c1).all (fun t => P (0 + t)) = true)
    (h2 : (List.range c2).all (fun t => P (c1 + t)) = true)
    (h3 : (List.range c3).all (fun t => P ((c1 + c2) + t)) = true)
    (h4 : (List.range c4).all (fun t => P ((c1 + c2 + c3) + t)) = true)
    (h5 : (List.range c5).all (fun t => P ((c1 + c2 + c3 + c4) + t)) = true) :
    (List.range (c1 + c2 + c3 + c4 + c5)).all P = true := by
  rw [range_all_eq_append_cd (c1 + c2 + c3 + c4) c5 P, Bool.and_eq_true]
  exact ⟨stitch4_all_cd c1 c2 c3 c4 P h1 h2 h3 h4, h5⟩

private theorem checkRightKrylov_of_digits_cd (cert : RightKrylovCert)
    (hhdr : checkKrylovHeader cert = true)
    (hdigs : (List.range cert.q).all (fun dg =>
      checkKrylovDigitLen cert dg && (List.range cert.r).all (checkKrylovStep cert dg)) = true) :
    checkRightKrylov cert.q cert.dA cert.dB cert.r cert.vA cert.uA cert.vB cert.uB cert.dT
      cert.kCols cert.TCols cert.sparseMatsA cert.sparseMatsB = true := by
  unfold checkRightKrylov
  unfold checkKrylovHeader at hhdr
  simp only [Bool.and_eq_true] at hhdr ⊢
  exact ⟨hhdr, hdigs⟩

-- 1. `a_{16}` (`Theorem 6 + Table 4`, q=2, dA=153, dB=45, r=47, dT=16)
theorem a16_hdr_ok : checkKrylovHeader a16SlopeCert = true := by decide
theorem a16_len_ok : (List.range 2).all (checkKrylovDigitLen a16SlopeCert) = true := by decide
theorem a16_d0_s0 : checkKrylovDigitSlice a16SlopeCert 0 0 12 = true := by decide
theorem a16_d0_s1 : checkKrylovDigitSlice a16SlopeCert 0 12 12 = true := by decide
theorem a16_d0_s2 : checkKrylovDigitSlice a16SlopeCert 0 24 12 = true := by decide
theorem a16_d0_s3 : checkKrylovDigitSlice a16SlopeCert 0 36 11 = true := by decide
theorem a16_d1_s0 : checkKrylovDigitSlice a16SlopeCert 1 0 12 = true := by decide
theorem a16_d1_s1 : checkKrylovDigitSlice a16SlopeCert 1 12 12 = true := by decide
theorem a16_d1_s2 : checkKrylovDigitSlice a16SlopeCert 1 24 12 = true := by decide
theorem a16_d1_s3 : checkKrylovDigitSlice a16SlopeCert 1 36 11 = true := by decide

theorem a16_checkRightKrylov :
    checkRightKrylov a16SlopeCert.q a16SlopeCert.dA a16SlopeCert.dB a16SlopeCert.r
      a16SlopeCert.vA a16SlopeCert.uA a16SlopeCert.vB a16SlopeCert.uB a16SlopeCert.dT
      a16SlopeCert.kCols a16SlopeCert.TCols a16SlopeCert.sparseMatsA a16SlopeCert.sparseMatsB = true := by
  apply checkRightKrylov_of_digits_cd a16SlopeCert a16_hdr_ok
  change (List.range 2).all (fun dg =>
    checkKrylovDigitLen a16SlopeCert dg && (List.range (12 + 12 + 12 + 11)).all (checkKrylovStep a16SlopeCert dg)) = true
  have hlen := a16_len_ok
  rw [List.all_eq_true] at hlen ⊢
  intro dg hdg
  rw [Bool.and_eq_true]
  refine ⟨hlen dg hdg, ?_⟩
  rw [List.mem_range] at hdg
  have hc : dg = 0 ∨ dg = 1 := by omega
  rcases hc with rfl | rfl
  · exact stitch4_all_cd 12 12 12 11 (checkKrylovStep a16SlopeCert 0) a16_d0_s0 a16_d0_s1 a16_d0_s2 a16_d0_s3
  · exact stitch4_all_cd 12 12 12 11 (checkKrylovStep a16SlopeCert 1) a16_d1_s0 a16_d1_s1 a16_d1_s2 a16_d1_s3

theorem a16_walnut_eq_thm6_slope (w : List (Fin 2)) :
    sparseLinRepEval a16SlopeCert.vA a16SlopeCert.sparseMatsA a16SlopeCert.uA w =
    sparseLinRepEval a16SlopeCert.vB a16SlopeCert.sparseMatsB a16SlopeCert.uB w :=
  rightKrylov_eval_eq a16SlopeCert.q a16SlopeCert.dA a16SlopeCert.dB a16SlopeCert.r
    a16SlopeCert.vA a16SlopeCert.uA a16SlopeCert.vB a16SlopeCert.uB a16SlopeCert.dT
    a16SlopeCert.kCols a16SlopeCert.TCols a16SlopeCert.sparseMatsA a16SlopeCert.sparseMatsB
    a16_checkRightKrylov w

-- 2. `a_{21}` (`Theorem 6 + Table 4`, q=2, dA=202, dB=55, r=49, dT=1)
theorem a21_hdr_ok : checkKrylovHeader a21SlopeCert = true := by decide
theorem a21_len_ok : (List.range 2).all (checkKrylovDigitLen a21SlopeCert) = true := by decide
theorem a21_d0_s0 : checkKrylovDigitSlice a21SlopeCert 0 0 10 = true := by decide
theorem a21_d0_s1 : checkKrylovDigitSlice a21SlopeCert 0 10 10 = true := by decide
theorem a21_d0_s2 : checkKrylovDigitSlice a21SlopeCert 0 20 10 = true := by decide
theorem a21_d0_s3 : checkKrylovDigitSlice a21SlopeCert 0 30 10 = true := by decide
theorem a21_d0_s4 : checkKrylovDigitSlice a21SlopeCert 0 40 9 = true := by decide
theorem a21_d1_s0 : checkKrylovDigitSlice a21SlopeCert 1 0 10 = true := by decide
theorem a21_d1_s1 : checkKrylovDigitSlice a21SlopeCert 1 10 10 = true := by decide
theorem a21_d1_s2 : checkKrylovDigitSlice a21SlopeCert 1 20 10 = true := by decide
theorem a21_d1_s3 : checkKrylovDigitSlice a21SlopeCert 1 30 10 = true := by decide
theorem a21_d1_s4 : checkKrylovDigitSlice a21SlopeCert 1 40 9 = true := by decide

theorem a21_checkRightKrylov :
    checkRightKrylov a21SlopeCert.q a21SlopeCert.dA a21SlopeCert.dB a21SlopeCert.r
      a21SlopeCert.vA a21SlopeCert.uA a21SlopeCert.vB a21SlopeCert.uB a21SlopeCert.dT
      a21SlopeCert.kCols a21SlopeCert.TCols a21SlopeCert.sparseMatsA a21SlopeCert.sparseMatsB = true := by
  apply checkRightKrylov_of_digits_cd a21SlopeCert a21_hdr_ok
  change (List.range 2).all (fun dg =>
    checkKrylovDigitLen a21SlopeCert dg && (List.range (10 + 10 + 10 + 10 + 9)).all (checkKrylovStep a21SlopeCert dg)) = true
  have hlen := a21_len_ok
  rw [List.all_eq_true] at hlen ⊢
  intro dg hdg
  rw [Bool.and_eq_true]
  refine ⟨hlen dg hdg, ?_⟩
  rw [List.mem_range] at hdg
  have hc : dg = 0 ∨ dg = 1 := by omega
  rcases hc with rfl | rfl
  · exact stitch5_all_cd 10 10 10 10 9 (checkKrylovStep a21SlopeCert 0) a21_d0_s0 a21_d0_s1 a21_d0_s2 a21_d0_s3 a21_d0_s4
  · exact stitch5_all_cd 10 10 10 10 9 (checkKrylovStep a21SlopeCert 1) a21_d1_s0 a21_d1_s1 a21_d1_s2 a21_d1_s3 a21_d1_s4

theorem a21_walnut_eq_thm6_slope (w : List (Fin 2)) :
    sparseLinRepEval a21SlopeCert.vA a21SlopeCert.sparseMatsA a21SlopeCert.uA w =
    sparseLinRepEval a21SlopeCert.vB a21SlopeCert.sparseMatsB a21SlopeCert.uB w :=
  rightKrylov_eval_eq a21SlopeCert.q a21SlopeCert.dA a21SlopeCert.dB a21SlopeCert.r
    a21SlopeCert.vA a21SlopeCert.uA a21SlopeCert.vB a21SlopeCert.uB a21SlopeCert.dT
    a21SlopeCert.kCols a21SlopeCert.TCols a21SlopeCert.sparseMatsA a21SlopeCert.sparseMatsB
    a21_checkRightKrylov w

-- 3. `a_{24}` (`Theorem 5`, q=2, dA=35, dB=23, r=16, dT=2)
theorem a24_checkRightKrylov :
    checkRightKrylov a24SlopeCert.q a24SlopeCert.dA a24SlopeCert.dB a24SlopeCert.r
      a24SlopeCert.vA a24SlopeCert.uA a24SlopeCert.vB a24SlopeCert.uB a24SlopeCert.dT
      a24SlopeCert.kCols a24SlopeCert.TCols a24SlopeCert.sparseMatsA a24SlopeCert.sparseMatsB = true := by
  decide

theorem a24_walnut_eq_thm5_slope (w : List (Fin 2)) :
    sparseLinRepEval a24SlopeCert.vA a24SlopeCert.sparseMatsA a24SlopeCert.uA w =
    sparseLinRepEval a24SlopeCert.vB a24SlopeCert.sparseMatsB a24SlopeCert.uB w :=
  rightKrylov_eval_eq a24SlopeCert.q a24SlopeCert.dA a24SlopeCert.dB a24SlopeCert.r
    a24SlopeCert.vA a24SlopeCert.uA a24SlopeCert.vB a24SlopeCert.uB a24SlopeCert.dT
    a24SlopeCert.kCols a24SlopeCert.TCols a24SlopeCert.sparseMatsA a24SlopeCert.sparseMatsB
    a24_checkRightKrylov w

-- 4. `a_{25}` (`Theorem 5`, q=2, dA=37, dB=25, r=14, dT=2)
theorem a25_checkRightKrylov :
    checkRightKrylov a25SlopeCert.q a25SlopeCert.dA a25SlopeCert.dB a25SlopeCert.r
      a25SlopeCert.vA a25SlopeCert.uA a25SlopeCert.vB a25SlopeCert.uB a25SlopeCert.dT
      a25SlopeCert.kCols a25SlopeCert.TCols a25SlopeCert.sparseMatsA a25SlopeCert.sparseMatsB = true := by
  decide

theorem a25_walnut_eq_thm5_slope (w : List (Fin 2)) :
    sparseLinRepEval a25SlopeCert.vA a25SlopeCert.sparseMatsA a25SlopeCert.uA w =
    sparseLinRepEval a25SlopeCert.vB a25SlopeCert.sparseMatsB a25SlopeCert.uB w :=
  rightKrylov_eval_eq a25SlopeCert.q a25SlopeCert.dA a25SlopeCert.dB a25SlopeCert.r
    a25SlopeCert.vA a25SlopeCert.uA a25SlopeCert.vB a25SlopeCert.uB a25SlopeCert.dT
    a25SlopeCert.kCols a25SlopeCert.TCols a25SlopeCert.sparseMatsA a25SlopeCert.sparseMatsB
    a25_checkRightKrylov w

/-! ### Theorem 6 Table 4 Period-6 Jump Integration for `a_16` and `a_21` (`k ≥ 5`) -/

def a16Table4Jumps : Nat → List (Int × Int × Int)
  | 5 => [(4, 0, 1), (4, 4, 1), (5, 2, -1), (7, 2, -1)]
  | 0 => [(4, 0, 2), (5, 0, -1), (7, 0, -1)]
  | 1 => [(4, 2, 2), (5, 4, -1), (7, 0, -1)]
  | 2 => [(4, 0, 1), (4, 2, 1), (5, 0, -1), (7, 2, -1)]
  | _ => [(4, 0, 1), (4, 2, 1), (5, 2, -1), (7, 0, -1)]

def a21Table4Jumps : Nat → List (Int × Int × Int)
  | 5 => [(4, 0, 1), (4, 2, 1), (4, 4, 1), (5, 0, -1), (5, 2, -1), (7, 2, -1)]
  | 0 => [(4, 0, 2), (4, 2, 1), (5, 0, -1), (5, 4, -1), (7, 0, -1)]
  | 1 => [(4, 2, 2), (4, 4, 1), (5, 2, -1), (5, 4, -1), (7, 0, -1)]
  | 2 => [(4, 0, 2), (4, 2, 1), (5, 0, -1), (5, 2, -1), (7, 2, -1)]
  | 3 => [(4, 0, 1), (4, 2, 1), (4, 4, 1), (5, 2, -2), (7, 0, -1)]
  | _ => [(4, 0, 1), (4, 2, 2), (5, 2, -1), (5, 4, -1), (7, 0, -1)]

def jumpSumDelta (xs : List (Int × Int × Int)) : Int :=
  xs.foldl (fun acc (_, _, dj) => acc + dj) 0

def jumpSumWeighted (xs : List (Int × Int × Int)) : Int :=
  xs.foldl (fun acc (c, _, dj) => acc + dj * (8 - c)) 0

def jumpSumOffset (xs : List (Int × Int × Int)) : Int :=
  xs.foldl (fun acc (_, o, dj) => acc + dj * o) 0

theorem thm6_a16_jump_invariants :
    ((List.range 6).all fun r =>
      let js := a16Table4Jumps r
      (jumpSumDelta js == 0) && (jumpSumWeighted js == 4) && (jumpSumOffset js == 0)) = true := by
  decide

theorem thm6_a21_jump_invariants :
    ((List.range 6).all fun r =>
      let js := a21Table4Jumps r
      let expOff : Int := if r % 2 == 0 then -2 else 2
      (jumpSumDelta js == 0) && (jumpSumWeighted js == 5) && (jumpSumOffset js == expOff)) = true := by
  decide

/-- Theorem 6 Part 1 (`eq:p16_pow2`): integrating `Δp = 12 * 4q + 4q = 13 * 2^k` from `p(32) = 372`
    yields `p_{a_16}(2^k) = 13 * 2^k - 44` for all `k ≥ 5`. -/
theorem thm6_a16_pow2_eq (p : Nat → Int)
    (hbase : p 5 = 372)
    (hstep : ∀ k, 5 ≤ k → p (k + 1) - p k = 12 * (4 * (2 : Int) ^ (k - 2)) + 4 * (2 : Int) ^ (k - 2)) :
    ∀ k, 5 ≤ k → p k = 13 * (2 : Int) ^ k - 44 := by
  intro k hk
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hr5 : r + 1 = 5
    · rw [hr5, hbase]; decide
    · have hr_ge : 5 ≤ r := by omega
      have hih := ih hr_ge
      have hdiff := hstep r hr_ge
      obtain ⟨t, ht⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
      have h2 : (2 : Int) ^ 2 = 4 := rfl
      have h3 : (2 : Int) ^ 3 = 8 := rfl
      have hpow1 : (2 : Int) ^ r = 4 * (2 : Int) ^ (r - 2) := by
        rw [ht, Nat.add_sub_cancel, Int.pow_add, h2, Int.mul_comm]
      have hpow2 : (2 : Int) ^ (r + 1) = 8 * (2 : Int) ^ (r - 2) := by
        rw [ht, Nat.add_sub_cancel, show t + 2 + 1 = t + 3 from by omega, Int.pow_add, h3, Int.mul_comm]
      rw [hpow1] at hih
      rw [hpow2]
      omega

/-- Theorem 6 Part 2 (`eq:p21_pow2`): integrating `Δp = 53 * 2^{k-2} - (-1)^k * 2` from
    `p_{a_21}(32) = 380` yields `p_{a_21}(2^k) = 53 * 2^{k-2} - (46 if k even else 44)` for all `k ≥ 5`
    (fixing the lower boundary: at `k = 4`, `p_{a_21}(16) = 164 ≠ 166`). -/
theorem thm6_a21_pow2_eq (p : Nat → Int)
    (hbase : p 5 = 380)
    (hstep : ∀ k, 5 ≤ k →
      p (k + 1) - p k = 53 * (2 : Int) ^ (k - 2) - (if k % 2 = 0 then -2 else 2)) :
    ∀ k, 5 ≤ k →
      p k = 53 * (2 : Int) ^ (k - 2) - (if k % 2 = 0 then 46 else 44) := by
  intro k hk
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hr5 : r + 1 = 5
    · rw [hr5, hbase]; decide
    · have hr_ge : 5 ≤ r := by omega
      have hih := ih hr_ge
      have hdiff := hstep r hr_ge
      have hk1 : r + 1 - 2 = (r - 2) + 1 := by omega
      have hpow : (2 : Int) ^ (r + 1 - 2) = 2 * (2 : Int) ^ (r - 2) := by
        rw [hk1, Int.pow_succ]; exact Int.mul_comm _ 2
      rw [hpow]
      by_cases hpar : r % 2 = 0
      · have hpar1 : (r + 1) % 2 ≠ 0 := by omega
        simp only [hpar, ↓reduceIte, hpar1] at hdiff hih ⊢
        omega
      · have hpar1 : (r + 1) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte, hpar1] at hdiff hih ⊢
        omega

end MetaSeqFormal.PaperC

import MetaSeqFormal.PaperBStern
import MetaSeqFormal.PaperD

/-!
Unconditional Layer-4 Certifications (Zero Typeclass/Domain Assumptions):
1. Explicit constructive `QSqrt.OrderedSqrtDomain D` instances over `Z[√D] ≅ Z × Z`
   (proven purely in Lean 4 via Brahmagupta's identity and mod-3 / mod-5 infinite descent)
   for ALL discriminants `D ∈ {1, 5, 17, 577}` appearing in Papers B, C, and D.
2. Hypothesis-free concrete JSR polytope theorems for `b2Cert` (`D = 17`), `v1Cert` (`D = 577`),
   and ALL 8 Suite 3 benchmarks (`a2Proto`, `W03_m2`, `b_2`, `a_V1`, `B2_14`, `M2_mul3_both`,
   `M2_add_c2_2`, and `rho_ab(a_2 mod 2)`).
3. Unconditional Lean 4 proof (`modStern3_unconditionally_aperiodic`) that `ModStern3` is
   NOT ultimately periodic for ANY period `p ≥ 1` (discharging the bounded `1 ≤ p ≤ 8` Walnut query).
Zero `sorry`, zero `native_decide`, zero custom `axiom`.
-/

namespace MetaSeqFormal.UnconditionalCerts

open MetaSeqFormal
open MetaSeqFormal.PolytopeCerts
open MetaSeqFormal.PolytopeCertsCD
open MetaSeqFormal.PaperBStern
open MetaSeqFormal.PaperD

/-! ## 1. Constructive Ordered Integral Domains `Z[√D]` for Non-Square `D ∈ {5, 17, 577}` -/

def zsqrtAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def zsqrtNeg (x : Int × Int) : Int × Int := (-x.1, -x.2)
def zsqrtMul (D : Int) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 + D * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)

def zsqrtNonneg (D : Int) (x : Int × Int) : Prop :=
  (0 ≤ x.1 ∧ 0 ≤ x.2) ∨
  (0 ≤ x.1 ∧ x.2 < 0 ∧ D * (x.2 * x.2) ≤ x.1 * x.1) ∨
  (x.1 < 0 ∧ 0 < x.2 ∧ x.1 * x.1 ≤ D * (x.2 * x.2))

def zsqrtLe (D : Int) (x y : Int × Int) : Prop :=
  zsqrtNonneg D (zsqrtAdd y (zsqrtNeg x))

private theorem zsqrtLe_zero_iff (D : Int) (x : Int × Int) :
    zsqrtLe D (0, 0) x ↔ zsqrtNonneg D x := by
  have heq : zsqrtAdd x (zsqrtNeg (0, 0)) = x := by
    cases x; dsimp [zsqrtAdd, zsqrtNeg]; congr 1 <;> omega
  dsimp [zsqrtLe]; rw [heq]

private theorem int_sq_le_sq {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u * u ≤ v * v) : u ≤ v := by
  by_cases hle : u ≤ v
  · exact hle
  · have hgt : v < u := by omega
    have hm1 : v * v ≤ v * u := Int.mul_le_mul_of_nonneg_left (by omega) hv
    have hm2 : v * u < u * u := Int.mul_lt_mul_of_pos_right hgt (by omega)
    omega

private theorem int_sq_lt_sq {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u * u < v * v) : u < v := by
  by_cases hlt : u < v
  · exact hlt
  · have hge : v ≤ u := by omega
    have hm1 : v * v ≤ v * u := Int.mul_le_mul_of_nonneg_left hge hv
    have hm2 : v * u ≤ u * u := Int.mul_le_mul_of_nonneg_right hge hu
    omega

private theorem d_pq_sq_ident (D P Q : Int) :
    (D * (P * Q)) * (D * (P * Q)) = (D * (P * P)) * (D * (Q * Q)) := by
  have hPQ : (P * Q) * (P * Q) = (P * P) * (Q * Q) := by
    rw [Int.mul_assoc, ← Int.mul_assoc Q P Q, Int.mul_comm Q P, Int.mul_assoc P Q Q, ← Int.mul_assoc]
  rw [Int.mul_assoc D (P * Q), ← Int.mul_assoc (P * Q) D (P * Q), Int.mul_comm (P * Q) D,
      Int.mul_assoc D (P * Q) (P * Q), hPQ,
      Int.mul_assoc D (P * P), ← Int.mul_assoc (P * P) D (Q * Q), Int.mul_comm (P * P) D,
      Int.mul_assoc D (P * P) (Q * Q)]

private theorem uv_sq_ident (U V : Int) : (U * V) * (U * V) = (U * U) * (V * V) := by
  rw [Int.mul_assoc, ← Int.mul_assoc V U V, Int.mul_comm V U, Int.mul_assoc U V V, ← Int.mul_assoc]

private theorem add_sq_expand (U V : Int) : (U + V) * (U + V) = U * U + 2 * (U * V) + V * V := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm V U]; omega

private theorem d_add_sq_expand (D P Q : Int) :
    D * ((P + Q) * (P + Q)) = D * (P * P) + 2 * (D * (P * Q)) + D * (Q * Q) := by
  rw [add_sq_expand P Q, Int.mul_add, Int.mul_add, ← Int.mul_assoc D 2, Int.mul_comm D 2, Int.mul_assoc 2 D]

private theorem sq_sum_lower (D U V P Q : Int)
    (hD : 0 < D) (hU : 0 ≤ U) (hV : 0 ≤ V) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h1 : D * (P * P) ≤ U * U) (h2 : D * (Q * Q) ≤ V * V) :
    D * ((P + Q) * (P + Q)) ≤ (U + V) * (U + V) := by
  have hsq : (D * (P * Q)) * (D * (P * Q)) ≤ (U * V) * (U * V) := by
    rw [d_pq_sq_ident, uv_sq_ident]
    have s1 : (D * (P * P)) * (D * (Q * Q)) ≤ (U * U) * (D * (Q * Q)) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega) (Int.mul_nonneg hQ hQ))
    have s2 : (U * U) * (D * (Q * Q)) ≤ (U * U) * (V * V) :=
      Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hU hU)
    omega
  have hle : D * (P * Q) ≤ U * V :=
    int_sq_le_sq (Int.mul_nonneg (by omega) (Int.mul_nonneg hP hQ)) (Int.mul_nonneg hU hV) hsq
  rw [d_add_sq_expand, add_sq_expand]; omega

private theorem sq_sum_upper (D U V P Q : Int)
    (hD : 0 < D) (hU : 0 ≤ U) (hV : 0 ≤ V) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h1 : U * U ≤ D * (P * P)) (h2 : V * V ≤ D * (Q * Q)) :
    (U + V) * (U + V) ≤ D * ((P + Q) * (P + Q)) := by
  have hsq : (U * V) * (U * V) ≤ (D * (P * Q)) * (D * (P * Q)) := by
    rw [uv_sq_ident, d_pq_sq_ident]
    have s1 : (U * U) * (V * V) ≤ (D * (P * P)) * (V * V) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hV hV)
    have s2 : (D * (P * P)) * (V * V) ≤ (D * (P * P)) * (D * (Q * Q)) :=
      Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg (by omega) (Int.mul_nonneg hP hP))
    omega
  have hle : U * V ≤ D * (P * Q) :=
    int_sq_le_sq (Int.mul_nonneg hU hV) (Int.mul_nonneg (by omega) (Int.mul_nonneg hP hQ)) hsq
  rw [add_sq_expand, d_add_sq_expand]; omega

private theorem sq_sum_strict_upper (D U V P Q : Int)
    (hD : 0 < D) (hU : 0 ≤ U) (hV : 0 ≤ V) (hP : 0 < P) (hQ : 0 < Q)
    (h1 : U * U < D * (P * P)) (h2 : V * V ≤ D * (Q * Q)) :
    (U + V) * (U + V) < D * ((P + Q) * (P + Q)) := by
  have hDQ2 : 0 < D * (Q * Q) := Int.mul_pos hD (Int.mul_pos hQ hQ)
  have hsq : (U * V) * (U * V) < (D * (P * Q)) * (D * (P * Q)) := by
    rw [uv_sq_ident, d_pq_sq_ident]
    have s1 : (U * U) * (V * V) ≤ (U * U) * (D * (Q * Q)) :=
      Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hU hU)
    have s2 : (U * U) * (D * (Q * Q)) < (D * (P * P)) * (D * (Q * Q)) :=
      Int.mul_lt_mul_of_pos_right h1 hDQ2
    omega
  have hlt : U * V < D * (P * Q) :=
    int_sq_lt_sq (Int.mul_nonneg hU hV) (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) hsq
  rw [add_sq_expand, d_add_sq_expand]; omega

private theorem sq_sum_strict_lower (D U V P Q : Int)
    (hD : 0 < D) (hU : 0 < U) (hV : 0 < V) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h1 : D * (P * P) < U * U) (h2 : D * (Q * Q) ≤ V * V) :
    D * ((P + Q) * (P + Q)) < (U + V) * (U + V) := by
  have hV2 : 0 < V * V := Int.mul_pos hV hV
  have hsq : (D * (P * Q)) * (D * (P * Q)) < (U * V) * (U * V) := by
    rw [d_pq_sq_ident, uv_sq_ident]
    have s1 : (D * (P * P)) * (D * (Q * Q)) ≤ (D * (P * P)) * (V * V) :=
      Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg (by omega) (Int.mul_nonneg hP hP))
    have s2 : (D * (P * P)) * (V * V) < (U * U) * (V * V) :=
      Int.mul_lt_mul_of_pos_right h1 hV2
    omega
  have hlt : D * (P * Q) < U * V :=
    int_sq_lt_sq (Int.mul_nonneg (by omega) (Int.mul_nonneg hP hQ)) (Int.mul_nonneg (by omega) (by omega)) hsq
  rw [d_add_sq_expand, add_sq_expand]; omega

private theorem zsqrtNonneg_add_mixed (D a1 b1 a2 b2 : Int) (hD : 0 < D)
    (hA : 0 ≤ a1 ∧ b1 < 0 ∧ D * (b1 * b1) ≤ a1 * a1)
    (hB : a2 < 0 ∧ 0 < b2 ∧ a2 * a2 ≤ D * (b2 * b2)) :
    zsqrtNonneg D (a1 + a2, b1 + b2) := by
  rcases hA with ⟨ha1, hb1, hcmp1⟩
  rcases hB with ⟨ha2, hb2, hcmp2⟩
  dsimp [zsqrtNonneg]
  by_cases hs1 : 0 ≤ a1 + a2
  · by_cases hs2 : 0 ≤ b1 + b2
    · exact Or.inl ⟨hs1, hs2⟩
    · right; left; refine ⟨hs1, by omega, ?_⟩
      by_cases hcmp : (a1 + a2) * (a1 + a2) < D * ((b1 + b2) * (b1 + b2))
      · have heqP : (-(b1 + b2)) * (-(b1 + b2)) = (b1 + b2) * (b1 + b2) := Int.neg_mul_neg ..
        have heqV : (-a2) * (-a2) = a2 * a2 := Int.neg_mul_neg ..
        have heqB1 : (-b1) * (-b1) = b1 * b1 := Int.neg_mul_neg ..
        have hbad := sq_sum_strict_upper D (a1 + a2) (-a2) (-(b1 + b2)) b2 hD hs1 (by omega) (by omega) hb2
          (by rw [heqP]; exact hcmp) (by rw [heqV]; exact hcmp2)
        have hU : (a1 + a2 + -a2) = a1 := by omega
        have hP : (-(b1 + b2) + b2) = -b1 := by omega
        rw [hU, hP, heqB1] at hbad; omega
      · omega
  · by_cases hs2 : 0 < b1 + b2
    · right; right; refine ⟨by omega, hs2, ?_⟩
      by_cases hcmp : D * ((b1 + b2) * (b1 + b2)) < (a1 + a2) * (a1 + a2)
      · have heqU : (-(a1 + a2)) * (-(a1 + a2)) = (a1 + a2) * (a1 + a2) := Int.neg_mul_neg ..
        have heqB1 : (-b1) * (-b1) = b1 * b1 := Int.neg_mul_neg ..
        have heqA2 : (-a2) * (-a2) = a2 * a2 := Int.neg_mul_neg ..
        have ha1_pos : 0 < a1 := by
          have : 0 < D * (b1 * b1) := Int.mul_pos hD (by rw [← heqB1]; exact Int.mul_pos (by omega) (by omega))
          by_cases hz : a1 = 0
          · subst hz; omega
          · omega
        have hbad := sq_sum_strict_lower D (-(a1 + a2)) a1 (b1 + b2) (-b1) hD (by omega) ha1_pos (by omega) (by omega)
          (by rw [heqU]; exact hcmp) (by rw [heqB1]; exact hcmp1)
        have hU : (-(a1 + a2) + a1) = -a2 := by omega
        have hP : (b1 + b2 + -b1) = b2 := by omega
        rw [hU, hP, heqA2] at hbad; omega
      · omega
    · exfalso
      have ha_lt : a1 * a1 < (-a2) * (-a2) := by
        have m1 : a1 * a1 ≤ a1 * (-a2) := Int.mul_le_mul_of_nonneg_left (by omega) ha1
        have ha1_pos : 0 < a1 := by
          have heqB1 : (-b1) * (-b1) = b1 * b1 := Int.neg_mul_neg ..
          have : 0 < D * (b1 * b1) := Int.mul_pos hD (by rw [← heqB1]; exact Int.mul_pos (by omega) (by omega))
          by_cases hz : a1 = 0
          · subst hz; omega
          · omega
        have m2 : a1 * (-a2) < (-a2) * (-a2) := Int.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have hb_le : b2 * b2 ≤ (-b1) * (-b1) := by
        have m1 : b2 * b2 ≤ b2 * (-b1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have m2 : b2 * (-b1) ≤ (-b1) * (-b1) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hDb_le : D * (b2 * b2) ≤ D * ((-b1) * (-b1)) := Int.mul_le_mul_of_nonneg_left hb_le (by omega)
      rw [Int.neg_mul_neg a2 a2] at ha_lt
      rw [Int.neg_mul_neg b1 b1] at hDb_le
      omega

private theorem zsqrtNonneg_add_pos_A (D a1 b1 a2 b2 : Int) (hD : 0 < D)
    (h1 : 0 ≤ a1 ∧ 0 ≤ b1) (h2 : 0 ≤ a2 ∧ b2 < 0 ∧ D * (b2 * b2) ≤ a2 * a2) :
    zsqrtNonneg D (a1 + a2, b1 + b2) := by
  dsimp [zsqrtNonneg]
  by_cases hb : 0 ≤ b1 + b2
  · exact Or.inl ⟨by omega, hb⟩
  · right; left; refine ⟨by omega, by omega, ?_⟩
    have hm1 : (-(b1 + b2)) * (-(b1 + b2)) ≤ (-b2) * (-b2) := by
      have s1 : (-(b1 + b2)) * (-(b1 + b2)) ≤ (-(b1 + b2)) * (-b2) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have s2 : (-(b1 + b2)) * (-b2) ≤ (-b2) * (-b2) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    rw [Int.neg_mul_neg, Int.neg_mul_neg] at hm1
    have hD1 : D * ((b1 + b2) * (b1 + b2)) ≤ D * (b2 * b2) := Int.mul_le_mul_of_nonneg_left hm1 (by omega)
    have ha : a2 * a2 ≤ (a1 + a2) * (a1 + a2) := by
      have s1 : a2 * a2 ≤ a2 * (a1 + a2) := Int.mul_le_mul_of_nonneg_left (by omega) h2.1
      have s2 : a2 * (a1 + a2) ≤ (a1 + a2) * (a1 + a2) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    omega

private theorem zsqrtNonneg_add_pos_B (D a1 b1 a2 b2 : Int) (hD : 0 < D)
    (h1 : 0 ≤ a1 ∧ 0 ≤ b1) (h2 : a2 < 0 ∧ 0 < b2 ∧ a2 * a2 ≤ D * (b2 * b2)) :
    zsqrtNonneg D (a1 + a2, b1 + b2) := by
  dsimp [zsqrtNonneg]
  by_cases ha : 0 ≤ a1 + a2
  · exact Or.inl ⟨ha, by omega⟩
  · right; right; refine ⟨by omega, by omega, ?_⟩
    have hm1 : (-(a1 + a2)) * (-(a1 + a2)) ≤ (-a2) * (-a2) := by
      have s1 : (-(a1 + a2)) * (-(a1 + a2)) ≤ (-(a1 + a2)) * (-a2) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have s2 : (-(a1 + a2)) * (-a2) ≤ (-a2) * (-a2) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    rw [Int.neg_mul_neg, Int.neg_mul_neg] at hm1
    have hb : b2 * b2 ≤ (b1 + b2) * (b1 + b2) := by
      have s1 : b2 * b2 ≤ b2 * (b1 + b2) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have s2 : b2 * (b1 + b2) ≤ (b1 + b2) * (b1 + b2) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have hD1 : D * (b2 * b2) ≤ D * ((b1 + b2) * (b1 + b2)) := Int.mul_le_mul_of_nonneg_left hb (by omega)
    omega

private theorem zsqrtNonneg_add (D : Int) (hD : 0 < D) {x y : Int × Int}
    (hx : zsqrtNonneg D x) (hy : zsqrtNonneg D y) : zsqrtNonneg D (zsqrtAdd x y) := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  dsimp [zsqrtNonneg] at hx hy
  dsimp [zsqrtAdd]
  rcases hx with h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2
  · exact Or.inl ⟨by omega, by omega⟩
  · exact zsqrtNonneg_add_pos_A D a1 b1 a2 b2 hD h1 h2
  · exact zsqrtNonneg_add_pos_B D a1 b1 a2 b2 hD h1 h2
  · rw [Int.add_comm a1 a2, Int.add_comm b1 b2]; exact zsqrtNonneg_add_pos_A D a2 b2 a1 b1 hD h2 h1
  · right; left; refine ⟨by omega, by omega, ?_⟩
    have hb : (-(b1 + b2)) = (-b1) + (-b2) := by omega
    have h := sq_sum_lower D a1 a2 (-b1) (-b2) hD h1.1 h2.1 (by omega) (by omega)
      (by rw [Int.neg_mul_neg]; exact h1.2.2) (by rw [Int.neg_mul_neg]; exact h2.2.2)
    rwa [← hb, Int.neg_mul_neg] at h
  · exact zsqrtNonneg_add_mixed D a1 b1 a2 b2 hD h1 h2
  · rw [Int.add_comm a1 a2, Int.add_comm b1 b2]; exact zsqrtNonneg_add_pos_B D a2 b2 a1 b1 hD h2 h1
  · rw [Int.add_comm a1 a2, Int.add_comm b1 b2]; exact zsqrtNonneg_add_mixed D a2 b2 a1 b1 hD h2 h1
  · right; right; refine ⟨by omega, by omega, ?_⟩
    have ha : (-(a1 + a2)) = (-a1) + (-a2) := by omega
    have h := sq_sum_upper D (-a1) (-a2) b1 b2 hD (by omega) (by omega) (by omega) (by omega)
      (by rw [Int.neg_mul_neg]; exact h1.2.2) (by rw [Int.neg_mul_neg]; exact h2.2.2)
    rwa [← ha, Int.neg_mul_neg] at h

private theorem brahmagupta (D a1 b1 a2 b2 : Int) :
    (a1 * a2 + D * (b1 * b2)) * (a1 * a2 + D * (b1 * b2)) -
      D * ((a1 * b2 + b1 * a2) * (a1 * b2 + b1 * a2)) =
    (a1 * a1 - D * (b1 * b1)) * (a2 * a2 - D * (b2 * b2)) := by
  have h1 : (a1 * a2 + D * (b1 * b2)) * (a1 * a2 + D * (b1 * b2)) =
      (a1 * a1) * (a2 * a2) + 2 * (D * ((a1 * a2) * (b1 * b2))) + (D * (b1 * b1)) * (D * (b2 * b2)) := by
    rw [add_sq_expand, uv_sq_ident a1 a2, d_pq_sq_ident D b1 b2]
    have hmid : (a1 * a2) * (D * (b1 * b2)) = D * ((a1 * a2) * (b1 * b2)) := by
      rw [← Int.mul_assoc, Int.mul_comm (a1 * a2) D, Int.mul_assoc]
    rw [hmid]
  have h2 : D * ((a1 * b2 + b1 * a2) * (a1 * b2 + b1 * a2)) =
      (a1 * a1) * (D * (b2 * b2)) + 2 * (D * ((a1 * a2) * (b1 * b2))) + (D * (b1 * b1)) * (a2 * a2) := by
    rw [d_add_sq_expand, uv_sq_ident a1 b2, uv_sq_ident b1 a2]
    have t1 : D * ((a1 * a1) * (b2 * b2)) = (a1 * a1) * (D * (b2 * b2)) := by
      rw [← Int.mul_assoc, Int.mul_comm D (a1 * a1), Int.mul_assoc]
    have t2 : D * ((b1 * b1) * (a2 * a2)) = (D * (b1 * b1)) * (a2 * a2) := by
      rw [← Int.mul_assoc]
    have t3 : (a1 * b2) * (b1 * a2) = (a1 * a2) * (b1 * b2) := by
      rw [Int.mul_assoc a1 b2 (b1 * a2), Int.mul_comm b2 (b1 * a2),
          Int.mul_assoc b1 a2 b2, Int.mul_comm b1 (a2 * b2),
          Int.mul_assoc a2 b2 b1, Int.mul_comm b2 b1, ← Int.mul_assoc a1 a2 (b1 * b2)]
    rw [t1, t2, t3]
  have h3 : (a1 * a1 - D * (b1 * b1)) * (a2 * a2 - D * (b2 * b2)) =
      (a1 * a1) * (a2 * a2) - (a1 * a1) * (D * (b2 * b2)) - (D * (b1 * b1)) * (a2 * a2) +
      (D * (b1 * b1)) * (D * (b2 * b2)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  omega

private theorem zsqrtMul_comm (D : Int) (x y : Int × Int) : zsqrtMul D x y = zsqrtMul D y x := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  dsimp [zsqrtMul]
  congr 1
  · rw [Int.mul_comm a1 a2, Int.mul_comm b1 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm b1 a2, Int.add_comm]

private theorem zsqrtMul_assoc (D : Int) (x y z : Int × Int) :
    zsqrtMul D (zsqrtMul D x y) z = zsqrtMul D x (zsqrtMul D y z) := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩; rcases z with ⟨a3, b3⟩
  dsimp [zsqrtMul]
  congr 1
  · have lhs : (a1 * a2 + D * (b1 * b2)) * a3 + D * ((a1 * b2 + b1 * a2) * b3) =
        a1 * (a2 * a3) + D * (b1 * (b2 * a3)) + a1 * (D * (b2 * b3)) + D * (b1 * (a2 * b3)) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add]
      have p1 : (a1 * a2) * a3 = a1 * (a2 * a3) := Int.mul_assoc ..
      have p2 : (D * (b1 * b2)) * a3 = D * (b1 * (b2 * a3)) := by rw [Int.mul_assoc D, Int.mul_assoc b1]
      have p3 : D * ((a1 * b2) * b3) = a1 * (D * (b2 * b3)) := by
        rw [Int.mul_assoc a1 b2 b3, ← Int.mul_assoc D a1, Int.mul_comm D a1, Int.mul_assoc a1 D]
      have p4 : D * ((b1 * a2) * b3) = D * (b1 * (a2 * b3)) := by rw [Int.mul_assoc b1 a2 b3]
      rw [p1, p2, p3, p4]; omega
    have rhs : a1 * (a2 * a3 + D * (b2 * b3)) + D * (b1 * (a2 * b3 + b2 * a3)) =
        a1 * (a2 * a3) + D * (b1 * (b2 * a3)) + a1 * (D * (b2 * b3)) + D * (b1 * (a2 * b3)) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega
    rw [lhs, rhs]
  · have lhs : (a1 * a2 + D * (b1 * b2)) * b3 + (a1 * b2 + b1 * a2) * a3 =
        a1 * (a2 * b3) + b1 * (D * (b2 * b3)) + a1 * (b2 * a3) + b1 * (a2 * a3) := by
      rw [Int.add_mul, Int.add_mul]
      have p1 : (a1 * a2) * b3 = a1 * (a2 * b3) := Int.mul_assoc ..
      have p2 : (D * (b1 * b2)) * b3 = b1 * (D * (b2 * b3)) := by
        rw [Int.mul_assoc D, Int.mul_assoc b1, ← Int.mul_assoc D b1, Int.mul_comm D b1, Int.mul_assoc b1 D]
      have p3 : (a1 * b2) * a3 = a1 * (b2 * a3) := Int.mul_assoc ..
      have p4 : (b1 * a2) * a3 = b1 * (a2 * a3) := Int.mul_assoc ..
      rw [p1, p2, p3, p4]; omega
    have rhs : a1 * (a2 * b3 + b2 * a3) + b1 * (a2 * a3 + D * (b2 * b3)) =
        a1 * (a2 * b3) + b1 * (D * (b2 * b3)) + a1 * (b2 * a3) + b1 * (a2 * a3) := by
      rw [Int.mul_add, Int.mul_add]; omega
    rw [lhs, rhs]

private theorem zsqrtAdd_mul (D : Int) (x y z : Int × Int) :
    zsqrtMul D (zsqrtAdd x y) z = zsqrtAdd (zsqrtMul D x z) (zsqrtMul D y z) := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩; rcases z with ⟨a3, b3⟩
  dsimp [zsqrtMul, zsqrtAdd]
  congr 1
  · rw [Int.add_mul, Int.add_mul, Int.mul_add]; omega
  · rw [Int.add_mul, Int.add_mul]; omega

private theorem zsqrtNonneg_scale_int (D c : Int) (hc : 0 ≤ c) {x : Int × Int}
    (hx : zsqrtNonneg D x) : zsqrtNonneg D (zsqrtMul D (c, 0) x) := by
  rcases x with ⟨a, b⟩
  dsimp [zsqrtNonneg] at hx
  have hm : zsqrtMul D (c, 0) (a, b) = (c * a, c * b) := by
    dsimp [zsqrtMul]; congr 1 <;> simp
  rw [hm]
  dsimp [zsqrtNonneg]
  by_cases hc0 : c = 0
  · subst hc0; exact Or.inl ⟨by simp, by simp⟩
  · have hc_pos : 0 < c := by omega
    rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, hcmp⟩ | ⟨ha, hb, hcmp⟩
    · exact Or.inl ⟨Int.mul_nonneg hc ha, Int.mul_nonneg hc hb⟩
    · right; left
      refine ⟨Int.mul_nonneg hc ha, Int.mul_neg_of_pos_of_neg hc_pos hb, ?_⟩
      have h1 : (c * c) * (D * (b * b)) ≤ (c * c) * (a * a) :=
        Int.mul_le_mul_of_nonneg_left hcmp (Int.mul_nonneg hc hc)
      have eqL : D * ((c * b) * (c * b)) = (c * c) * (D * (b * b)) := by
        rw [uv_sq_ident c b, ← Int.mul_assoc D (c * c), Int.mul_comm D (c * c), Int.mul_assoc (c * c) D]
      rw [eqL, uv_sq_ident c a]; exact h1
    · right; right
      refine ⟨Int.mul_neg_of_pos_of_neg hc_pos ha, Int.mul_pos hc_pos hb, ?_⟩
      have h1 : (c * c) * (a * a) ≤ (c * c) * (D * (b * b)) :=
        Int.mul_le_mul_of_nonneg_left hcmp (Int.mul_nonneg hc hc)
      have eqR : D * ((c * b) * (c * b)) = (c * c) * (D * (b * b)) := by
        rw [uv_sq_ident c b, ← Int.mul_assoc D (c * c), Int.mul_comm D (c * c), Int.mul_assoc (c * c) D]
      rw [uv_sq_ident c a, eqR]; exact h1

private theorem zsqrtNonneg_scale_sqrt (D c : Int) (hD : 0 < D) (hc : 0 ≤ c) {x : Int × Int}
    (hx : zsqrtNonneg D x) : zsqrtNonneg D (zsqrtMul D (0, c) x) := by
  rcases x with ⟨a, b⟩
  dsimp [zsqrtNonneg] at hx
  have hm : zsqrtMul D (0, c) (a, b) = (D * (c * b), c * a) := by
    dsimp [zsqrtMul]; congr 1 <;> simp
  rw [hm]
  dsimp [zsqrtNonneg]
  by_cases hc0 : c = 0
  · subst hc0; exact Or.inl ⟨by simp, by simp⟩
  · have hc_pos : 0 < c := by omega
    rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, hcmp⟩ | ⟨ha, hb, hcmp⟩
    · exact Or.inl ⟨Int.mul_nonneg (by omega) (Int.mul_nonneg hc hb), Int.mul_nonneg hc ha⟩
    · by_cases ha0 : a = 0
      · subst ha0
        have : 0 < D * (b * b) := by
          have hb2 : (-b) * (-b) = b * b := Int.neg_mul_neg b b
          rw [← hb2]; exact Int.mul_pos hD (Int.mul_pos (by omega) (by omega))
        omega
      · right; right
        have ha_pos : 0 < a := by omega
        refine ⟨Int.mul_neg_of_pos_of_neg hD (Int.mul_neg_of_pos_of_neg hc_pos hb), Int.mul_pos hc_pos ha_pos, ?_⟩
        have eqL : (D * (c * b)) * (D * (c * b)) = D * ((c * c) * (D * (b * b))) := by
          rw [d_pq_sq_ident D c b, Int.mul_comm D (c * c), Int.mul_assoc (c * c) D,
              ← Int.mul_assoc (c * c), Int.mul_comm (c * c) D, Int.mul_assoc D (c * c)]
        have eqR : D * ((c * a) * (c * a)) = D * ((c * c) * (a * a)) := by
          rw [uv_sq_ident c a]
        rw [eqL, eqR]
        exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hcmp (Int.mul_nonneg hc hc)) (by omega)
    · right; left
      refine ⟨Int.mul_nonneg (by omega) (Int.mul_nonneg hc (by omega)), Int.mul_neg_of_pos_of_neg hc_pos ha, ?_⟩
      have eqL : D * ((c * a) * (c * a)) = D * ((c * c) * (a * a)) := by rw [uv_sq_ident c a]
      have eqR : (D * (c * b)) * (D * (c * b)) = D * ((c * c) * (D * (b * b))) := by
        rw [d_pq_sq_ident D c b, Int.mul_comm D (c * c), Int.mul_assoc (c * c) D,
            ← Int.mul_assoc (c * c), Int.mul_comm (c * c) D, Int.mul_assoc D (c * c)]
      rw [eqL, eqR]
      exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hcmp (Int.mul_nonneg hc hc)) (by omega)

private theorem zsqrtNonneg_mul (D : Int) (hD : 0 < D) {x y : Int × Int}
    (hx : zsqrtNonneg D x) (hy : zsqrtNonneg D y) : zsqrtNonneg D (zsqrtMul D x y) := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  dsimp [zsqrtNonneg] at hx hy
  rcases hx with h1 | h1 | h1
  · have hdecomp : (a1, b1) = zsqrtAdd (a1, 0) (0, b1) := by dsimp [zsqrtAdd]; congr 1 <;> omega
    rw [hdecomp, zsqrtAdd_mul]
    exact zsqrtNonneg_add D hD (zsqrtNonneg_scale_int D a1 h1.1 hy) (zsqrtNonneg_scale_sqrt D b1 hD h1.2 hy)
  · rcases hy with h2 | h2 | h2
    · rw [zsqrtMul_comm]
      have hdecomp : (a2, b2) = zsqrtAdd (a2, 0) (0, b2) := by dsimp [zsqrtAdd]; congr 1 <;> omega
      rw [hdecomp, zsqrtAdd_mul]
      exact zsqrtNonneg_add D hD
        (zsqrtNonneg_scale_int D a2 h2.1 (Or.inr (Or.inl h1)))
        (zsqrtNonneg_scale_sqrt D b2 hD h2.2 (Or.inr (Or.inl h1)))
    · dsimp [zsqrtMul, zsqrtNonneg]
      right; left
      have hb12 : 0 < b1 * b2 := Int.mul_pos_of_neg_of_neg h1.2.1 h2.2.1
      have ha1_pos : 0 < a1 := by
        have hb1s : 0 < D * (b1 * b1) := Int.mul_pos hD (Int.mul_pos_of_neg_of_neg h1.2.1 h1.2.1)
        by_cases hz : a1 = 0
        · subst hz; omega
        · omega
      have ha2_pos : 0 < a2 := by
        have hb2s : 0 < D * (b2 * b2) := Int.mul_pos hD (Int.mul_pos_of_neg_of_neg h2.2.1 h2.2.1)
        by_cases hz : a2 = 0
        · subst hz; omega
        · omega
      have hbr := brahmagupta D a1 b1 a2 b2
      have hprod : 0 ≤ (a1 * a1 - D * (b1 * b1)) * (a2 * a2 - D * (b2 * b2)) :=
        Int.mul_nonneg (by omega) (by omega)
      refine ⟨by have := Int.mul_pos ha1_pos ha2_pos; have := Int.mul_pos hD hb12; omega,
              by have := Int.mul_neg_of_pos_of_neg ha1_pos h2.2.1; have := Int.mul_neg_of_neg_of_pos h1.2.1 ha2_pos; omega,
              by omega⟩
    · dsimp [zsqrtMul, zsqrtNonneg]
      right; right
      have ha1_pos : 0 < a1 := by
        have hb1s : 0 < D * (b1 * b1) := Int.mul_pos hD (Int.mul_pos_of_neg_of_neg h1.2.1 h1.2.1)
        by_cases hz : a1 = 0
        · subst hz; omega
        · omega
      have hbr := brahmagupta D a1 b1 a2 b2
      have hprod : (a1 * a1 - D * (b1 * b1)) * (a2 * a2 - D * (b2 * b2)) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      refine ⟨by have := Int.mul_neg_of_pos_of_neg ha1_pos h2.1; have := Int.mul_neg_of_pos_of_neg hD (Int.mul_neg_of_neg_of_pos h1.2.1 h2.2.1); omega,
              by have := Int.mul_pos ha1_pos h2.2.1; have := Int.mul_pos_of_neg_of_neg h1.2.1 h2.1; omega,
              by omega⟩
  · rcases hy with h2 | h2 | h2
    · rw [zsqrtMul_comm]
      have hdecomp : (a2, b2) = zsqrtAdd (a2, 0) (0, b2) := by dsimp [zsqrtAdd]; congr 1 <;> omega
      rw [hdecomp, zsqrtAdd_mul]
      exact zsqrtNonneg_add D hD
        (zsqrtNonneg_scale_int D a2 h2.1 (Or.inr (Or.inr h1)))
        (zsqrtNonneg_scale_sqrt D b2 hD h2.2 (Or.inr (Or.inr h1)))
    · rw [zsqrtMul_comm]
      dsimp [zsqrtMul, zsqrtNonneg]
      right; right
      have ha2_pos : 0 < a2 := by
        have hb2s : 0 < D * (b2 * b2) := Int.mul_pos hD (Int.mul_pos_of_neg_of_neg h2.2.1 h2.2.1)
        by_cases hz : a2 = 0
        · subst hz; omega
        · omega
      have hbr := brahmagupta D a2 b2 a1 b1
      have hprod : (a2 * a2 - D * (b2 * b2)) * (a1 * a1 - D * (b1 * b1)) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      refine ⟨by have := Int.mul_neg_of_pos_of_neg ha2_pos h1.1; have := Int.mul_neg_of_pos_of_neg hD (Int.mul_neg_of_neg_of_pos h2.2.1 h1.2.1); omega,
              by have := Int.mul_pos ha2_pos h1.2.1; have := Int.mul_pos_of_neg_of_neg h2.2.1 h1.1; omega,
              by omega⟩
    · dsimp [zsqrtMul, zsqrtNonneg]
      right; left
      have ha12 : 0 < a1 * a2 := Int.mul_pos_of_neg_of_neg h1.1 h2.1
      have hb12 : 0 < D * (b1 * b2) := Int.mul_pos hD (Int.mul_pos h1.2.1 h2.2.1)
      have hbr := brahmagupta D a1 b1 a2 b2
      have hprod : 0 ≤ (a1 * a1 - D * (b1 * b1)) * (a2 * a2 - D * (b2 * b2)) :=
        Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      refine ⟨by omega,
              by have := Int.mul_neg_of_neg_of_pos h1.1 h2.2.1; have := Int.mul_neg_of_pos_of_neg h1.2.1 h2.1; omega,
              by omega⟩

private theorem zsqrtNonneg_antisymm (D : Int) (hD : 0 < D)
    (hnonsq : ∀ u v : Int, u * u = D * (v * v) → u = 0 ∧ v = 0)
    {x : Int × Int} (h1 : zsqrtNonneg D x) (h2 : zsqrtNonneg D (zsqrtNeg x)) : x = (0, 0) := by
  rcases x with ⟨a, b⟩
  dsimp [zsqrtNeg, zsqrtNonneg] at h1 h2
  rw [Int.neg_mul_neg a a, Int.neg_mul_neg b b] at h2
  rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1, hc1⟩ | ⟨ha1, hb1, hc1⟩ <;>
  rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2, hc2⟩ | ⟨ha2, hb2, hc2⟩
  · exact Prod.ext (by omega) (by omega)
  · have ha0 : a = 0 := by omega
    subst ha0
    have : 0 < D * (b * b) := Int.mul_pos hD (Int.mul_pos (by omega) (by omega))
    omega
  · omega
  · have ha0 : a = 0 := by omega
    subst ha0
    have : 0 < D * (b * b) := Int.mul_pos hD (Int.mul_pos_of_neg_of_neg hb1 hb1)
    omega
  · omega
  · rcases hnonsq a b (by omega) with ⟨rfl, rfl⟩; rfl
  · omega
  · rcases hnonsq a b (by omega) with ⟨rfl, rfl⟩; rfl
  · omega

private theorem zsqrtNonneg_total (D : Int) (x : Int × Int) :
    zsqrtNonneg D x ∨ zsqrtNonneg D (zsqrtNeg x) := by
  rcases x with ⟨a, b⟩
  dsimp [zsqrtNeg, zsqrtNonneg]
  rw [Int.neg_mul_neg a a, Int.neg_mul_neg b b]
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · by_cases hc : D * (b * b) ≤ a * a
      · exact Or.inl (Or.inr (Or.inl ⟨ha, by omega, hc⟩))
      · by_cases ha0 : a = 0
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
  · by_cases hb : 0 < b
    · by_cases hc : a * a ≤ D * (b * b)
      · exact Or.inl (Or.inr (Or.inr ⟨by omega, hb, hc⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

private theorem zsqrtMul_eq_zero (D : Int)
    (hnonsq : ∀ u v : Int, u * u = D * (v * v) → u = 0 ∧ v = 0)
    {x y : Int × Int} (h : zsqrtMul D x y = (0, 0)) : x = (0, 0) ∨ y = (0, 0) := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  have h1 : a1 * a2 + D * (b1 * b2) = 0 := congrArg Prod.fst h
  have h2 : a1 * b2 + b1 * a2 = 0 := congrArg Prod.snd h
  have hbr := brahmagupta D a1 b1 a2 b2
  rw [h1, h2] at hbr
  have h0 : (a1 * a1 - D * (b1 * b1)) * (a2 * a2 - D * (b2 * b2)) = 0 := by omega
  rcases Int.mul_eq_zero.mp h0 with hx0 | hy0
  · rcases hnonsq a1 b1 (by omega) with ⟨rfl, rfl⟩; exact Or.inl rfl
  · rcases hnonsq a2 b2 (by omega) with ⟨rfl, rfl⟩; exact Or.inr rfl

theorem nonsquare_of_mod3_eq_2 (D : Int) (hmod : D % 3 = 2) :
    ∀ u v : Int, u * u = D * (v * v) → u = 0 ∧ v = 0 := by
  suffices h : ∀ (n : Nat) (u v : Int), u.natAbs + v.natAbs ≤ n → u * u = D * (v * v) → u = 0 ∧ v = 0 from
    fun u v huv => h (u.natAbs + v.natAbs) u v (Nat.le_refl _) huv
  intro n
  induction n with
  | zero =>
    intro u v hle _
    exact ⟨by omega, by omega⟩
  | succ k ih =>
    intro u v hle huv
    by_cases h0 : u = 0 ∧ v = 0
    · exact h0
    · have hmod_eq : (u * u) % 3 = (D * (v * v)) % 3 := congrArg (· % 3) huv
      rw [Int.mul_emod u u 3, Int.mul_emod D (v * v) 3, hmod, Int.mul_emod v v 3] at hmod_eq
      have hu3 : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
      have hv3 : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
      have hdiv3 : u % 3 = 0 ∧ v % 3 = 0 := by
        rcases hu3 with hu | hu | hu <;> rcases hv3 with hv | hv | hv <;> rw [hu, hv] at hmod_eq <;> omega
      let u' := u / 3
      let v' := v / 3
      have hu_eq : u = 3 * u' := by have := Int.mul_ediv_add_emod u 3; omega
      have hv_eq : v = 3 * v' := by have := Int.mul_ediv_add_emod v 3; omega
      have huv' : 9 * (u' * u') = 9 * (D * (v' * v')) := by
        have hL : u * u = 9 * (u' * u') := by
          rw [hu_eq, Int.mul_assoc, ← Int.mul_assoc u' 3 u', Int.mul_comm u' 3, Int.mul_assoc 3 u' u', ← Int.mul_assoc]
          rfl
        have hR : D * (v * v) = 9 * (D * (v' * v')) := by
          have hv2 : v * v = 9 * (v' * v') := by
            rw [hv_eq, Int.mul_assoc, ← Int.mul_assoc v' 3 v', Int.mul_comm v' 3, Int.mul_assoc 3 v' v', ← Int.mul_assoc]
            rfl
          rw [hv2, ← Int.mul_assoc D 9, Int.mul_comm D 9, Int.mul_assoc 9 D]
        omega
      have hcanc : u' * u' = D * (v' * v') := by omega
      have hlt : u'.natAbs + v'.natAbs ≤ k := by omega
      rcases ih u' v' hlt hcanc with ⟨hu'0, hv'0⟩
      exact ⟨by omega, by omega⟩

theorem nonsquare_of_mod5_eq_2 (D : Int) (hmod : D % 5 = 2) :
    ∀ u v : Int, u * u = D * (v * v) → u = 0 ∧ v = 0 := by
  suffices h : ∀ (n : Nat) (u v : Int), u.natAbs + v.natAbs ≤ n → u * u = D * (v * v) → u = 0 ∧ v = 0 from
    fun u v huv => h (u.natAbs + v.natAbs) u v (Nat.le_refl _) huv
  intro n
  induction n with
  | zero =>
    intro u v hle _
    exact ⟨by omega, by omega⟩
  | succ k ih =>
    intro u v hle huv
    by_cases h0 : u = 0 ∧ v = 0
    · exact h0
    · have hmod_eq : (u * u) % 5 = (D * (v * v)) % 5 := congrArg (· % 5) huv
      rw [Int.mul_emod u u 5, Int.mul_emod D (v * v) 5, hmod, Int.mul_emod v v 5] at hmod_eq
      have hu5 : u % 5 = 0 ∨ u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
      have hv5 : v % 5 = 0 ∨ v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4 := by omega
      have hdiv5 : u % 5 = 0 ∧ v % 5 = 0 := by
        rcases hu5 with hu | hu | hu | hu | hu <;>
        rcases hv5 with hv | hv | hv | hv | hv <;>
        rw [hu, hv] at hmod_eq <;> omega
      let u' := u / 5
      let v' := v / 5
      have hu_eq : u = 5 * u' := by have := Int.mul_ediv_add_emod u 5; omega
      have hv_eq : v = 5 * v' := by have := Int.mul_ediv_add_emod v 5; omega
      have huv' : 25 * (u' * u') = 25 * (D * (v' * v')) := by
        have hL : u * u = 25 * (u' * u') := by
          rw [hu_eq, Int.mul_assoc, ← Int.mul_assoc u' 5 u', Int.mul_comm u' 5, Int.mul_assoc 5 u' u', ← Int.mul_assoc]
          rfl
        have hR : D * (v * v) = 25 * (D * (v' * v')) := by
          have hv2 : v * v = 25 * (v' * v') := by
            rw [hv_eq, Int.mul_assoc, ← Int.mul_assoc v' 5 v', Int.mul_comm v' 5, Int.mul_assoc 5 v' v', ← Int.mul_assoc]
            rfl
          rw [hv2, ← Int.mul_assoc D 25, Int.mul_comm D 25, Int.mul_assoc 25 D]
        omega
      have hcanc : u' * u' = D * (v' * v') := by omega
      have hlt : u'.natAbs + v'.natAbs ≤ k := by omega
      rcases ih u' v' hlt hcanc with ⟨hu'0, hv'0⟩
      exact ⟨by omega, by omega⟩

def mkZSqrtOrderedDomain (D : Int) (hD : 0 < D)
    (hnonsq : ∀ u v : Int, u * u = D * (v * v) → u = 0 ∧ v = 0) :
    QSqrt.OrderedSqrtDomain D where
  Carrier := Int × Int
  zero := (0, 0)
  add := zsqrtAdd
  neg := zsqrtNeg
  mul := zsqrtMul D
  le := zsqrtLe D
  ofInt n := (n, 0)
  sqrtD := (0, 1)
  ofInt_zero := rfl
  ofInt_add _ _ := by simp [zsqrtAdd]
  ofInt_mul _ _ := by simp [zsqrtMul]
  ofInt_neg _ := by simp [zsqrtNeg]
  ofInt_le x y hxy := Or.inl ⟨by dsimp [zsqrtAdd, zsqrtNeg]; omega, by dsimp [zsqrtAdd, zsqrtNeg]; omega⟩
  sqrtD_nonneg := Or.inl ⟨by dsimp [zsqrtAdd, zsqrtNeg]; omega, by dsimp [zsqrtAdd, zsqrtNeg]; omega⟩
  sqrtD_sq := by simp [zsqrtMul]
  add_comm x y := by rcases x; rcases y; dsimp [zsqrtAdd]; congr 1 <;> omega
  add_assoc x y z := by rcases x; rcases y; rcases z; dsimp [zsqrtAdd]; congr 1 <;> omega
  add_zero x := by rcases x; dsimp [zsqrtAdd]; congr 1 <;> omega
  add_left_neg x := by rcases x; dsimp [zsqrtAdd, zsqrtNeg]; congr 1 <;> omega
  mul_comm := zsqrtMul_comm D
  mul_assoc := zsqrtMul_assoc D
  add_mul := zsqrtAdd_mul D
  le_refl x := Or.inl ⟨by rcases x; dsimp [zsqrtAdd, zsqrtNeg]; omega, by rcases x; dsimp [zsqrtAdd, zsqrtNeg]; omega⟩
  add_nonneg hx hy := by
    rw [zsqrtLe_zero_iff] at hx hy ⊢
    exact zsqrtNonneg_add D hD hx hy
  mul_nonneg hx hy := by
    rw [zsqrtLe_zero_iff] at hx hy ⊢
    exact zsqrtNonneg_mul D hD hx hy
  mul_pos_cancel_right {x y} hxy hy hy0 := by
    rw [zsqrtLe_zero_iff] at hxy hy ⊢
    rcases zsqrtNonneg_total D x with hx | hnx
    · exact hx
    · have hprod_neg : zsqrtNonneg D (zsqrtNeg (zsqrtMul D x y)) := by
        have heq : zsqrtNeg (zsqrtMul D x y) = zsqrtMul D (zsqrtNeg x) y := by
          rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
          dsimp [zsqrtMul, zsqrtNeg]
          congr 1
          · rw [Int.neg_mul, Int.neg_mul, Int.mul_neg D]; omega
          · rw [Int.neg_mul, Int.neg_mul]; omega
        rw [heq]
        exact zsqrtNonneg_mul D hD hnx hy
      have hzero := zsqrtNonneg_antisymm D hD hnonsq hxy hprod_neg
      rcases zsqrtMul_eq_zero D hnonsq hzero with rfl | rfl
      · exact Or.inl ⟨Int.le_refl 0, Int.le_refl 0⟩
      · exact absurd rfl hy0
  add_nonneg_eq_zero {x y} hx hy hsum := by
    rw [zsqrtLe_zero_iff] at hx hy
    have hy_neg : y = zsqrtNeg x := by
      rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
      have h1 : a1 + a2 = 0 := congrArg Prod.fst hsum
      have h2 : b1 + b2 = 0 := congrArg Prod.snd hsum
      dsimp [zsqrtNeg]; congr 1 <;> omega
    subst hy_neg
    have hx0 := zsqrtNonneg_antisymm D hD hnonsq hx hy
    subst hx0
    exact ⟨rfl, rfl⟩

def orderedSqrtDomain_1 : QSqrt.OrderedSqrtDomain 1 := intOrderedSqrtDomain_one
def orderedSqrtDomain_5 : QSqrt.OrderedSqrtDomain 5 :=
  mkZSqrtOrderedDomain 5 (by decide) (nonsquare_of_mod3_eq_2 5 rfl)
def orderedSqrtDomain_17 : QSqrt.OrderedSqrtDomain 17 :=
  mkZSqrtOrderedDomain 17 (by decide) (nonsquare_of_mod3_eq_2 17 rfl)
def orderedSqrtDomain_577 : QSqrt.OrderedSqrtDomain 577 :=
  mkZSqrtOrderedDomain 577 (by decide) (nonsquare_of_mod5_eq_2 577 rfl)

/-! ## 2. Unconditional Hypothesis-Free JSR Certifications Across `D ∈ {1, 5, 17, 577}` -/

private theorem unconditional_polytope_jsr_in_domain {D : Int} (R : QSqrt.OrderedSqrtDomain D)
    (dDom : Nat) (cert : PolytopeJSRData D) (hfull : checkFullPolytopeJSR dDom cert = true) :
    checkPolytopeSimilarity dDom cert = true ∧
    ∀ (w : List (Fin 2)), w.length = cert.L →
      ∃ wi < 2 ^ cert.L,
        listGetD cert.words wi [] = w ∧
        ∀ vi < cert.K,
          let v := listGetD cert.verts vi []
          let coeffs := listGetD (listGetD cert.witnesses wi []) vi []
          let Bw := wordProdQRatLeft cert.B0 cert.B1 w
          let scaledCombo := (combineVerts coeffs cert.verts dDom).map (fun x => QSqrt.mul cert.lam x)
          vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) = true ∧
          R.le R.zero (QSqrt.evalNum R (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs))) := by
  rcases polytope_jsr_cert_sound dDom cert hfull with ⟨hsim, hcov⟩
  refine ⟨hsim, fun w hw => ?_⟩
  rcases hcov w hw with ⟨wi, hwi, hweq, hverts⟩
  refine ⟨wi, hwi, hweq, fun vi hvi => ?_⟩
  rcases hverts vi hvi with ⟨hvec, hl1⟩
  exact ⟨hvec, qsqrtNonnegRaw_sound R _ hl1⟩

private theorem unconditional_multiBlock_jsr_in_domain {D : Int} (R : QSqrt.OrderedSqrtDomain D)
    (cert : MultiBlockJSRData D) (hfull : checkFullMultiBlockCert cert = true) :
    checkMultiSimilarity cert = true ∧
    ∀ b ∈ cert.blocks,
      checkBlockFullRank b = true ∧
      ∀ (w : List (Fin 2)), w.length = cert.L →
        ∃ wi < 2 ^ cert.L,
          listGetD cert.words wi [] = w ∧
          ∀ vi < b.K,
            let v := listGetD b.verts vi []
            let coeffs := listGetD (listGetD b.witnesses wi []) vi []
            let Bw := wordProdQRatLeft b.B0 b.B1 w
            let scaledCombo := (combineVerts coeffs b.verts b.dim).map (fun x => QSqrt.mul cert.lam x)
            vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) = true ∧
            R.le R.zero (QSqrt.evalNum R (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs))) := by
  rcases multiBlock_jsr_cert_sound cert hfull with ⟨hsim, hcov⟩
  refine ⟨hsim, fun b hb => ?_⟩
  rcases hcov b hb with ⟨hrank, hwords⟩
  refine ⟨hrank, fun w hw => ?_⟩
  rcases hwords w hw with ⟨wi, hwi, hweq, hverts⟩
  refine ⟨wi, hwi, hweq, fun vi hvi => ?_⟩
  rcases hverts vi hvi with ⟨hvec, hl1⟩
  exact ⟨hvec, qsqrtNonnegRaw_sound R _ hl1⟩

theorem b2_unconditional_jsr_domain :
    checkPolytopeSimilarity 4 b2Cert = true ∧
    ∀ (w : List (Fin 2)), w.length = b2Cert.L →
      ∃ wi < 2 ^ b2Cert.L,
        listGetD b2Cert.words wi [] = w ∧
        ∀ vi < b2Cert.K,
          let v := listGetD b2Cert.verts vi []
          let coeffs := listGetD (listGetD b2Cert.witnesses wi []) vi []
          let Bw := wordProdQRatLeft b2Cert.B0 b2Cert.B1 w
          let scaledCombo := (combineVerts coeffs b2Cert.verts 4).map (fun x => QSqrt.mul b2Cert.lam x)
          vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) = true ∧
          orderedSqrtDomain_17.le orderedSqrtDomain_17.zero
            (QSqrt.evalNum orderedSqrtDomain_17 (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs))) :=
  unconditional_polytope_jsr_in_domain orderedSqrtDomain_17 4 b2Cert b2_full_polytope_jsr_certified

theorem v1_unconditional_jsr_domain :
    checkPolytopeSimilarity 4 v1Cert = true ∧
    ∀ (w : List (Fin 2)), w.length = v1Cert.L →
      ∃ wi < 2 ^ v1Cert.L,
        listGetD v1Cert.words wi [] = w ∧
        ∀ vi < v1Cert.K,
          let v := listGetD v1Cert.verts vi []
          let coeffs := listGetD (listGetD v1Cert.witnesses wi []) vi []
          let Bw := wordProdQRatLeft v1Cert.B0 v1Cert.B1 w
          let scaledCombo := (combineVerts coeffs v1Cert.verts 4).map (fun x => QSqrt.mul v1Cert.lam x)
          vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) = true ∧
          orderedSqrtDomain_577.le orderedSqrtDomain_577.zero
            (QSqrt.evalNum orderedSqrtDomain_577 (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs))) :=
  unconditional_polytope_jsr_in_domain orderedSqrtDomain_577 4 v1Cert v1_full_polytope_jsr_certified

theorem suite3_a2Proto_unconditional_domain :
    checkMultiSimilarity a2ProtoFullCert = true ∧
    ∀ b ∈ a2ProtoFullCert.blocks,
      checkBlockFullRank b = true ∧
      ∀ (w : List (Fin 2)), w.length = a2ProtoFullCert.L →
        ∃ wi < 2 ^ a2ProtoFullCert.L,
          listGetD a2ProtoFullCert.words wi [] = w ∧
          ∀ vi < b.K,
            let v := listGetD b.verts vi []
            let coeffs := listGetD (listGetD b.witnesses wi []) vi []
            let Bw := wordProdQRatLeft b.B0 b.B1 w
            let scaledCombo := (combineVerts coeffs b.verts b.dim).map (fun x => QSqrt.mul a2ProtoFullCert.lam x)
            vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) = true ∧
            orderedSqrtDomain_1.le orderedSqrtDomain_1.zero
              (QSqrt.evalNum orderedSqrtDomain_1 (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs))) :=
  unconditional_multiBlock_jsr_in_domain orderedSqrtDomain_1 a2ProtoFullCert suite3_a2Proto_certified

theorem suite3_w03m2_unconditional_domain :
    checkMultiSimilarity w03m2FullCert = true ∧
    ∀ b ∈ w03m2FullCert.blocks,
      checkBlockFullRank b = true ∧
      ∀ (w : List (Fin 2)), w.length = w03m2FullCert.L →
        ∃ wi < 2 ^ w03m2FullCert.L,
          listGetD w03m2FullCert.words wi [] = w ∧
          ∀ vi < b.K,
            let v := listGetD b.verts vi []
            let coeffs := listGetD (listGetD b.witnesses wi []) vi []
            let Bw := wordProdQRatLeft b.B0 b.B1 w
            let scaledCombo := (combineVerts coeffs b.verts b.dim).map (fun x => QSqrt.mul w03m2FullCert.lam x)
            vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) = true ∧
            orderedSqrtDomain_1.le orderedSqrtDomain_1.zero
              (QSqrt.evalNum orderedSqrtDomain_1 (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs))) :=
  unconditional_multiBlock_jsr_in_domain orderedSqrtDomain_1 w03m2FullCert suite3_w03m2_certified

theorem suite3_b2_unconditional_domain :
    checkMultiSimilarity b2FullCert = true ∧
    ∀ b ∈ b2FullCert.blocks,
      checkBlockFullRank b = true ∧
      ∀ (w : List (Fin 2)), w.length = b2FullCert.L →
        ∃ wi < 2 ^ b2FullCert.L,
          listGetD b2FullCert.words wi [] = w ∧
          ∀ vi < b.K,
            let v := listGetD b.verts vi []
            let coeffs := listGetD (listGetD b.witnesses wi []) vi []
            let Bw := wordProdQRatLeft b.B0 b.B1 w
            let scaledCombo := (combineVerts coeffs b.verts b.dim).map (fun x => QSqrt.mul b2FullCert.lam x)
            vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) = true ∧
            orderedSqrtDomain_17.le orderedSqrtDomain_17.zero
              (QSqrt.evalNum orderedSqrtDomain_17 (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs))) :=
  unconditional_multiBlock_jsr_in_domain orderedSqrtDomain_17 b2FullCert suite3_b2_certified

theorem suite3_v1_unconditional_domain :
    checkMultiSimilarity v1FullCert = true ∧
    ∀ b ∈ v1FullCert.blocks,
      checkBlockFullRank b = true ∧
      ∀ (w : List (Fin 2)), w.length = v1FullCert.L →
        ∃ wi < 2 ^ v1FullCert.L,
          listGetD v1FullCert.words wi [] = w ∧
          ∀ vi < b.K,
            let v := listGetD b.verts vi []
            let coeffs := listGetD (listGetD b.witnesses wi []) vi []
            let Bw := wordProdQRatLeft b.B0 b.B1 w
            let scaledCombo := (combineVerts coeffs b.verts b.dim).map (fun x => QSqrt.mul v1FullCert.lam x)
            vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) = true ∧
            orderedSqrtDomain_577.le orderedSqrtDomain_577.zero
              (QSqrt.evalNum orderedSqrtDomain_577 (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs))) :=
  unconditional_multiBlock_jsr_in_domain orderedSqrtDomain_577 v1FullCert suite3_v1_certified

theorem suite3_b214_unconditional_domain :
    checkMultiSimilarity b214FullCert = true ∧
    ∀ b ∈ b214FullCert.blocks,
      checkBlockFullRank b = true ∧
      ∀ (w : List (Fin 2)), w.length = b214FullCert.L →
        ∃ wi < 2 ^ b214FullCert.L,
          listGetD b214FullCert.words wi [] = w ∧
          ∀ vi < b.K,
            let v := listGetD b.verts vi []
            let coeffs := listGetD (listGetD b.witnesses wi []) vi []
            let Bw := wordProdQRatLeft b.B0 b.B1 w
            let scaledCombo := (combineVerts coeffs b.verts b.dim).map (fun x => QSqrt.mul b214FullCert.lam x)
            vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) = true ∧
            orderedSqrtDomain_5.le orderedSqrtDomain_5.zero
              (QSqrt.evalNum orderedSqrtDomain_5 (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs))) :=
  unconditional_multiBlock_jsr_in_domain orderedSqrtDomain_5 b214FullCert suite3_b214_certified

theorem suite3_m2Mul3_unconditional_domain :
    checkMultiSimilarity m2Mul3FullCert = true ∧
    ∀ b ∈ m2Mul3FullCert.blocks,
      checkBlockFullRank b = true ∧
      ∀ (w : List (Fin 2)), w.length = m2Mul3FullCert.L →
        ∃ wi < 2 ^ m2Mul3FullCert.L,
          listGetD m2Mul3FullCert.words wi [] = w ∧
          ∀ vi < b.K,
            let v := listGetD b.verts vi []
            let coeffs := listGetD (listGetD b.witnesses wi []) vi []
            let Bw := wordProdQRatLeft b.B0 b.B1 w
            let scaledCombo := (combineVerts coeffs b.verts b.dim).map (fun x => QSqrt.mul m2Mul3FullCert.lam x)
            vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) = true ∧
            orderedSqrtDomain_1.le orderedSqrtDomain_1.zero
              (QSqrt.evalNum orderedSqrtDomain_1 (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs))) :=
  unconditional_multiBlock_jsr_in_domain orderedSqrtDomain_1 m2Mul3FullCert suite3_m2Mul3_certified

theorem suite3_m2AddC2_unconditional_domain :
    checkMultiSimilarity m2AddC2FullCert = true ∧
    ∀ b ∈ m2AddC2FullCert.blocks,
      checkBlockFullRank b = true ∧
      ∀ (w : List (Fin 2)), w.length = m2AddC2FullCert.L →
        ∃ wi < 2 ^ m2AddC2FullCert.L,
          listGetD m2AddC2FullCert.words wi [] = w ∧
          ∀ vi < b.K,
            let v := listGetD b.verts vi []
            let coeffs := listGetD (listGetD b.witnesses wi []) vi []
            let Bw := wordProdQRatLeft b.B0 b.B1 w
            let scaledCombo := (combineVerts coeffs b.verts b.dim).map (fun x => QSqrt.mul m2AddC2FullCert.lam x)
            vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) = true ∧
            orderedSqrtDomain_17.le orderedSqrtDomain_17.zero
              (QSqrt.evalNum orderedSqrtDomain_17 (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs))) :=
  unconditional_multiBlock_jsr_in_domain orderedSqrtDomain_17 m2AddC2FullCert suite3_m2AddC2_certified

theorem suite3_rhoAbA2_unconditional_domain :
    checkMultiSimilarity rhoAbA2FullCert = true ∧
    ∀ b ∈ rhoAbA2FullCert.blocks,
      checkBlockFullRank b = true ∧
      ∀ (w : List (Fin 2)), w.length = rhoAbA2FullCert.L →
        ∃ wi < 2 ^ rhoAbA2FullCert.L,
          listGetD rhoAbA2FullCert.words wi [] = w ∧
          ∀ vi < b.K,
            let v := listGetD b.verts vi []
            let coeffs := listGetD (listGetD b.witnesses wi []) vi []
            let Bw := wordProdQRatLeft b.B0 b.B1 w
            let scaledCombo := (combineVerts coeffs b.verts b.dim).map (fun x => QSqrt.mul rhoAbA2FullCert.lam x)
            vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) = true ∧
            orderedSqrtDomain_5.le orderedSqrtDomain_5.zero
              (QSqrt.evalNum orderedSqrtDomain_5 (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs))) :=
  unconditional_multiBlock_jsr_in_domain orderedSqrtDomain_5 rhoAbA2FullCert suite3_rhoAbA2_certified

/-! ## 3. Unconditional Lean 4 Aperiodicity of `ModStern3` for ALL `p ≥ 1` -/

def modStern3Seq (n : Nat) : Nat :=
  sternModInd 3 n % 3

theorem modStern3_pow2_eq_one : ∀ k : Nat, sternModInd 3 (2 ^ k) = 1 := by
  intro k
  induction k with
  | zero => decide
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [Nat.pow_succ, Nat.mul_comm, sternModInd_even 3 (2 ^ r) hpos, ih]

/-- Discharges the bounded `1 ≤ p ≤ 8` Walnut query on `ModStern3`:
    proves unconditionally in Lean 4 that `ModStern3` is NOT ultimately periodic
    for ANY period `p ≥ 1` and ANY threshold `N0`. -/
theorem modStern3_unconditionally_aperiodic :
    ¬ (∃ p N0 : Nat, 1 ≤ p ∧ ∀ m, N0 ≤ m → modStern3Seq (m + p) = modStern3Seq m) := by
  apply freezing_with_pow2_nonzero_aperiodic modStern3Seq 0
  · intro n hn hz
    have h0 : sternModInd 3 n % 3 = 0 := hz
    constructor
    · change sternModInd 3 (2 * n) % 3 = 0
      rw [sternModInd_even 3 n hn, h0]
    · change sternModInd 3 (2 * n + 1) % 3 = 0
      rw [sternModInd_odd 3 n hn, h0]
      simp only [↓reduceIte, Nat.add_zero]
      omega
  · exact ⟨5, by decide, by decide⟩
  · intro k
    dsimp [modStern3Seq]
    rw [modStern3_pow2_eq_one k]
    decide

end MetaSeqFormal.UnconditionalCerts

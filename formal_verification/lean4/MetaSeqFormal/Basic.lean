/-!
Core Exact Arithmetic, MSB-first DFAO / k-Regular Linear Representations,
Right-Krylov Annihilation Soundness, and Telescoping Lemmas for MetaSeqFormal.
Zero `sorry`, zero `native_decide`, zero external dependencies.
-/

namespace MetaSeqFormal

/-! ## 1. Normalized Exact Rationals `QRat` and Quadratic Field `QSqrt D` -/

structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den := by decide
  deriving DecidableEq, Repr

namespace QRat

def mkNorm (n d : Int) : QRat :=
  if d == 0 then
    ⟨0, 1, by decide⟩
  else
    let n1 := if d < 0 then -n else n
    let d1 := d.natAbs
    let g := Nat.gcd n1.natAbs d1
    let g1 := if g == 0 then 1 else g
    let d2 := d1 / g1
    if hd : 0 < d2 then
      ⟨n1 / Int.ofNat g1, d2, hd⟩
    else
      ⟨0, 1, by decide⟩

def zero : QRat := ⟨0, 1, by decide⟩
def one : QRat := ⟨1, 1, by decide⟩
def ofInt (n : Int) : QRat := ⟨n, 1, by decide⟩

def add (x y : QRat) : QRat :=
  mkNorm (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) (Int.ofNat (x.den * y.den))

def sub (x y : QRat) : QRat :=
  mkNorm (x.num * Int.ofNat y.den - y.num * Int.ofNat x.den) (Int.ofNat (x.den * y.den))

def neg (x : QRat) : QRat :=
  ⟨-x.num, x.den, x.den_pos⟩

def mul (x y : QRat) : QRat :=
  mkNorm (x.num * y.num) (Int.ofNat (x.den * y.den))

def div (x y : QRat) : QRat :=
  mkNorm (x.num * Int.ofNat y.den) (Int.ofNat x.den * y.num)

def abs (x : QRat) : QRat :=
  ⟨if x.num < 0 then -x.num else x.num, x.den, x.den_pos⟩

def eqRat (x y : QRat) : Bool :=
  x.num * Int.ofNat y.den == y.num * Int.ofNat x.den

def leRat (x y : QRat) : Bool :=
  x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den

instance : Add QRat := ⟨QRat.add⟩
instance : Sub QRat := ⟨QRat.sub⟩
instance : Neg QRat := ⟨QRat.neg⟩
instance : Mul QRat := ⟨QRat.mul⟩
instance : Div QRat := ⟨QRat.div⟩
instance : Zero QRat := ⟨QRat.zero⟩
instance : One QRat := ⟨QRat.one⟩

end QRat

structure QSqrt (D : Int) where
  re : QRat
  im : QRat
  deriving DecidableEq, Repr

namespace QSqrt

def zero {D : Int} : QSqrt D := ⟨QRat.zero, QRat.zero⟩
def one {D : Int} : QSqrt D := ⟨QRat.one, QRat.zero⟩
def ofQRat {D : Int} (q : QRat) : QSqrt D := ⟨q, QRat.zero⟩
def ofInt {D : Int} (n : Int) : QSqrt D := ⟨QRat.ofInt n, QRat.zero⟩

def add {D : Int} (x y : QSqrt D) : QSqrt D :=
  ⟨x.re + y.re, x.im + y.im⟩

def sub {D : Int} (x y : QSqrt D) : QSqrt D :=
  ⟨x.re - y.re, x.im - y.im⟩

def neg {D : Int} (x : QSqrt D) : QSqrt D :=
  ⟨-x.re, -x.im⟩

def mul {D : Int} (x y : QSqrt D) : QSqrt D :=
  ⟨x.re * y.re + QRat.ofInt D * (x.im * y.im), x.re * y.im + x.im * y.re⟩

def div {D : Int} (x y : QSqrt D) : QSqrt D :=
  let denom := y.re * y.re - QRat.ofInt D * (y.im * y.im)
  ⟨(x.re * y.re - QRat.ofInt D * (x.im * y.im)) / denom,
   (x.im * y.re - x.re * y.im) / denom⟩

def nonneg {D : Int} (x : QSqrt D) : Bool :=
  let a := x.re.num * Int.ofNat x.im.den
  let b := x.im.num * Int.ofNat x.re.den
  if (a ≥ 0) && (b ≥ 0) then true
  else if (a ≤ 0) && (b ≤ 0) then (a == 0) && (b == 0)
  else if (a ≥ 0) && (b < 0) then D * (b * b) ≤ a * a
  else a * a ≤ D * (b * b)

def eqQ {D : Int} (x y : QSqrt D) : Bool :=
  QRat.eqRat x.re y.re && QRat.eqRat x.im y.im

def leQ {D : Int} (x y : QSqrt D) : Bool :=
  nonneg (sub y x)

def abs {D : Int} (x : QSqrt D) : QSqrt D :=
  if nonneg x then x else neg x

theorem abs_nonneg {D : Int} (x : QSqrt D) : nonneg (abs x) = true := by
  unfold abs
  by_cases h : nonneg x = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    unfold nonneg at h ⊢
    let a := x.re.num * Int.ofNat x.im.den
    let b := x.im.num * Int.ofNat x.re.den
    have ha : (-x.re).num * Int.ofNat (-x.im).den = -a := Int.neg_mul ..
    have hb : (-x.im).num * Int.ofNat (-x.re).den = -b := Int.neg_mul ..
    change (if (decide ((-x.re).num * Int.ofNat (-x.im).den ≥ 0) && decide ((-x.im).num * Int.ofNat (-x.re).den ≥ 0)) = true then true
      else if (decide ((-x.re).num * Int.ofNat (-x.im).den ≤ 0) && decide ((-x.im).num * Int.ofNat (-x.re).den ≤ 0)) = true then
        (-x.re).num * Int.ofNat (-x.im).den == 0 && (-x.im).num * Int.ofNat (-x.re).den == 0
      else if (decide ((-x.re).num * Int.ofNat (-x.im).den ≥ 0) && decide ((-x.im).num * Int.ofNat (-x.re).den < 0)) = true then
        decide (D * (((-x.im).num * Int.ofNat (-x.re).den) * ((-x.im).num * Int.ofNat (-x.re).den)) ≤
          ((-x.re).num * Int.ofNat (-x.im).den) * ((-x.re).num * Int.ofNat (-x.im).den))
      else
        decide (((-x.re).num * Int.ofNat (-x.im).den) * ((-x.re).num * Int.ofNat (-x.im).den) ≤
          D * (((-x.im).num * Int.ofNat (-x.re).den) * ((-x.im).num * Int.ofNat (-x.re).den)))) = true
    rw [ha, hb]
    have ha2 : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    have hb2 : (-b) * (-b) = b * b := Int.neg_mul_neg b b
    change ¬ ((if (a ≥ 0) && (b ≥ 0) then true
      else if (a ≤ 0) && (b ≤ 0) then (a == 0) && (b == 0)
      else if (a ≥ 0) && (b < 0) then decide (D * (b * b) ≤ a * a)
      else decide (a * a ≤ D * (b * b))) = true) at h
    by_cases h1 : 0 ≤ a ∧ 0 ≤ b
    · have hcond : ((a ≥ 0) && (b ≥ 0)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h1
      simp [hcond] at h
    · have hc1 : ((a ≥ 0) && (b ≥ 0)) = false := by
        cases hc : (a ≥ 0) && (b ≥ 0) with
        | false => rfl
        | true =>
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
          exact absurd hc h1
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : a ≤ 0 ∧ b ≤ 0
      · have hc2 : ((a ≤ 0) && (b ≤ 0)) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h2
        simp only [hc2, ↓reduceIte] at h
        have hnz : ¬ (a = 0 ∧ b = 0) := by
          intro heq
          have htrue : ((a == 0) && (b == 0)) = true := by
            rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact heq
          exact h htrue
        have hneg1 : ((-a ≥ 0) && (-b ≥ 0)) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
        simp only [hneg1, ↓reduceIte]
      · have hc2 : ((a ≤ 0) && (b ≤ 0)) = false := by
          cases hc : (a ≤ 0) && (b ≤ 0) with
          | false => rfl
          | true =>
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
            exact absurd hc h2
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : 0 ≤ a ∧ b < 0
        · have hc3 : ((a ≥ 0) && (b < 0)) = true := by
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h3
          simp only [hc3, ↓reduceIte, decide_eq_true_eq] at h
          have hn1 : ((-a ≥ 0) && (-b ≥ 0)) = false := by
            cases hc : (-a ≥ 0) && (-b ≥ 0) with
            | false => rfl
            | true =>
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              omega
          have hn2 : ((-a ≤ 0) && (-b ≤ 0)) = false := by
            cases hc : (-a ≤ 0) && (-b ≤ 0) with
            | false => rfl
            | true =>
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              omega
          have hn3 : ((-a ≥ 0) && (-b < 0)) = false := by
            cases hc : (-a ≥ 0) && (-b < 0) with
            | false => rfl
            | true =>
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              omega
          simp only [hn1, Bool.false_eq_true, ↓reduceIte, hn2, hn3, decide_eq_true_eq, ha2, hb2]
          omega
        · have hc3 : ((a ≥ 0) && (b < 0)) = false := by
            cases hc : (a ≥ 0) && (b < 0) with
            | false => rfl
            | true =>
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              exact absurd hc h3
          simp only [hc3, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
          have h4 : a < 0 ∧ 0 < b := by omega
          have hn1 : ((-a ≥ 0) && (-b ≥ 0)) = false := by
            cases hc : (-a ≥ 0) && (-b ≥ 0) with
            | false => rfl
            | true =>
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              omega
          have hn2 : ((-a ≤ 0) && (-b ≤ 0)) = false := by
            cases hc : (-a ≤ 0) && (-b ≤ 0) with
            | false => rfl
            | true =>
              rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              omega
          have hn3 : ((-a ≥ 0) && (-b < 0)) = true := by
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
          simp only [hn1, Bool.false_eq_true, ↓reduceIte, hn2, hn3, decide_eq_true_eq, ha2, hb2]
          omega

instance {D : Int} : Add (QSqrt D) := ⟨QSqrt.add⟩
instance {D : Int} : Sub (QSqrt D) := ⟨QSqrt.sub⟩
instance {D : Int} : Neg (QSqrt D) := ⟨QSqrt.neg⟩
instance {D : Int} : Mul (QSqrt D) := ⟨QSqrt.mul⟩
instance {D : Int} : Div (QSqrt D) := ⟨QSqrt.div⟩

structure OrderedSqrtDomain (D : Int) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  le : Carrier → Carrier → Prop
  ofInt : Int → Carrier
  sqrtD : Carrier
  ofInt_zero : ofInt 0 = zero
  ofInt_add : ∀ x y : Int, ofInt (x + y) = add (ofInt x) (ofInt y)
  ofInt_mul : ∀ x y : Int, ofInt (x * y) = mul (ofInt x) (ofInt y)
  ofInt_neg : ∀ x : Int, ofInt (-x) = neg (ofInt x)
  ofInt_le : ∀ x y : Int, x ≤ y → le (ofInt x) (ofInt y)
  sqrtD_nonneg : le zero sqrtD
  sqrtD_sq : mul sqrtD sqrtD = ofInt D
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  le_refl : ∀ x, le x x
  add_nonneg : ∀ {x y}, le zero x → le zero y → le zero (add x y)
  mul_nonneg : ∀ {x y}, le zero x → le zero y → le zero (mul x y)
  mul_pos_cancel_right : ∀ {x y}, le zero (mul x y) → le zero y → y ≠ zero → le zero x
  add_nonneg_eq_zero : ∀ {x y}, le zero x → le zero y → add x y = zero → x = zero ∧ y = zero

private theorem domain_neg_zero {D : Int} (R : OrderedSqrtDomain D) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rwa [R.add_zero] at h

private theorem domain_zero_add {D : Int} (R : OrderedSqrtDomain D) (x : R.Carrier) :
    R.add R.zero x = x := by
  rw [R.add_comm, R.add_zero]

private theorem domain_add_right_cancel {D : Int} (R : OrderedSqrtDomain D) {x y z : R.Carrier}
    (h : R.add x z = R.add y z) : x = y := by
  have h1 := congrArg (fun t => R.add t (R.neg z)) h
  rw [R.add_assoc, R.add_assoc, R.add_comm z (R.neg z), R.add_left_neg, R.add_zero, R.add_zero] at h1
  exact h1

private theorem domain_zero_mul {D : Int} (R : OrderedSqrtDomain D) (x : R.Carrier) :
    R.mul R.zero x = R.zero := by
  have h : R.add (R.mul R.zero x) (R.mul R.zero x) = R.add R.zero (R.mul R.zero x) := by
    rw [← R.add_mul, R.add_zero, domain_zero_add]
  exact domain_add_right_cancel R h

private theorem domain_neg_mul {D : Int} (R : OrderedSqrtDomain D) (x y : R.Carrier) :
    R.mul (R.neg x) y = R.neg (R.mul x y) := by
  have h : R.add (R.mul (R.neg x) y) (R.mul x y) = R.add (R.neg (R.mul x y)) (R.mul x y) := by
    rw [← R.add_mul, R.add_left_neg, domain_zero_mul, R.add_left_neg]
  exact domain_add_right_cancel R h

private theorem domain_mul_add {D : Int} (R : OrderedSqrtDomain D) (x y z : R.Carrier) :
    R.mul x (R.add y z) = R.add (R.mul x y) (R.mul x z) := by
  rw [R.mul_comm, R.add_mul, R.mul_comm y x, R.mul_comm z x]

private theorem domain_neg_neg {D : Int} (R : OrderedSqrtDomain D) (x : R.Carrier) :
    R.neg (R.neg x) = x := by
  have h : R.add (R.neg (R.neg x)) (R.neg x) = R.add x (R.neg x) := by
    rw [R.add_left_neg, R.add_comm x (R.neg x), R.add_left_neg]
  exact domain_add_right_cancel R h

private theorem domain_diff_sq_surd {D : Int} (R : OrderedSqrtDomain D) (a b : Int) :
    R.mul (R.add (R.ofInt a) (R.mul (R.ofInt b) R.sqrtD))
          (R.add (R.ofInt a) (R.mul (R.ofInt (-b)) R.sqrtD)) =
    R.ofInt (a * a - D * (b * b)) := by
  let A := R.ofInt a
  let Bs := R.mul (R.ofInt b) R.sqrtD
  have hneg : R.mul (R.ofInt (-b)) R.sqrtD = R.neg Bs := by
    rw [R.ofInt_neg, domain_neg_mul]
  rw [hneg]
  change R.mul (R.add A Bs) (R.add A (R.neg Bs)) = R.ofInt (a * a - D * (b * b))
  rw [R.add_mul, domain_mul_add, domain_mul_add]
  have hcancel : R.add (R.mul A (R.neg Bs)) (R.mul Bs A) = R.zero := by
    rw [R.mul_comm A (R.neg Bs), domain_neg_mul, R.mul_comm Bs A, R.add_left_neg]
  have hrearr : R.add (R.add (R.mul A A) (R.mul A (R.neg Bs)))
      (R.add (R.mul Bs A) (R.mul Bs (R.neg Bs))) =
      R.add (R.mul A A) (R.mul Bs (R.neg Bs)) := by
    rw [R.add_assoc (R.mul A A), ← R.add_assoc (R.mul A (R.neg Bs)) (R.mul Bs A), hcancel,
      domain_zero_add]
  rw [hrearr]
  have hBnegB : R.mul Bs (R.neg Bs) = R.neg (R.mul (R.ofInt (b * b)) (R.ofInt D)) := by
    rw [R.mul_comm Bs (R.neg Bs), domain_neg_mul]
    congr 1
    dsimp [Bs]
    rw [R.mul_assoc, ← R.mul_assoc R.sqrtD (R.ofInt b) R.sqrtD, R.mul_comm R.sqrtD (R.ofInt b),
      R.mul_assoc (R.ofInt b) R.sqrtD R.sqrtD, R.sqrtD_sq, ← R.mul_assoc, R.ofInt_mul]
  rw [hBnegB, ← R.ofInt_mul, R.mul_comm (R.ofInt (b * b)) (R.ofInt D), ← R.ofInt_mul,
    ← R.ofInt_neg, ← R.ofInt_add]
  have heqint : a * a + -(D * (b * b)) = a * a - D * (b * b) := by omega
  rw [heqint]

/-- Universal ordered-domain soundness of the `Q(sqrt(D))` sign test (non-vacuous for all `D ≥ 0`):
    in any ordered integral domain `R` containing `sqrtD` with `0 ≤ sqrtD` and `sqrtD^2 = D`
    (such as `ℝ`), the three sign branches guarantee `0 ≤ a + b * sqrtD`. -/
theorem surd_nonneg_sound {D : Int} (R : OrderedSqrtDomain D) (a b : Int)
    (hcond :
      (0 ≤ a ∧ 0 ≤ b) ∨
      (0 ≤ a ∧ b < 0 ∧ D * (b * b) ≤ a * a) ∨
      (a < 0 ∧ 0 < b ∧ a * a ≤ D * (b * b))) :
    R.le R.zero (R.add (R.ofInt a) (R.mul (R.ofInt b) R.sqrtD)) := by
  rcases hcond with ⟨ha, hb⟩ | ⟨ha, hb, hcmp⟩ | ⟨ha, hb, hcmp⟩
  · have h1 : R.le R.zero (R.ofInt a) := R.ofInt_zero ▸ R.ofInt_le 0 a ha
    have h2 : R.le R.zero (R.mul (R.ofInt b) R.sqrtD) :=
      R.mul_nonneg (R.ofInt_zero ▸ R.ofInt_le 0 b hb) R.sqrtD_nonneg
    exact R.add_nonneg h1 h2
  · let X := R.add (R.ofInt a) (R.mul (R.ofInt b) R.sqrtD)
    let Y := R.add (R.ofInt a) (R.mul (R.ofInt (-b)) R.sqrtD)
    have hA : R.le R.zero (R.ofInt a) := R.ofInt_zero ▸ R.ofInt_le 0 a ha
    have hBs : R.le R.zero (R.mul (R.ofInt (-b)) R.sqrtD) :=
      R.mul_nonneg (R.ofInt_zero ▸ R.ofInt_le 0 (-b) (by omega)) R.sqrtD_nonneg
    have hY : R.le R.zero Y := R.add_nonneg hA hBs
    by_cases hY0 : Y = R.zero
    · rcases R.add_nonneg_eq_zero hA hBs hY0 with ⟨hA0, hBs0⟩
      have hB0 : R.mul (R.ofInt b) R.sqrtD = R.zero := by
        have heq : R.mul (R.ofInt b) R.sqrtD = R.neg (R.mul (R.ofInt (-b)) R.sqrtD) := by
          rw [R.ofInt_neg, domain_neg_mul, domain_neg_neg]
        rw [heq, hBs0, domain_neg_zero]
      have hX0 : X = R.zero := by dsimp [X]; rw [hA0, hB0, R.add_zero]
      exact hX0 ▸ R.le_refl R.zero
    · have hprod : R.le R.zero (R.mul X Y) := by
        rw [domain_diff_sq_surd R a b]
        exact R.ofInt_zero ▸ R.ofInt_le 0 (a * a - D * (b * b)) (by omega)
      exact R.mul_pos_cancel_right hprod hY hY0
  · let X := R.add (R.ofInt a) (R.mul (R.ofInt b) R.sqrtD)
    let Y := R.add (R.ofInt (-a)) (R.mul (R.ofInt b) R.sqrtD)
    have hA : R.le R.zero (R.ofInt (-a)) := R.ofInt_zero ▸ R.ofInt_le 0 (-a) (by omega)
    have hBs : R.le R.zero (R.mul (R.ofInt b) R.sqrtD) :=
      R.mul_nonneg (R.ofInt_zero ▸ R.ofInt_le 0 b (by omega)) R.sqrtD_nonneg
    have hY : R.le R.zero Y := R.add_nonneg hA hBs
    by_cases hY0 : Y = R.zero
    · rcases R.add_nonneg_eq_zero hA hBs hY0 with ⟨hA0, hBs0⟩
      have ha0 : R.ofInt a = R.zero := by
        have heq : R.ofInt a = R.neg (R.ofInt (-a)) := by rw [R.ofInt_neg, domain_neg_neg]
        rw [heq, hA0, domain_neg_zero]
      have hX0 : X = R.zero := by dsimp [X]; rw [ha0, hBs0, R.add_zero]
      exact hX0 ▸ R.le_refl R.zero
    · have hmulNeg : R.mul X Y = R.ofInt (D * (b * b) - a * a) := by
        have hdiff := domain_diff_sq_surd R (-a) (-b)
        have hbneg : (-(-b) : Int) = b := by omega
        have hXeq : X = R.neg (R.add (R.ofInt (-a)) (R.mul (R.ofInt (-b)) R.sqrtD)) := by
          dsimp [X]
          have haddZero :
              R.add (R.add (R.ofInt a) (R.mul (R.ofInt b) R.sqrtD))
                    (R.add (R.ofInt (-a)) (R.mul (R.ofInt (-b)) R.sqrtD)) = R.zero := by
            rw [R.add_assoc, R.add_comm (R.mul (R.ofInt b) R.sqrtD),
              R.add_assoc (R.ofInt (-a)), R.ofInt_neg, R.ofInt_neg,
              ← R.add_assoc (R.ofInt a), R.add_comm (R.ofInt a) (R.neg (R.ofInt a)),
              R.add_left_neg, domain_zero_add,
              domain_neg_mul, R.add_left_neg]
          have hc := congrArg (fun t => R.add t (R.neg (R.add (R.ofInt (-a)) (R.mul (R.ofInt (-b)) R.sqrtD)))) haddZero
          rw [R.add_assoc, R.add_comm (R.add (R.ofInt (-a)) (R.mul (R.ofInt (-b)) R.sqrtD)),
            R.add_left_neg, R.add_zero, domain_zero_add] at hc
          exact hc
        have hYeq : R.add (R.ofInt (-a)) (R.mul (R.ofInt (-(-b))) R.sqrtD) = Y := by
          rw [hbneg]
        rw [hYeq] at hdiff
        rw [hXeq, domain_neg_mul, hdiff, ← R.ofInt_neg]
        have ha2 : (-a) * (-a) = a * a := Int.neg_mul_neg a a
        have hb2 : (-b) * (-b) = b * b := Int.neg_mul_neg b b
        rw [ha2, hb2]
        congr 1
        omega
      have hprod : R.le R.zero (R.mul X Y) := by
        rw [hmulNeg]
        exact R.ofInt_zero ▸ R.ofInt_le 0 (D * (b * b) - a * a) (by omega)
      exact R.mul_pos_cancel_right hprod hY hY0

def evalNum {D : Int} (R : OrderedSqrtDomain D) (x : QSqrt D) : R.Carrier :=
  R.add (R.ofInt (x.re.num * Int.ofNat x.im.den))
        (R.mul (R.ofInt (x.im.num * Int.ofNat x.re.den)) R.sqrtD)

theorem nonneg_sound {D : Int} (R : OrderedSqrtDomain D) (x : QSqrt D) (hx : nonneg x = true) :
    R.le R.zero (evalNum R x) := by
  let a := x.re.num * Int.ofNat x.im.den
  let b := x.im.num * Int.ofNat x.re.den
  apply surd_nonneg_sound R a b
  unfold nonneg at hx
  dsimp only at hx
  split at hx
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact Or.inl h1
  · split at hx
    · rename_i h2
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      exact Or.inl ⟨by omega, by omega⟩
    · split at hx
      · rename_i h3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3 hx
        exact Or.inr (Or.inl ⟨h3.1, h3.2, hx⟩)
      · rename_i h1 h2 h3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3 hx
        exact Or.inr (Or.inr ⟨by omega, by omega, hx⟩)

theorem abs_nonneg_sound {D : Int} (R : OrderedSqrtDomain D) (x : QSqrt D) :
    R.le R.zero (evalNum R (abs x)) :=
  nonneg_sound R (abs x) (abs_nonneg x)

end QSqrt

/-! ## 2. List Matrix & Vector Utilities -/

def vecDotQRat : List QRat → List QRat → QRat
  | [], _ => QRat.zero
  | _, [] => QRat.zero
  | x :: xs, y :: ys => x * y + vecDotQRat xs ys

def matVecQRat (M : List (List QRat)) (v : List QRat) : List QRat :=
  M.map (fun row => vecDotQRat row v)

def transposeList {α : Type} : List (List α) → List (List α)
  | [] => []
  | r :: rs =>
    match rs with
    | [] => r.map (fun x => [x])
    | _ => List.zipWith (· :: ·) r (transposeList rs)

def matMulQRat (A B : List (List QRat)) : List (List QRat) :=
  let BT := transposeList B
  A.map (fun row => BT.map (fun col => vecDotQRat row col))

def idQRat (d : Nat) : List (List QRat) :=
  (List.range d).map fun i => (List.range d).map fun j => if i == j then QRat.one else QRat.zero

def matEqQRat : List (List QRat) → List (List QRat) → Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 =>
    r1.length == r2.length &&
    (List.zipWith QRat.eqRat r1 r2).all id &&
    matEqQRat rs1 rs2
  | _, _ => false

def vecEqQSqrt {D : Int} : List (QSqrt D) → List (QSqrt D) → Bool
  | [], [] => true
  | x :: xs, y :: ys => QSqrt.eqQ x y && vecEqQSqrt xs ys
  | _, _ => false

def matVecQRatQSqrt {D : Int} (M : List (List QRat)) (v : List (QSqrt D)) : List (QSqrt D) :=
  M.map fun row =>
    (List.zipWith (fun q x => QSqrt.ofQRat q * x) row v).foldl (· + ·) QSqrt.zero

def combineVerts {D : Int} (coeffs : List (QSqrt D)) (verts : List (List (QSqrt D))) (dim : Nat) : List (QSqrt D) :=
  (List.zip coeffs verts).foldl
    (fun acc (c, v) => List.zipWith (fun a b => a + c * b) acc v)
    (List.replicate dim QSqrt.zero)

def l1NormQSqrt {D : Int} (coeffs : List (QSqrt D)) : QSqrt D :=
  coeffs.foldl (fun acc c => acc + QSqrt.abs c) QSqrt.zero

def wordProdQRat (B0 B1 : List (List QRat)) : List (Fin 2) → List (List QRat)
  | [] => idQRat B0.length
  | d :: ds =>
    let M := if d.val == 0 then B0 else B1
    matMulQRat M (wordProdQRat B0 B1 ds)

def isRectMat {α : Type} (rows cols : Nat) (M : List (List α)) : Bool :=
  (M.length == rows) && M.all (fun r => r.length == cols)

def allBinWords : Nat → List (List (Fin 2))
  | 0 => [[]]
  | L + 1 =>
    (allBinWords L).map (⟨0, by decide⟩ :: ·) ++ (allBinWords L).map (⟨1, by decide⟩ :: ·)

theorem allBinWords_length (L : Nat) : (allBinWords L).length = 2 ^ L := by
  induction L with
  | zero => rfl
  | succ k ih =>
    simp only [allBinWords, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allBinWords_iff (L : Nat) (w : List (Fin 2)) :
    w ∈ allBinWords L ↔ w.length = L := by
  induction L generalizing w with
  | zero =>
    simp [allBinWords]
  | succ k ih =>
    simp only [allBinWords, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨xs, hmem, rfl⟩ | ⟨xs, hmem, rfl⟩)
      · simp [(ih xs).mp hmem]
      · simp [(ih xs).mp hmem]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons d ds =>
        have hds : ds.length = k := by simp only [List.length_cons] at hlen; omega
        have hd : d.val = 0 ∨ d.val = 1 := by have := d.isLt; omega
        rcases hd with hd0 | hd1
        · left
          exact ⟨ds, (ih ds).mpr hds, by congr 1; exact Fin.ext hd0.symm⟩
        · right
          exact ⟨ds, (ih ds).mpr hds, by congr 1; exact Fin.ext hd1.symm⟩

/-! ## 3. MSB-First Base-q Words & DFAOs -/

def wordVal (q : Nat) (w : List (Fin q)) : Nat :=
  w.foldl (fun acc d => q * acc + d.val) 0

theorem wordVal_nil (q : Nat) : wordVal q [] = 0 := rfl

private theorem foldl_wordVal_shift (q : Nat) (acc : Nat) (w : List (Fin q)) :
    w.foldl (fun a d => q * a + d.val) acc = acc * q ^ w.length + wordVal q w := by
  induction w generalizing acc with
  | nil => simp [wordVal]
  | cons d ds ih =>
    simp only [wordVal, List.foldl_cons, List.length_cons, Nat.pow_succ]
    rw [ih (q * acc + d.val), ih (q * 0 + d.val)]
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [Nat.add_mul, Nat.mul_comm q acc]
    have h1 : acc * q * q ^ ds.length = acc * (q ^ ds.length * q) := by
      rw [Nat.mul_assoc, Nat.mul_comm q (q ^ ds.length)]
    rw [h1, Nat.add_assoc]

theorem wordVal_zero_cons (q : Nat) (hq : 0 < q) (w : List (Fin q)) :
    wordVal q (⟨0, hq⟩ :: w) = wordVal q w := by
  simp [wordVal]

theorem wordVal_snoc (q : Nat) (w : List (Fin q)) (d : Fin q) :
    wordVal q (w ++ [d]) = q * wordVal q w + d.val := by
  simp [wordVal, List.foldl_append]

structure DFAO (q : Nat) (α σ : Type) where
  init : σ
  step : σ → Fin q → σ
  out : σ → α

def dfaoEval {q : Nat} {α σ : Type} (M : DFAO q α σ) (w : List (Fin q)) : α :=
  M.out (w.foldl M.step M.init)

theorem dfaoEval_zero_cons {q : Nat} {α σ : Type} (M : DFAO q α σ) (hq : 0 < q)
    (hloop : M.step M.init ⟨0, hq⟩ = M.init) (w : List (Fin q)) :
    dfaoEval M (⟨0, hq⟩ :: w) = dfaoEval M w := by
  simp [dfaoEval, List.foldl_cons, hloop]

/-! ## 4. Exact Integer Linear Representations & Right-Krylov Soundness -/

def listGetD {α : Type} (xs : List α) (i : Nat) (dflt : α) : α :=
  match xs, i with
  | [], _ => dflt
  | x :: _, 0 => x
  | _ :: xs', k + 1 => listGetD xs' k dflt

def intVecDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + intVecDot xs ys

def vecAdd : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecSmul (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: vecSmul c xs

theorem vecAdd_length (x y : List Int) : (vecAdd x y).length = min x.length y.length := by
  induction x generalizing y with
  | nil => cases y <;> simp [vecAdd]
  | cons a xs ih =>
    cases y with
    | nil => simp [vecAdd]
    | cons b ys =>
      simp only [vecAdd, List.length_cons, ih ys]
      omega

theorem vecSmul_length (c : Int) (x : List Int) : (vecSmul c x).length = x.length := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [vecSmul, ih]

theorem vecAdd_replicate_zero_left (x : List Int) :
    vecAdd (List.replicate x.length 0) x = x := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [List.replicate_succ, vecAdd, ih]

theorem vecAdd_replicate_zero_right (x : List Int) :
    vecAdd x (List.replicate x.length 0) = x := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [List.replicate_succ, vecAdd, ih]

theorem vecSmul_zero (x : List Int) : vecSmul 0 x = List.replicate x.length 0 := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [vecSmul, List.replicate_succ, ih]

theorem vecSmul_one (x : List Int) : vecSmul 1 x = x := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [vecSmul, ih]

theorem vecSmul_mul (a b : Int) (x : List Int) : vecSmul (a * b) x = vecSmul a (vecSmul b x) := by
  induction x with
  | nil => rfl
  | cons y ys ih => simp [vecSmul, Int.mul_assoc, ih]

theorem vecSmul_add (c : Int) (x y : List Int) :
    vecSmul c (vecAdd x y) = vecAdd (vecSmul c x) (vecSmul c y) := by
  induction x generalizing y with
  | nil => cases y <;> simp [vecAdd, vecSmul]
  | cons ax xs ih =>
    cases y with
    | nil => simp [vecAdd, vecSmul]
    | cons ay ys => simp [vecAdd, vecSmul, Int.mul_add, ih ys]

theorem vecAdd_assoc (x y z : List Int) : vecAdd (vecAdd x y) z = vecAdd x (vecAdd y z) := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp [vecAdd]
  | cons ax xs ih =>
    cases y with
    | nil => cases z <;> simp [vecAdd]
    | cons ay ys =>
      cases z with
      | nil => simp [vecAdd]
      | cons az zs => simp [vecAdd, Int.add_assoc, ih ys zs]

theorem vecAdd_comm (x y : List Int) : vecAdd x y = vecAdd y x := by
  induction x generalizing y with
  | nil => cases y <;> simp [vecAdd]
  | cons ax xs ih =>
    cases y with
    | nil => simp [vecAdd]
    | cons ay ys => simp [vecAdd, Int.add_comm ax ay, ih ys]

theorem vecAdd_smul_add (a b : Int) (x : List Int) :
    vecAdd (vecSmul a x) (vecSmul b x) = vecSmul (a + b) x := by
  induction x with
  | nil => rfl
  | cons y ys ih => simp [vecAdd, vecSmul, Int.add_mul, ih]

theorem intVecDot_add_right (v x y : List Int) (hxy : x.length = y.length) :
    intVecDot v (vecAdd x y) = intVecDot v x + intVecDot v y := by
  induction v generalizing x y with
  | nil => simp [intVecDot]
  | cons a as ih =>
    cases x with
    | nil => cases y <;> simp_all [intVecDot, vecAdd]
    | cons bx xs =>
      cases y with
      | nil => simp_all
      | cons by0 ys =>
        simp only [vecAdd, intVecDot]
        have hlen : xs.length = ys.length := by simp_all
        rw [ih xs ys hlen, Int.mul_add]
        omega

theorem intVecDot_smul_right (v : List Int) (c : Int) (x : List Int) :
    intVecDot v (vecSmul c x) = c * intVecDot v x := by
  induction v generalizing x with
  | nil => simp [intVecDot]
  | cons a as ih =>
    cases x with
    | nil => simp [vecSmul, intVecDot]
    | cons bx xs =>
      simp only [vecSmul, intVecDot, ih xs]
      have hmul : a * (c * bx) = c * (a * bx) := by
        rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
      rw [hmul, Int.mul_add]

theorem intVecDot_replicate_zero (v : List Int) (n : Nat) :
    intVecDot v (List.replicate n 0) = 0 := by
  induction v generalizing n with
  | nil => simp [intVecDot]
  | cons a as ih =>
    cases n with
    | zero => simp [intVecDot]
    | succ k => simp only [List.replicate_succ, intVecDot, ih k, Int.mul_zero, Int.add_zero]

theorem intVecDot_append (v1 v2 x1 x2 : List Int) (h1 : v1.length = x1.length) :
    intVecDot (v1 ++ v2) (x1 ++ x2) = intVecDot v1 x1 + intVecDot v2 x2 := by
  induction v1 generalizing x1 with
  | nil => cases x1 <;> simp_all [intVecDot]
  | cons a as ih =>
    cases x1 with
    | nil => simp_all
    | cons b bs =>
      simp only [List.cons_append, intVecDot]
      rw [ih bs (by simp_all), Int.add_assoc]

theorem intVecDot_neg_left (v x : List Int) :
    intVecDot (v.map (-·)) x = - intVecDot v x := by
  induction v generalizing x with
  | nil => simp [intVecDot]
  | cons a as ih =>
    cases x with
    | nil => simp [intVecDot]
    | cons b bs =>
      simp only [List.map_cons, intVecDot, ih bs, Int.neg_mul]
      omega

def linCombCols (D : Nat) : List Int → List (List Int) → List Int
  | [], _ => List.replicate D 0
  | _, [] => List.replicate D 0
  | c :: cs, col :: cols => vecAdd (vecSmul c col) (linCombCols D cs cols)

theorem linCombCols_length (D : Nat) (coeffs : List Int) (cols : List (List Int))
    (hcols : ∀ col ∈ cols, col.length = D) :
    (linCombCols D coeffs cols).length = D := by
  induction coeffs generalizing cols with
  | nil => simp [linCombCols]
  | cons c cs ih =>
    cases cols with
    | nil => simp [linCombCols]
    | cons col cs' =>
      simp only [linCombCols, vecAdd_length, vecSmul_length]
      rw [hcols col (List.mem_cons_self ..), ih cs' (fun z hz => hcols z (List.mem_cons_of_mem col hz))]
      exact Nat.min_self D

theorem intVecDot_linCombCols (D : Nat) (v : List Int) (coeffs : List Int) (cols : List (List Int))
    (hcols : ∀ col ∈ cols, col.length = D)
    (horth : ∀ col ∈ cols, intVecDot v col = 0) :
    intVecDot v (linCombCols D coeffs cols) = 0 := by
  induction coeffs generalizing cols with
  | nil => simp [linCombCols, intVecDot_replicate_zero]
  | cons c cs ih =>
    cases cols with
    | nil => simp [linCombCols, intVecDot_replicate_zero]
    | cons col cs' =>
      simp only [linCombCols]
      have hcolLen : col.length = D := hcols col (List.mem_cons_self ..)
      have hcsLen : (linCombCols D cs cs').length = D :=
        linCombCols_length D cs cs' (fun z hz => hcols z (List.mem_cons_of_mem col hz))
      rw [intVecDot_add_right v _ _ (by rw [vecSmul_length, hcolLen, hcsLen])]
      rw [intVecDot_smul_right, horth col (List.mem_cons_self ..)]
      rw [ih cs' (fun z hz => hcols z (List.mem_cons_of_mem col hz)) (fun z hz => horth z (List.mem_cons_of_mem col hz))]
      omega

theorem vecSmul_replicate_zero (s : Int) (D : Nat) :
    vecSmul s (List.replicate D 0) = List.replicate D 0 := by
  induction D with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, vecSmul, ih]

theorem linCombCols_add (D : Nat) (c1 c2 : List Int) (cols : List (List Int))
    (hc12 : c1.length = c2.length) (hcols : ∀ col ∈ cols, col.length = D) :
    vecAdd (linCombCols D c1 cols) (linCombCols D c2 cols) = linCombCols D (vecAdd c1 c2) cols := by
  have hzz : vecAdd (List.replicate D 0) (List.replicate D 0) = List.replicate D 0 := by
    have h := vecAdd_replicate_zero_left (List.replicate D 0)
    rwa [List.length_replicate] at h
  induction c1 generalizing c2 cols with
  | nil =>
    cases c2 with
    | nil => cases cols <;> simp [linCombCols, vecAdd, hzz]
    | cons _ _ => simp_all
  | cons x1 xs1 ih =>
    cases c2 with
    | nil => simp_all
    | cons x2 xs2 =>
      cases cols with
      | nil => simp [linCombCols, vecAdd, hzz]
      | cons col cs =>
        simp only [linCombCols, vecAdd]
        rw [← ih xs2 cs (by simp_all) (fun z hz => hcols z (List.mem_cons_of_mem col hz))]
        change vecAdd (vecAdd (vecSmul x1 col) (linCombCols D xs1 cs)) (vecAdd (vecSmul x2 col) (linCombCols D xs2 cs)) =
          vecAdd (vecSmul (x1 + x2) col) (vecAdd (linCombCols D xs1 cs) (linCombCols D xs2 cs))
        rw [← vecAdd_smul_add, vecAdd_assoc (vecSmul x1 col), vecAdd_assoc (vecSmul x1 col)]
        congr 1
        rw [← vecAdd_assoc (linCombCols D xs1 cs), vecAdd_comm (linCombCols D xs1 cs) (vecSmul x2 col), vecAdd_assoc]

theorem linCombCols_smul (D : Nat) (s : Int) (coeffs : List Int) (cols : List (List Int)) :
    vecSmul s (linCombCols D coeffs cols) = linCombCols D (vecSmul s coeffs) cols := by
  induction coeffs generalizing cols with
  | nil =>
    cases cols <;> simp [linCombCols, vecSmul, vecSmul_replicate_zero]
  | cons c cs ih =>
    cases cols with
    | nil => simp [linCombCols, vecSmul, vecSmul_replicate_zero]
    | cons col cs' =>
      simp only [linCombCols, vecSmul_add, ← vecSmul_mul, vecSmul]
      congr 1
      exact ih cs'

def rowDot (x : List Int) (row : List (Nat × Int)) : Int :=
  row.foldl (fun acc (j, val) => acc + val * listGetD x j 0) 0

def sparseMulList (spRows : List (List (Nat × Int))) (x : List Int) : List Int :=
  spRows.map (rowDot x)

theorem sparseMulList_length (spRows : List (List (Nat × Int))) (x : List Int) :
    (sparseMulList spRows x).length = spRows.length := by
  simp [sparseMulList]

private theorem listGetD_vecAdd (j : Nat) (x y : List Int) (hxy : x.length = y.length) :
    listGetD (vecAdd x y) j 0 = listGetD x j 0 + listGetD y j 0 := by
  induction j generalizing x y with
  | zero =>
    cases x with
    | nil => cases y <;> simp_all [vecAdd, listGetD]
    | cons ax xs =>
      cases y with
      | nil => simp_all
      | cons ay ys => rfl
  | succ k ihk =>
    cases x with
    | nil => cases y <;> simp_all [vecAdd, listGetD]
    | cons ax xs =>
      cases y with
      | nil => simp_all
      | cons ay ys => exact ihk xs ys (by simp_all)

private theorem listGetD_vecSmul (j : Nat) (c : Int) (x : List Int) :
    listGetD (vecSmul c x) j 0 = c * listGetD x j 0 := by
  induction j generalizing x with
  | zero => cases x <;> simp [vecSmul, listGetD]
  | succ k ihk =>
    cases x with
    | nil => simp [vecSmul, listGetD]
    | cons _ xs => exact ihk xs

private theorem rowDot_add (row : List (Nat × Int)) (x y : List Int) (hxy : x.length = y.length) :
    ∀ a1 a2 : Int,
      row.foldl (fun acc (j, val) => acc + val * listGetD (vecAdd x y) j 0) (a1 + a2) =
      row.foldl (fun acc (j, val) => acc + val * listGetD x j 0) a1 +
      row.foldl (fun acc (j, val) => acc + val * listGetD y j 0) a2 := by
  induction row with
  | nil => intro a1 a2; rfl
  | cons p ps ih =>
    intro a1 a2
    simp only [List.foldl_cons, listGetD_vecAdd p.1 x y hxy, Int.mul_add]
    have heq : (a1 + a2) + (p.2 * listGetD x p.1 0 + p.2 * listGetD y p.1 0) =
        (a1 + p.2 * listGetD x p.1 0) + (a2 + p.2 * listGetD y p.1 0) := by omega
    rw [heq]
    exact ih _ _

theorem sparseMulList_add (spRows : List (List (Nat × Int))) (x y : List Int) (hxy : x.length = y.length) :
    sparseMulList spRows (vecAdd x y) = vecAdd (sparseMulList spRows x) (sparseMulList spRows y) := by
  unfold sparseMulList
  induction spRows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, vecAdd]
    congr 1
    exact rowDot_add r x y hxy 0 0

private theorem rowDot_smul (row : List (Nat × Int)) (c : Int) (x : List Int) :
    ∀ a : Int,
      row.foldl (fun acc (j, val) => acc + val * listGetD (vecSmul c x) j 0) (c * a) =
      c * row.foldl (fun acc (j, val) => acc + val * listGetD x j 0) a := by
  induction row with
  | nil => intro a; rfl
  | cons p ps ih =>
    intro a
    simp only [List.foldl_cons, listGetD_vecSmul p.1 c x]
    have hmul : p.2 * (c * listGetD x p.1 0) = c * (p.2 * listGetD x p.1 0) := by
      rw [← Int.mul_assoc, Int.mul_comm p.2 c, Int.mul_assoc]
    rw [hmul, ← Int.mul_add]
    exact ih _

theorem sparseMulList_smul (spRows : List (List (Nat × Int))) (c : Int) (x : List Int) :
    sparseMulList spRows (vecSmul c x) = vecSmul c (sparseMulList spRows x) := by
  unfold sparseMulList
  induction spRows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, vecSmul]
    congr 1
    simpa [rowDot] using rowDot_smul r c x 0

private theorem listGetD_replicate_zero (n i : Nat) :
    listGetD (List.replicate n (0 : Int)) i (0 : Int) = 0 := by
  induction n generalizing i with
  | zero => simp [listGetD]
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem sparseMulList_replicate_zero (spRows : List (List (Nat × Int))) (D : Nat) (h : spRows.length = D) :
    sparseMulList spRows (List.replicate D 0) = List.replicate D 0 := by
  subst h
  unfold sparseMulList
  have hrow : ∀ r : List (Nat × Int), rowDot (List.replicate spRows.length 0) r = 0 := by
    intro r
    unfold rowDot
    suffices hs : ∀ a : Int, a = 0 →
        r.foldl (fun acc (j, val) => acc + val * listGetD (List.replicate spRows.length 0) j 0) a = 0 from hs 0 rfl
    induction r with
    | nil => intro a ha; exact ha
    | cons p ps ih =>
      intro a ha
      rw [List.foldl_cons]
      have hpz : (match p with | (j, val) => a + val * listGetD (List.replicate spRows.length (0 : Int)) j 0) = 0 := by
        rcases p with ⟨j, val⟩
        dsimp only
        have hg : listGetD (List.replicate spRows.length (0 : Int)) j 0 = 0 :=
          listGetD_replicate_zero spRows.length j
        rw [hg, Int.mul_zero, Int.add_zero]
        exact ha
      exact ih _ hpz
  suffices hm : ∀ l : List (List (Nat × Int)),
      l.map (rowDot (List.replicate spRows.length 0)) = List.replicate l.length 0 from hm spRows
  intro l
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp [List.map_cons, List.replicate_succ, hrow y, ih]

theorem sparseMulList_linCombCols (M : List (List (Nat × Int))) (D : Nat)
    (hM : M.length = D) (coeffs : List Int) (cols : List (List Int))
    (hcols : ∀ col ∈ cols, col.length = D) :
    sparseMulList M (linCombCols D coeffs cols) =
      linCombCols D coeffs (cols.map (sparseMulList M)) := by
  induction coeffs generalizing cols with
  | nil =>
    cases cols <;> simp [linCombCols, sparseMulList_replicate_zero M D hM]
  | cons c cs ih =>
    cases cols with
    | nil => simp [linCombCols, sparseMulList_replicate_zero M D hM]
    | cons col cs' =>
      simp only [linCombCols, List.map_cons]
      have hcolLen : col.length = D := hcols col (List.mem_cons_self ..)
      have hcsLen : (linCombCols D cs cs').length = D :=
        linCombCols_length D cs cs' (fun z hz => hcols z (List.mem_cons_of_mem col hz))
      rw [sparseMulList_add M _ _ (by rw [vecSmul_length, hcolLen, hcsLen])]
      rw [sparseMulList_smul M c col]
      rw [ih cs' (fun z hz => hcols z (List.mem_cons_of_mem col hz))]

def sparseLinRepEval {q : Nat} (v : List Int) (spMats : List (List (List (Nat × Int))))
    (u : List Int) (w : List (Fin q)) : Int :=
  let vec := w.foldr (fun d acc => sparseMulList (listGetD spMats d.val []) acc) u
  intVecDot v vec

def spMatMulBlock (dA : Nat) (rA rB : List (List (Nat × Int))) : List (List (Nat × Int)) :=
  rA ++ rB.map (fun row => row.map (fun (j, v) => (dA + j, v)))

private theorem rowDot_shift_append (dA : Nat) (row : List (Nat × Int)) (xA xB : List Int)
    (hxA : xA.length = dA) :
    ∀ a : Int,
      (row.map (fun (j, val) => (dA + j, val))).foldl (fun acc (j, val) => acc + val * listGetD (xA ++ xB) j 0) a =
      row.foldl (fun acc (j, val) => acc + val * listGetD xB j 0) a := by
  induction row with
  | nil => intro a; rfl
  | cons p ps ih =>
    intro a
    simp only [List.map_cons, List.foldl_cons]
    have hg : listGetD (xA ++ xB) (dA + p.1) 0 = listGetD xB p.1 0 := by
      clear ih
      induction dA generalizing xA with
      | zero =>
        cases xA with
        | nil => simp [Nat.zero_add]
        | cons _ _ => simp_all
      | succ k ihk =>
        cases xA with
        | nil => simp_all
        | cons ax xs =>
          have hk : Nat.succ k + p.1 = (k + p.1).succ := by omega
          rw [hk]
          simp only [List.cons_append, listGetD]
          exact ihk xs (by simp_all)
    rw [hg]
    exact ih _

private theorem listGetD_append_left (idx : Nat) (xA xB : List Int) (hlt : idx < xA.length) :
    listGetD (xA ++ xB) idx 0 = listGetD xA idx 0 := by
  induction idx generalizing xA with
  | zero =>
    cases xA with
    | nil => simp at hlt
    | cons _ _ => rfl
  | succ k ihk =>
    cases xA with
    | nil => simp at hlt
    | cons _ xs => exact ihk xs (by simp only [List.length_cons] at hlt; omega)

theorem sparseMulList_block_append (dA : Nat) (rA rB : List (List (Nat × Int)))
    (xA xB : List Int) (hxA : xA.length = dA)
    (hrA : ∀ row ∈ rA, ∀ p ∈ row, p.1 < dA) :
    sparseMulList (spMatMulBlock dA rA rB) (xA ++ xB) =
      sparseMulList rA xA ++ sparseMulList rB xB := by
  unfold spMatMulBlock sparseMulList
  rw [List.map_append]
  congr 1
  · have hm : ∀ (l : List (List (Nat × Int))), (∀ row ∈ l, ∀ p ∈ row, p.1 < dA) →
        l.map (rowDot (xA ++ xB)) = l.map (rowDot xA) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons row rs ih =>
        simp only [List.map_cons]
        congr 1
        · unfold rowDot
          have hrow : ∀ a : Int,
              row.foldl (fun acc (j, val) => acc + val * listGetD (xA ++ xB) j 0) a =
              row.foldl (fun acc (j, val) => acc + val * listGetD xA j 0) a := by
            have hbound := hl row (List.mem_cons_self ..)
            clear hl ih
            induction row with
            | nil => intro a; rfl
            | cons q qs ihq =>
              intro a
              simp only [List.foldl_cons]
              have hlt : q.1 < xA.length := by rw [hxA]; exact hbound q (List.mem_cons_self ..)
              rw [listGetD_append_left q.1 xA xB hlt]
              exact ihq (fun z hz => hbound z (List.mem_cons_of_mem q hz)) _
          exact hrow 0
        exact ih fun z hz => hl z (List.mem_cons_of_mem row hz)
    exact hm rA hrA
  · rw [List.map_map]
    induction rB with
    | nil => rfl
    | cons row rs ih =>
      simp only [List.map_cons]
      congr 1
      · exact rowDot_shift_append dA row xA xB hxA 0

def checkRightKrylov (q dA dB r : Nat) (vA uA vB uB : List Int) (dT : Int)
    (kCols : List (List Int)) (TCols : List (List (List Int)))
    (spMatsA spMatsB : List (List (List (Nat × Int)))) : Bool :=
  let D := dA + dB
  let vD := vA ++ vB.map (-·)
  let uD := uA ++ uB
  (dT != 0) &&
  (vA.length == dA) && (uA.length == dA) &&
  (vB.length == dB) && (uB.length == dB) &&
  (kCols.length == r) && (r > 0) &&
  (kCols.all fun col => col.length == D && intVecDot vD col == 0) &&
  (kCols.headD [] == uD) &&
  (spMatsA.length == q) && (spMatsB.length == q) && (TCols.length == q) &&
  (spMatsA.all fun M => M.length == dA && M.all fun row => row.all fun p => p.1 < dA) &&
  (spMatsB.all fun M => M.length == dB) &&
  ((List.range q).all fun dg =>
    let rA := listGetD spMatsA dg []
    let rB := listGetD spMatsB dg []
    let M := spMatMulBlock dA rA rB
    let tdCols := listGetD TCols dg []
    tdCols.length == r &&
    ((List.range r).all fun j =>
      let kj := listGetD kCols j []
      let lhs := vecSmul dT (sparseMulList M kj)
      let tCol := listGetD tdCols j []
      tCol.length == r &&
      lhs == linCombCols D tCol kCols))

private theorem list_all_idx (n : Nat) (P : Nat → Bool) :
    ((List.range n).all P = true) ↔ ∀ i, i < n → P i = true := by
  simp [List.all_eq_true, List.mem_range]

private theorem listGetD_mem {α : Type} (xs : List α) (dflt : α) (j : Nat) (hj : j < xs.length) :
    listGetD xs j dflt ∈ xs := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => exact List.mem_cons_self ..
    | succ k => exact List.mem_cons_of_mem x (ih k (Nat.lt_of_succ_lt_succ hj))

private theorem linCombCols_zeros (D : Nat) (zs : List Int) (cols : List (List Int))
    (hzs : ∀ z ∈ zs, z = 0) (hcols : ∀ col ∈ cols, col.length = D) :
    linCombCols D zs cols = List.replicate D 0 := by
  induction zs generalizing cols with
  | nil => cases cols <;> simp [linCombCols]
  | cons z zs' ih =>
    cases cols with
    | nil => simp [linCombCols]
    | cons k ks' =>
      simp only [linCombCols, hzs z (List.mem_cons_self ..), vecSmul_zero,
        hcols k (List.mem_cons_self ..)]
      rw [ih ks' (fun w hw => hzs w (List.mem_cons_of_mem z hw)) (fun w hw => hcols w (List.mem_cons_of_mem k hw))]
      have hzl := vecAdd_replicate_zero_left (List.replicate D 0)
      simpa using hzl

private theorem linCombCols_head_one (D : Nat) (k0 : List Int) (ks : List (List Int)) (zs : List Int)
    (hk0 : k0.length = D) (hks : ∀ k ∈ ks, k.length = D) (hzs : ∀ z ∈ zs, z = 0) :
    linCombCols D (1 :: zs) (k0 :: ks) = k0 := by
  simp only [linCombCols, vecSmul_one]
  rw [linCombCols_zeros D zs ks hzs hks, ← hk0, vecAdd_replicate_zero_right]

private theorem checkRightKrylov_unpack (q dA dB r : Nat) (vA uA vB uB : List Int) (dT : Int)
    (kCols : List (List Int)) (TCols : List (List (List Int)))
    (spMatsA spMatsB : List (List (List (Nat × Int))))
    (h : checkRightKrylov q dA dB r vA uA vB uB dT kCols TCols spMatsA spMatsB = true) :
    dT ≠ 0 ∧ vA.length = dA ∧ uA.length = dA ∧ vB.length = dB ∧ uB.length = dB ∧
    kCols.length = r ∧ r > 0 ∧
    (∀ col ∈ kCols, col.length = dA + dB ∧ intVecDot (vA ++ vB.map (-·)) col = 0) ∧
    kCols.headD [] = uA ++ uB ∧ spMatsA.length = q ∧ spMatsB.length = q ∧ TCols.length = q ∧
    (∀ M ∈ spMatsA, M.length = dA ∧ ∀ row ∈ M, ∀ p ∈ row, p.1 < dA) ∧
    (∀ M ∈ spMatsB, M.length = dB) ∧
    ∀ dg < q, (listGetD TCols dg []).length = r ∧
      ∀ j < r, (listGetD (listGetD TCols dg []) j []).length = r ∧
        vecSmul dT (sparseMulList (spMatMulBlock dA (listGetD spMatsA dg []) (listGetD spMatsB dg []))
          (listGetD kCols j [])) =
        linCombCols (dA + dB) (listGetD (listGetD TCols dg []) j []) kCols := by
  unfold checkRightKrylov at h
  repeat rw [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  refine ⟨bne_iff_ne.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4, beq_iff_eq.mp h5,
    beq_iff_eq.mp h6, decide_eq_true_eq.mp h7, ?_, beq_iff_eq.mp h9,
    beq_iff_eq.mp h10, beq_iff_eq.mp h11, beq_iff_eq.mp h12, ?_, ?_, ?_⟩
  · intro col hc
    have hp := (List.all_eq_true.mp h8) col hc
    rw [Bool.and_eq_true] at hp
    exact ⟨beq_iff_eq.mp hp.1, beq_iff_eq.mp hp.2⟩
  · intro M hm
    have hp := (List.all_eq_true.mp h13) M hm
    rw [Bool.and_eq_true] at hp
    exact ⟨beq_iff_eq.mp hp.1, fun row hr p hpr =>
      decide_eq_true_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hp.2) row hr)) p hpr)⟩
  · intro M hm
    exact beq_iff_eq.mp ((List.all_eq_true.mp h14) M hm)
  · intro dg hdg
    have hd := (list_all_idx q _).mp h15 dg hdg
    rw [Bool.and_eq_true] at hd
    refine ⟨beq_iff_eq.mp hd.1, fun j hj => ?_⟩
    have hj' := (list_all_idx r _).mp hd.2 j hj
    rw [Bool.and_eq_true] at hj'
    exact ⟨beq_iff_eq.mp hj'.1, beq_iff_eq.mp hj'.2⟩

theorem rightKrylov_eval_eq (q dA dB r : Nat) (vA uA vB uB : List Int) (dT : Int)
    (kCols : List (List Int)) (TCols : List (List (List Int)))
    (spMatsA spMatsB : List (List (List (Nat × Int))))
    (hchk : checkRightKrylov q dA dB r vA uA vB uB dT kCols TCols spMatsA spMatsB = true)
    (w : List (Fin q)) :
    sparseLinRepEval vA spMatsA uA w = sparseLinRepEval vB spMatsB uB w := by
  rcases checkRightKrylov_unpack q dA dB r vA uA vB uB dT kCols TCols spMatsA spMatsB hchk with
    ⟨hdT_ne, hvA, huA, hvB, huB, hkLen, hrPos, hkProps, hk0, hspALen, hspBLen, hTLen, hspAAll, hspBAll, hStepAll⟩
  let D := dA + dB
  let vD := vA ++ vB.map (-·)
  let uD := uA ++ uB
  have hcolLen : ∀ col ∈ kCols, col.length = D := fun col hc => (hkProps col hc).1
  have hcolOrth : ∀ col ∈ kCols, intVecDot vD col = 0 := fun col hc => (hkProps col hc).2
  have hspAProp : ∀ dg < q,
      (listGetD spMatsA dg []).length = dA ∧
      (∀ row ∈ listGetD spMatsA dg [], ∀ p ∈ row, p.1 < dA) :=
    fun dg hdg => hspAAll _ (listGetD_mem spMatsA [] dg (by omega))
  have hspBProp : ∀ dg < q, (listGetD spMatsB dg []).length = dB :=
    fun dg hdg => hspBAll _ (listGetD_mem spMatsB [] dg (by omega))
  have hfold : ∀ (w : List (Fin q)),
      (w.foldr (fun d acc => sparseMulList (listGetD spMatsA d.val []) acc) uA).length = dA ∧
      (w.foldr (fun d acc => sparseMulList (listGetD spMatsB d.val []) acc) uB).length = dB ∧
      ∃ (coeffs : List Int),
        coeffs.length = r ∧
        vecSmul (dT ^ w.length)
          (w.foldr (fun d acc => sparseMulList (listGetD spMatsA d.val []) acc) uA ++
           w.foldr (fun d acc => sparseMulList (listGetD spMatsB d.val []) acc) uB) =
        linCombCols D coeffs kCols := by
    intro w
    induction w with
    | nil =>
      refine ⟨huA, huB, 1 :: List.replicate (r - 1) 0, by simp [Nat.sub_add_cancel hrPos], ?_⟩
      cases kCols with
      | nil => simp at hkLen; omega
      | cons k0 ks =>
        have hk0eq : k0 = uD := by simpa [List.headD] using hk0
        have hk0len : k0.length = D := hcolLen k0 (List.mem_cons_self ..)
        simp only [List.foldr_nil, List.length_nil, Int.pow_zero, vecSmul_one]
        rw [linCombCols_head_one D k0 ks _ hk0len (fun c hc => hcolLen c (List.mem_cons_of_mem k0 hc))
          (fun z hz => List.eq_of_mem_replicate hz), hk0eq]
    | cons d ds ih =>
      rcases ih with ⟨hLenA, hLenB, coeffs, hcoeffsLen, hSpan⟩
      let vecA := ds.foldr (fun d acc => sparseMulList (listGetD spMatsA d.val []) acc) uA
      let vecB := ds.foldr (fun d acc => sparseMulList (listGetD spMatsB d.val []) acc) uB
      have hAL := hspAProp d.val d.isLt
      have hBL := hspBProp d.val d.isLt
      have hNewA : (sparseMulList (listGetD spMatsA d.val []) vecA).length = dA := by
        rw [sparseMulList_length, hAL.1]
      have hNewB : (sparseMulList (listGetD spMatsB d.val []) vecB).length = dB := by
        rw [sparseMulList_length, hBL]
      refine ⟨hNewA, hNewB, ?_⟩
      rcases hStepAll d.val d.isLt with ⟨htdLen, hStepJ⟩
      let M := spMatMulBlock dA (listGetD spMatsA d.val []) (listGetD spMatsB d.val [])
      have hMLen : M.length = D := by
        dsimp [M]
        unfold spMatMulBlock
        rw [List.length_append, hAL.1, List.length_map, hBL]
      have hMulVec : dT ^ (d :: ds).length = dT * dT ^ ds.length := by
        simp [Int.pow_succ, Int.mul_comm]
      have hFoldStep :
          ∀ (l_c : List Int) (l_k l_t : List (List Int)),
            l_c.length = l_k.length → l_k.length = l_t.length →
            (∀ col ∈ l_k, col.length = D) →
            (∀ p ∈ List.zip l_k l_t,
              vecSmul dT (sparseMulList M p.1) = linCombCols D p.2 kCols ∧ p.2.length = r) →
            ∃ outCoeffs : List Int, outCoeffs.length = r ∧
              linCombCols D l_c (l_k.map (fun col => vecSmul dT (sparseMulList M col))) =
              linCombCols D outCoeffs kCols := by
        intro lc
        induction lc with
        | nil =>
          intro lk lt h1 _ _ _
          cases lk with
          | nil =>
            refine ⟨List.replicate r 0, List.length_replicate, ?_⟩
            simp only [linCombCols]
            rw [linCombCols_zeros D (List.replicate r 0) kCols
              (fun z hz => List.eq_of_mem_replicate hz) hcolLen]
          | cons _ _ => simp at h1
        | cons c0 cs0 ihc =>
          intro lk lt hlk1 hlk2 hlkLen hpair
          cases lk with
          | nil => exfalso; simp only [List.length_nil, List.length_cons] at hlk1; omega
          | cons k_head ks_tail =>
            cases lt with
            | nil => exfalso; simp only [List.length_nil, List.length_cons] at hlk2; omega
            | cons t_head ts_tail =>
              simp only [List.map_cons, linCombCols]
              have hp0 := hpair (k_head, t_head) (List.mem_cons_self ..)
              have hrest := ihc ks_tail ts_tail (by simp_all) (by simp_all)
                (fun z hz => hlkLen z (List.mem_cons_of_mem k_head hz))
                (fun p hp => hpair p (List.mem_cons_of_mem (k_head, t_head) hp))
              rcases hrest with ⟨restC, hrestLen, hrestEq⟩
              refine ⟨vecAdd (vecSmul c0 t_head) restC, ?_, ?_⟩
              · rw [vecAdd_length, vecSmul_length, hp0.2, hrestLen, Nat.min_self]
              · rw [hrestEq, hp0.1, linCombCols_smul D c0 t_head kCols]
                exact linCombCols_add D (vecSmul c0 t_head) restC kCols
                  (by rw [vecSmul_length, hp0.2, hrestLen]) hcolLen
      let tdCols := listGetD TCols d.val []
      have hPairProp : ∀ p ∈ List.zip kCols tdCols,
          vecSmul dT (sparseMulList M p.1) = linCombCols D p.2 kCols ∧ p.2.length = r := by
        intro p hp
        have hidx : ∃ j < r, listGetD kCols j [] = p.1 ∧ listGetD tdCols j [] = p.2 := by
          clear hStepJ hStepAll hspAProp hspBProp hcolOrth hSpan
          revert p hp
          suffices hg : ∀ (r0 : Nat) (as bs : List (List Int)), as.length = r0 → bs.length = r0 →
              ∀ p ∈ List.zip as bs, ∃ j < r0, listGetD as j [] = p.1 ∧ listGetD bs j [] = p.2 by
            intro p hp; exact hg r kCols tdCols hkLen htdLen p hp
          intro r0
          induction r0 with
          | zero => intro as bs ha _ p hp; cases as <;> simp_all
          | succ k ihk =>
            intro as bs ha hb p hp
            cases as with
            | nil => simp_all
            | cons a as' =>
              cases bs with
              | nil => simp_all
              | cons b bs' =>
                simp only [List.zip_cons_cons, List.mem_cons] at hp
                rcases hp with rfl | hp'
                · exact ⟨0, Nat.zero_lt_succ k, rfl, rfl⟩
                · rcases ihk as' bs' (by simp_all) (by simp_all) p hp' with ⟨j, hj, h1, h2⟩
                  exact ⟨j + 1, Nat.succ_lt_succ hj, h1, h2⟩
        rcases hidx with ⟨j, hj, hp1, hp2⟩
        rw [← hp1, ← hp2]
        exact ⟨(hStepJ j hj).2, (hStepJ j hj).1⟩
      rcases hFoldStep coeffs kCols tdCols (hcoeffsLen.trans hkLen.symm) (hkLen.trans htdLen.symm) hcolLen hPairProp with
        ⟨outC, houtLen, houtEq⟩
      refine ⟨outC, houtLen, ?_⟩
      simp only [List.foldr_cons]
      rw [← sparseMulList_block_append dA (listGetD spMatsA d.val []) (listGetD spMatsB d.val [])
        vecA vecB hLenA hAL.2]
      change vecSmul (dT ^ (d :: ds).length) (sparseMulList M (vecA ++ vecB)) = linCombCols D outC kCols
      rw [hMulVec, vecSmul_mul, ← sparseMulList_smul M (dT ^ ds.length) (vecA ++ vecB)]
      rw [hSpan, sparseMulList_linCombCols M D hMLen coeffs kCols hcolLen, ← houtEq]
      clear houtEq hFoldStep
      suffices hmap : ∀ (cs : List Int) (lcols : List (List Int)),
          vecSmul dT (linCombCols D cs (lcols.map (sparseMulList M))) =
          linCombCols D cs (lcols.map (fun col => vecSmul dT (sparseMulList M col))) from
        hmap coeffs kCols
      intro cs
      induction cs with
      | nil =>
        intro lcols
        cases lcols <;> simp [linCombCols, vecSmul_replicate_zero]
      | cons c cs' ihc =>
        intro lcols
        cases lcols with
        | nil => simp [linCombCols, vecSmul_replicate_zero]
        | cons col cols' =>
          simp only [List.map_cons, linCombCols, vecSmul_add]
          rw [← vecSmul_mul, Int.mul_comm dT c, vecSmul_mul, ihc cols']
  rcases hfold w with ⟨hLenA, hLenB, coeffs, _, hSpan⟩
  let vecA := w.foldr (fun d acc => sparseMulList (listGetD spMatsA d.val []) acc) uA
  let vecB := w.foldr (fun d acc => sparseMulList (listGetD spMatsB d.val []) acc) uB
  have hDot0 : intVecDot vD (vecSmul (dT ^ w.length) (vecA ++ vecB)) = 0 := by
    rw [hSpan]
    exact intVecDot_linCombCols D vD coeffs kCols hcolLen hcolOrth
  rw [intVecDot_smul_right, intVecDot_append vA (vB.map (-·)) vecA vecB (hvA.trans hLenA.symm),
      intVecDot_neg_left] at hDot0
  have hpow : dT ^ w.length ≠ 0 := by
    have hpowGen : ∀ n : Nat, dT ^ n ≠ 0 := by
      intro n
      induction n with
      | zero => simp
      | succ k ihk =>
        rw [Int.pow_succ]
        exact Int.mul_ne_zero ihk hdT_ne
    exact hpowGen w.length
  have hsub : intVecDot vA vecA + -intVecDot vB vecB = 0 := by
    rcases Int.mul_eq_zero.mp hDot0 with h0 | h1
    · exact absurd h0 hpow
    · exact h1
  change intVecDot vA vecA = intVecDot vB vecB
  omega

/-! ## 5. Telescoping Finite Sums (For Cassaigne Integration & Ruler Words) -/

def sumRange (f : Nat → Int) (a : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => sumRange f a n + f (a + n)

theorem sumRange_telescope (f : Nat → Int) (a n : Nat) :
    sumRange (fun k => f (k + 1) - f k) a n = f (a + n) - f a := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have h : a + k + 1 = a + (k + 1) := by omega
    rw [h]
    omega

theorem sumRange_const (c : Int) (a n : Nat) :
    sumRange (fun _ => c) a n = Int.ofNat n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have h1 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [h1, Int.add_mul, Int.one_mul]

end MetaSeqFormal
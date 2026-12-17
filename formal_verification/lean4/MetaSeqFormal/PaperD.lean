import MetaSeqFormal.Basic
import MetaSeqFormal.PaperBStern
import MetaSeqFormal.PolytopeCertsCD

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

/-!
Formalization of Compiler Soundness & Exact Multi-Block JSR Certifications from Paper D (`MetaSeq`):
- Stage 1 (`metaseq.dsl`): Tight discrete window fixed-point soundness (`eq:tight_window`, all `q ≥ 2`, `t ≥ 0`)
- Stage 2 (`metaseq.dfao`): Algebraic soundness of `exact_lsb_kernel_size` via reachable state-map pullbacks
- Stage 3 (`metaseq.regular`): Algebraic soundness of LSB-transpose base-`k² → k` partial-register unfolding
- Stage 4 (`metaseq.jsr`): Pure Lean 4 kernel `decide` certification of ALL 8 Suite 3 benchmark instances
  in `Paper_D` Table 4 (`a2Proto`, `W03_m2`, `b_2`, `V1_TM_Stern`, `B2_14`, `M2_mul3_both`, `M2_add_c2_2`,
  and `rho_ab(a_2 mod 2)`), verifying every diagonal block, matrix similarity `P ∈ GL_d(Q)`,
  full `Q(√D)` vertex rank, and all `482` exact `Q(√D)` polytope inclusions (zero `sorry`, zero `native_decide`).
-/

namespace MetaSeqFormal.PaperD

open MetaSeqFormal
open MetaSeqFormal.PaperBStern
open MetaSeqFormal.PolytopeCertsCD

/-! ## 1. Stage 1 (`metaseq.dsl`): Tight Discrete Window Fixed-Point Soundness (`eq:tight_window`) -/

private theorem int_pow_pos (q : Nat) (hq : 2 ≤ q) : ∀ k : Nat, (1 : Int) ≤ (q : Int) ^ k
  | 0 => by simp
  | k + 1 => by
    have hk := int_pow_pos q hq k
    have hq1 : (1 : Int) ≤ (q : Int) := by omega
    rw [Int.pow_succ]
    have hm : 1 * 1 ≤ (q : Int) ^ k * (q : Int) := Int.mul_le_mul hk hq1 (by omega) (by omega)
    omega

private theorem int_pow_mono (q : Nat) (hq : 2 ≤ q) :
    ∀ l t : Nat, l ≤ t → (q : Int) ^ l ≤ (q : Int) ^ t := by
  intro l t hlt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt
  induction k with
  | zero => simp
  | succ r ih =>
    have h1 : (q : Int) ^ l ≤ (q : Int) ^ (l + r) := ih (by omega)
    have hpos := int_pow_pos q hq (l + r)
    have hq2 : (2 : Int) ≤ (q : Int) := by omega
    have hstep : (q : Int) ^ (l + r) ≤ (q : Int) ^ (l + r) * (q : Int) := by
      have hm : (q : Int) ^ (l + r) * 1 ≤ (q : Int) ^ (l + r) * (q : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      simpa using hm
    rw [← Nat.add_assoc, Int.pow_succ]
    omega

/-- Ceiling division inequality over Euclidean `Int.ediv`:
    for `1 ≤ Q` and `-A ≤ x`, letting `c := (A + Q - 1) / Q`,
    we have `-c ≤ x / Q`. -/
theorem neg_ediv_ceil_bound (A Q x : Int) (hQ : 1 ≤ Q) (hx : -A ≤ x) :
    -((A + Q - 1) / Q) ≤ x / Q := by
  let c : Int := (A + Q - 1) / Q
  have hdiv : Q * c + (A + Q - 1) % Q = A + Q - 1 := Int.mul_ediv_add_emod (A + Q - 1) Q
  have hmod_lt : (A + Q - 1) % Q < Q := Int.emod_lt_of_pos (A + Q - 1) (by omega)
  have hQc : A ≤ Q * c := by omega
  have hneg : (-c) * Q ≤ x := by
    have heq : (-c) * Q = -(Q * c) := by rw [Int.neg_mul, Int.mul_comm]
    omega
  have hdiv2 : (-c) * Q / Q ≤ x / Q := Int.ediv_le_ediv (by omega) hneg
  have hcancel : (-c) * Q / Q = -c := Int.mul_ediv_cancel (-c) (by omega)
  omega

/-- Floor upper bound over Euclidean `Int.ediv`:
    for `1 ≤ Q`, `0 ≤ B`, and `x ≤ Q + B - 1`, we have `x / Q ≤ (Q + B - 1) / Q`. -/
theorem pos_ediv_floor_bound (Q B x : Int) (hQ : 1 ≤ Q) (hx : x ≤ Q + B - 1) :
    x / Q ≤ (Q + B - 1) / Q := by
  exact Int.ediv_le_ediv (by omega) hx

/-- Stage 1 lower-bound soundness of `eq:tight_window`:
    if `(A, M)` satisfies `q^t * qCeil + M ≤ A`, then any recursive index `q^l * (n + dlt) + off`
    with `-qCeil ≤ dlt`, `-M ≤ off`, `0 ≤ qCeil`, `l ≤ t`, `2 ≤ q` stays `≥ q^l * n - A`. -/
theorem tight_window_lower_bound (q t l : Nat) (hq : 2 ≤ q) (hlt : l ≤ t)
    (M A qCeil dlt off n : Int)
    (hqCeil : 0 ≤ qCeil) (hdlt : -qCeil ≤ dlt) (hoff : -M ≤ off)
    (hfix : (q : Int) ^ t * qCeil + M ≤ A) :
    (q : Int) ^ l * n - A ≤ (q : Int) ^ l * (n + dlt) + off := by
  have hqt_pos : (1 : Int) ≤ (q : Int) ^ t := int_pow_pos q hq t
  have hqt_nonneg : 0 ≤ (q : Int) ^ t * qCeil := Int.mul_nonneg (by omega) hqCeil
  have hMA : M ≤ A := by omega
  have hql_pos : (1 : Int) ≤ (q : Int) ^ l := int_pow_pos q hq l
  have hql_le : (q : Int) ^ l ≤ (q : Int) ^ t := int_pow_mono q hq l t hlt
  rw [Int.mul_add]
  by_cases hd0 : 0 ≤ dlt
  · have hmul : 0 ≤ (q : Int) ^ l * dlt := Int.mul_nonneg (by omega) hd0
    omega
  · have hm1 : (q : Int) ^ l * (-qCeil) ≤ (q : Int) ^ l * dlt :=
      Int.mul_le_mul_of_nonneg_left hdlt (by omega)
    have hneg : (q : Int) ^ l * (-qCeil) = -((q : Int) ^ l * qCeil) := Int.mul_neg _ _
    have hm2 : (q : Int) ^ l * qCeil ≤ (q : Int) ^ t * qCeil :=
      Int.mul_le_mul_of_nonneg_right hql_le hqCeil
    omega

/-- Stage 1 upper-bound soundness of `eq:tight_window`:
    if `(B, N)` satisfies `q^l * dMax + N ≤ B + q^l - 1`, then any recursive index `q^l * (n + dlt) + off`
    with `dlt ≤ dMax`, `off ≤ N` stays strictly below `q^l * (n + 1) + B`. -/
theorem tight_window_upper_bound (q l : Nat) (hq : 2 ≤ q)
    (N B dMax dlt off n : Int)
    (hdlt : dlt ≤ dMax) (hoff : off ≤ N)
    (hfix : (q : Int) ^ l * dMax + N ≤ B + (q : Int) ^ l - 1) :
    (q : Int) ^ l * (n + dlt) + off < (q : Int) ^ l * (n + 1) + B := by
  have hql_pos : (1 : Int) ≤ (q : Int) ^ l := int_pow_pos q hq l
  have hmul : (q : Int) ^ l * dlt ≤ (q : Int) ^ l * dMax :=
    Int.mul_le_mul_of_nonneg_left hdlt (by omega)
  have hexp1 : (q : Int) ^ l * (n + dlt) = (q : Int) ^ l * n + (q : Int) ^ l * dlt := Int.mul_add ..
  have hexp2 : (q : Int) ^ l * (n + 1) = (q : Int) ^ l * n + (q : Int) ^ l := by
    rw [Int.mul_add, Int.mul_one]
  omega

/-! ## 2. Stage 2 (`metaseq.dfao`): Algebraic Soundness of `exact_lsb_kernel_size` -/

def stateReached {q : Nat} {α σ : Type} (M : DFAO q α σ) (w : List (Fin q)) : σ :=
  w.foldl M.step M.init

def pullbackMap {q : Nat} {α σ : Type} (M : DFAO q α σ) (suf : List (Fin q)) (s : σ) : α :=
  M.out (suf.foldl M.step s)

theorem dfaoEval_append {q : Nat} {α σ : Type} (M : DFAO q α σ) (w suf : List (Fin q)) :
    dfaoEval M (w ++ suf) = pullbackMap M suf (stateReached M w) := by
  simp only [dfaoEval, pullbackMap, stateReached, List.foldl_append]

theorem pullbackMap_cons {q : Nat} {α σ : Type} (M : DFAO q α σ) (r : Fin q)
    (suf : List (Fin q)) (s : σ) :
    pullbackMap M (r :: suf) s = pullbackMap M suf (M.step s r) := rfl

private theorem foldl_wordVal_shift_cd (q : Nat) (acc : Nat) (w : List (Fin q)) :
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

/-- MSB concatenation `w ++ suf` computes `q^|suf| * val(w) + val(suf)`. -/
theorem wordVal_append (q : Nat) (w suf : List (Fin q)) :
    wordVal q (w ++ suf) = q ^ suf.length * wordVal q w + wordVal q suf := by
  unfold wordVal
  rw [List.foldl_append]
  have hshift := foldl_wordVal_shift_cd q (List.foldl (fun acc d => q * acc + d.val) 0 w) suf
  unfold wordVal at hshift
  rw [hshift, Nat.mul_comm]

/-- Soundness & completeness of `exact_lsb_kernel_size`:
    on any reachable DFAO, two LSB kernel slices `(w ++ suf1)` and `(w ++ suf2)`
    agree for all MSB prefixes `w` iff their state pullback maps `Q → α` are equal. -/
theorem exact_lsb_kernel_iff_stateMap_eq {q : Nat} {α σ : Type} (M : DFAO q α σ)
    (hreach : ∀ s : σ, ∃ w : List (Fin q), stateReached M w = s)
    (suf1 suf2 : List (Fin q)) :
    (∀ w : List (Fin q), dfaoEval M (w ++ suf1) = dfaoEval M (w ++ suf2)) ↔
    (∀ s : σ, pullbackMap M suf1 s = pullbackMap M suf2 s) := by
  constructor
  · intro h s
    obtain ⟨w, rfl⟩ := hreach s
    have hw := h w
    rwa [dfaoEval_append, dfaoEval_append] at hw
  · intro h w
    rw [dfaoEval_append, dfaoEval_append]
    exact h (stateReached M w)

/-! ## 3. Stage 3 (`metaseq.regular`): LSB-Transpose Base-`k² → k` Unfolding Soundness -/

inductive LSBUnfoldState (k : Nat) (V : Type) where
  | idle : V → LSBUnfoldState k V
  | half : Fin k → V → LSBUnfoldState k V

def pairDigit {k : Nat} (lo hi : Fin k) : Fin (k * k) :=
  ⟨k * hi.val + lo.val, by
    have h1 : hi.val + 1 ≤ k := hi.isLt
    have h2 : lo.val < k := lo.isLt
    have hm : hi.val * k + k ≤ k * k := by
      have : (hi.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k h1
      simpa [Nat.add_mul, Nat.one_mul] using this
    rw [Nat.mul_comm k hi.val]
    omega⟩

def lsbUnfoldStep {k : Nat} {V : Type} (act : Fin (k * k) → V → V) :
    LSBUnfoldState k V → Fin k → LSBUnfoldState k V
  | .idle v, lo => .half lo v
  | .half lo v, hi => .idle (act (pairDigit lo hi) v)

def lsbPairDigits {k : Nat} (hk : 0 < k) : List (Fin k) → List (Fin (k * k))
  | [] => []
  | [lo] => [pairDigit lo ⟨0, hk⟩]
  | lo :: hi :: rest => pairDigit lo hi :: lsbPairDigits hk rest

def lsbReadout {k : Nat} {V R : Type} (hk : 0 < k) (act : Fin (k * k) → V → V)
    (outFn : V → R) : LSBUnfoldState k V → R
  | .idle v => outFn v
  | .half lo v => outFn (act (pairDigit lo ⟨0, hk⟩) v)

/-- Stage 3 exact equivalence (`Paper_D` Section 4 Step 4):
    reading LSB digits one by one through the `(1 + k)`-register unfolded automaton
    from `(idle v)` produces the exact same folded product as grouping into base-`k²`
    digit pairs with implicit top zero digit for odd lengths. -/
theorem lsbUnfold_pair_equiv {k : Nat} {V R : Type} (hk : 0 < k)
    (act : Fin (k * k) → V → V) (outFn : V → R) :
    ∀ (ds : List (Fin k)) (v : V),
      lsbReadout hk act outFn (ds.foldl (lsbUnfoldStep act) (.idle v)) =
      outFn ((lsbPairDigits hk ds).foldl (fun acc D => act D acc) v) := by
  intro ds
  -- Strong induction on list length to handle two steps (`lo :: hi :: rest`) cleanly
  suffices hgen : ∀ (n : Nat) (l : List (Fin k)) (v : V), l.length ≤ n →
      lsbReadout hk act outFn (l.foldl (lsbUnfoldStep act) (.idle v)) =
      outFn ((lsbPairDigits hk l).foldl (fun acc D => act D acc) v) from
    fun v => hgen ds.length ds v (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l v hl
    cases l with
    | nil => rfl
    | cons _ _ => simp at hl
  | succ m ih =>
    intro l v hl
    cases l with
    | nil => rfl
    | cons lo rest =>
      cases rest with
      | nil =>
        simp [lsbUnfoldStep, lsbReadout, lsbPairDigits]
      | cons hi tl =>
        simp only [List.foldl_cons, lsbUnfoldStep, lsbPairDigits]
        exact ih tl (act (pairDigit lo hi) v) (by simp only [List.length_cons] at hl; omega)

/-- Leading-zero invariance: padding an MSB zero digit (at the LSB tail end)
    leaves the base-`k²` evaluation invariant whenever `act 0` fixes zero-padded words. -/
theorem lsbPairDigits_append_even_zeros {k : Nat} {V : Type} (hk : 0 < k)
    (act : Fin (k * k) → V → V) (v : V) (h0 : act ⟨0, Nat.mul_pos hk hk⟩ v = v) :
    (lsbPairDigits hk [⟨0, hk⟩, ⟨0, hk⟩]).foldl (fun acc D => act D acc) v = v := by
  have hz : pairDigit ⟨0, hk⟩ ⟨0, hk⟩ = ⟨0, Nat.mul_pos hk hk⟩ := by
    apply Fin.ext
    simp [pairDigit]
  simp only [lsbPairDigits, List.foldl_cons, List.foldl_nil, hz, h0]

private theorem lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := lt_two_pow n
    rw [Nat.pow_succ]
    omega

private theorem freeze_dyadic_block (a : Nat → Nat) (z : Nat)
    (hfreeze : ∀ n, 1 ≤ n → a n = z → a (2 * n) = z ∧ a (2 * n + 1) = z)
    (n0 : Nat) (hn0 : 1 ≤ n0) (haz : a n0 = z) :
    ∀ e r : Nat, r < 2 ^ e → a (2 ^ e * n0 + r) = z := by
  intro e
  induction e with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simpa using haz
  | succ e ih =>
    intro r hr
    have hrp : r / 2 < 2 ^ e := by
      have : 2 ^ (e + 1) = 2 ^ e * 2 := Nat.pow_succ 2 e
      omega
    have hparent := ih (r / 2) hrp
    have hpos : 1 ≤ 2 ^ e * n0 + r / 2 := by
      have hpe : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
      have hm : 1 * 1 ≤ 2 ^ e * n0 := Nat.mul_le_mul hpe hn0
      omega
    have hch := hfreeze (2 ^ e * n0 + r / 2) hpos hparent
    have heq : 2 ^ (e + 1) * n0 + r = 2 * (2 ^ e * n0 + r / 2) + r % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
      omega
    rw [heq]
    have hmod : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases hmod with hb | hb <;> rw [hb]
    · exact hch.1
    · exact hch.2

private theorem periodic_mul_step (a : Nat → Nat) (N0 p : Nat)
    (hper : ∀ m, N0 ≤ m → a (m + p) = a m) :
    ∀ t m : Nat, N0 ≤ m → a (m + t * p) = a m := by
  intro t
  induction t with
  | zero => intro m _; simp
  | succ t ih =>
    intro m hm
    have hs : m + (t + 1) * p = (m + t * p) + p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hs, hper (m + t * p) (by omega), ih m hm]

/-- Structural Walnut-to-Lean aperiodicity theorem (discharging `ModStern3`!):
    if `a` freezes at value `z` on dyadic children (`n ≥ 1 → a n = z → a (2n) = z ∧ a (2n+1) = z`),
    hits `z` at some `n0 ≥ 1`, and avoids `z` on every power of 2 (`∀ k, a (2^k) ≠ z`),
    then `a` is NOT ultimately periodic! -/
theorem freezing_with_pow2_nonzero_aperiodic (a : Nat → Nat) (z : Nat)
    (hfreeze : ∀ n, 1 ≤ n → a n = z → a (2 * n) = z ∧ a (2 * n + 1) = z)
    (hhas : ∃ n0, 1 ≤ n0 ∧ a n0 = z)
    (hpow2 : ∀ k, a (2 ^ k) ≠ z) :
    ¬ (∃ p N0 : Nat, 1 ≤ p ∧ ∀ m, N0 ≤ m → a (m + p) = a m) := by
  rintro ⟨p, N0, hp, hper⟩
  obtain ⟨n0, hn0, haz⟩ := hhas
  let e : Nat := N0 + p
  let k : Nat := e + n0
  have he_pow : e < 2 ^ e := lt_two_pow e
  have hn0_pow : n0 < 2 ^ n0 := lt_two_pow n0
  have h1e : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
  have h2k_eq : 2 ^ k = 2 ^ e * 2 ^ n0 := Nat.pow_add 2 e n0
  have hge_prod : 2 ^ e * n0 ≤ 2 ^ k := by
    rw [h2k_eq]
    exact Nat.mul_le_mul_left (2 ^ e) (by omega)
  let d : Nat := 2 ^ k - 2 ^ e * n0
  let r : Nat := d % p
  let t : Nat := d / p
  have hr_lt : r < p := Nat.mod_lt d (by omega)
  have hr_pow : r < 2 ^ e := by omega
  have hstart_ge : N0 ≤ 2 ^ e * n0 + r := by
    have hm : 2 ^ e * 1 ≤ 2 ^ e * n0 := Nat.mul_le_mul_left (2 ^ e) hn0
    omega
  have hdecomp : 2 ^ k = (2 ^ e * n0 + r) + t * p := by
    have hdm : d = p * t + r := (Nat.div_add_mod d p).symm
    have hmul : p * t = t * p := Nat.mul_comm p t
    omega
  have ha1 : a (2 ^ k) = a (2 ^ e * n0 + r) := by
    rw [hdecomp]
    exact periodic_mul_step a N0 p hper t (2 ^ e * n0 + r) hstart_ge
  have ha2 : a (2 ^ e * n0 + r) = z := freeze_dyadic_block a z hfreeze n0 hn0 haz e r hr_pow
  exact hpow2 k (ha1.trans ha2)

/-! ## 4. Stage 4 (`metaseq.jsr`): Multi-Block Similarity, Full-Rank Vertices, & Suite 3 `decide` -/

def checkBlockAtOffset (dimFull off dim : Nat) (T B : List (List QRat)) : Bool :=
  (T.length == dimFull) && (B.length == dim) &&
  ((List.range dim).all fun i =>
    (List.range dim).all fun j =>
      QRat.eqRat (listGetD (listGetD T (off + i) []) (off + j) QRat.zero)
                 (listGetD (listGetD B i []) j QRat.zero)) &&
  ((List.range (dimFull - (off + dim))).all fun iOff =>
    let i := off + dim + iOff
    (List.range dim).all fun jOff =>
      QRat.eqRat (listGetD (listGetD T i []) (off + jOff) QRat.zero) QRat.zero)

def checkMultiSimilarity {D : Int} (cert : MultiBlockJSRData D) : Bool :=
  let PP := matMulQRat cert.P cert.PInv
  let PP2 := matMulQRat cert.PInv cert.P
  let T0 := matMulQRat cert.PInv (matMulQRat cert.M0 cert.P)
  let T1 := matMulQRat cert.PInv (matMulQRat cert.M1 cert.P)
  let totalDim := cert.blocks.foldl (fun acc b => acc + b.dim) 0
  let contig := (cert.blocks.foldl (fun (ok, expOff) b =>
    (ok && b.offset == expOff && b.dim > 0, expOff + b.dim)) (true, 0)).1
  isRectMat cert.dimFull cert.dimFull cert.M0 &&
  isRectMat cert.dimFull cert.dimFull cert.M1 &&
  isRectMat cert.dimFull cert.dimFull cert.P &&
  isRectMat cert.dimFull cert.dimFull cert.PInv &&
  (cert.words == allBinWords cert.L) &&
  qsqrtNonnegRaw cert.lam && !(QSqrt.eqQ cert.lam QSqrt.zero) &&
  matEqQRat PP (idQRat cert.dimFull) &&
  matEqQRat PP2 (idQRat cert.dimFull) &&
  (totalDim == cert.dimFull) && contig &&
  (cert.blocks.all fun b =>
    isRectMat b.dim b.dim b.B0 &&
    isRectMat b.dim b.dim b.B1 &&
    checkBlockAtOffset cert.dimFull b.offset b.dim T0 b.B0 &&
    checkBlockAtOffset cert.dimFull b.offset b.dim T1 b.B1)

def checkBlockFullRank {D : Int} (b : BlockPolytopeData D) : Bool :=
  let vSub := b.pivIndices.map fun idx => listGetD b.verts idx []
  isRectMat b.K b.dim b.verts &&
  isRectMat b.dim b.dim b.vSubInv &&
  (b.pivIndices.length == b.dim) &&
  (b.pivIndices.all fun idx => idx < b.K) &&
  matEqQSqrt (matMulQSqrt vSub b.vSubInv) (idQSqrt D b.dim)

def checkBlockWordStep {D : Int} (L : Nat) (lam : QSqrt D) (words : List (List (Fin 2)))
    (b : BlockPolytopeData D) (wi : Nat) : Bool :=
  let w := listGetD words wi []
  let Bw := wordProdQRatLeft b.B0 b.B1 w
  let wRows := listGetD b.witnesses wi []
  (w.length == L) &&
  (wRows.length == b.K) &&
  ((List.range b.K).all fun vi =>
    let v := listGetD b.verts vi []
    let coeffs := listGetD wRows vi []
    let scaledCombo := (combineVerts coeffs b.verts b.dim).map (fun x => QSqrt.mul lam x)
    (coeffs.length == b.K) &&
    vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) &&
    qsqrtNonnegRaw (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs)))

def checkBlockWordSlice {D : Int} (L : Nat) (lam : QSqrt D) (words : List (List (Fin 2)))
    (b : BlockPolytopeData D) (lo count : Nat) : Bool :=
  (List.range count).all fun off => checkBlockWordStep L lam words b (lo + off)

def checkFullMultiBlockCert {D : Int} (cert : MultiBlockJSRData D) : Bool :=
  checkMultiSimilarity cert &&
  cert.blocks.all (fun b =>
    checkBlockFullRank b &&
    checkBlockWordSlice cert.L cert.lam cert.words b 0 (2 ^ cert.L))

private theorem range_all_append_d (a b : Nat) (P : Nat → Bool) :
    (List.range (a + b)).all P = ((List.range a).all P && (List.range b).all (fun t => P (a + t))) := by
  have hsplit : List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
    induction b with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc]
  rw [hsplit, List.all_append, List.all_map]
  rfl

private theorem listGetD_eq_of_mem_d {α : Type} (xs : List α) (dflt : α) :
    ∀ x ∈ xs, ∃ idx < xs.length, listGetD xs idx dflt = x := by
  induction xs with
  | nil => intro x hx; contradiction
  | cons a as ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · obtain ⟨i, hi, heq⟩ := ih x htl
      exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩

/-- Semantic soundness of `checkFullMultiBlockCert`:
    every certified Suite 3 multi-block instance guarantees `P ∈ GL_d(Q)` block-upper-triangularization,
    full `Q(√D)` vertex rank in every block, and for **every** word `w ∈ {0, 1}^L` and **every**
    vertex `vi < b.K`, exact `Q(√D)` polytope containment `λ v'_i ∈ conv(±V)` with `‖c‖_1 ≤ 1`. -/
theorem multiBlock_jsr_cert_sound {D : Int} (cert : MultiBlockJSRData D)
    (hfull : checkFullMultiBlockCert cert = true) :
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
            qsqrtNonnegRaw (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs)) = true := by
  unfold checkFullMultiBlockCert at hfull
  rw [Bool.and_eq_true] at hfull
  rcases hfull with ⟨hsim, hblks⟩
  refine ⟨hsim, fun b hb => ?_⟩
  have hblk := (List.all_eq_true.mp hblks) b hb
  rw [Bool.and_eq_true] at hblk
  rcases hblk with ⟨hrank, hslice⟩
  refine ⟨hrank, fun w hw => ?_⟩
  have hwords : cert.words = allBinWords cert.L := by
    unfold checkMultiSimilarity at hsim
    repeat rw [Bool.and_eq_true] at hsim
    exact beq_iff_eq.mp hsim.1.1.1.1.1.1.1.2
  have hmem : w ∈ cert.words := by
    rw [hwords]
    exact (mem_allBinWords_iff cert.L w).mpr hw
  obtain ⟨wi, hwi_len, hwi_eq⟩ := listGetD_eq_of_mem_d cert.words [] w hmem
  have hlen : cert.words.length = 2 ^ cert.L := by rw [hwords]; exact allBinWords_length cert.L
  have hwi : wi < 2 ^ cert.L := by omega
  refine ⟨wi, hwi, hwi_eq, fun vi hvi => ?_⟩
  unfold checkBlockWordSlice at hslice
  have hstep := (List.all_eq_true.mp hslice) wi (List.mem_range.mpr hwi)
  rw [Nat.zero_add] at hstep
  unfold checkBlockWordStep at hstep
  repeat rw [Bool.and_eq_true] at hstep
  have hvert := (List.all_eq_true.mp hstep.2) vi (List.mem_range.mpr hvi)
  repeat rw [Bool.and_eq_true] at hvert
  rcases hvert with ⟨⟨_, hvec⟩, hl1⟩
  dsimp only at hvec hl1 ⊢
  rw [hwi_eq] at hvec
  exact ⟨hvec, hl1⟩

def emptyBlock (D : Int) : BlockPolytopeData D :=
  { offset := 0, dim := 0, K := 0, B0 := [], B1 := [], verts := [], pivIndices := [], vSubInv := [], witnesses := [] }

-- 1. `a_2 (Proto)`: d=6, blocks=[1,4,1], L=1, D=1, rate=2 (16 inclusions)
theorem suite3_a2Proto_similarity : checkMultiSimilarity a2ProtoFullCert = true := by decide
theorem suite3_a2Proto_ranks : a2ProtoFullCert.blocks.all checkBlockFullRank = true := by decide
theorem suite3_a2Proto_polytopes :
    a2ProtoFullCert.blocks.all (fun b =>
      checkBlockWordSlice a2ProtoFullCert.L a2ProtoFullCert.lam a2ProtoFullCert.words b 0 2) = true := by decide
theorem suite3_a2Proto_certified : checkFullMultiBlockCert a2ProtoFullCert = true := by
  unfold checkFullMultiBlockCert
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨suite3_a2Proto_similarity, fun b hb => ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨(List.all_eq_true.mp suite3_a2Proto_ranks) b hb, (List.all_eq_true.mp suite3_a2Proto_polytopes) b hb⟩

-- 2. `W03_m2`: d=3, blocks=[1,2], L=1, D=1, rate=3 (6 inclusions)
theorem suite3_w03m2_similarity : checkMultiSimilarity w03m2FullCert = true := by decide
theorem suite3_w03m2_ranks : w03m2FullCert.blocks.all checkBlockFullRank = true := by decide
theorem suite3_w03m2_polytopes :
    w03m2FullCert.blocks.all (fun b =>
      checkBlockWordSlice w03m2FullCert.L w03m2FullCert.lam w03m2FullCert.words b 0 2) = true := by decide
theorem suite3_w03m2_certified : checkFullMultiBlockCert w03m2FullCert = true := by
  unfold checkFullMultiBlockCert
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨suite3_w03m2_similarity, fun b hb => ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨(List.all_eq_true.mp suite3_w03m2_ranks) b hb, (List.all_eq_true.mp suite3_w03m2_polytopes) b hb⟩

-- 3. `b_2`: d=7, blocks=[4,2,1], L=3, D=17, rate=(5+sqrt(17))/2 ^ (1/3) (all 3 blocks = 112 inclusions)
theorem suite3_b2_similarity : checkMultiSimilarity b2FullCert = true := by decide
theorem suite3_b2_ranks : b2FullCert.blocks.all checkBlockFullRank = true := by decide
theorem suite3_b2_blk0_b0 :
    checkBlockWordSlice b2FullCert.L b2FullCert.lam b2FullCert.words (listGetD b2FullCert.blocks 0 (emptyBlock 17)) 0 4 = true := by decide
theorem suite3_b2_blk0_b1 :
    checkBlockWordSlice b2FullCert.L b2FullCert.lam b2FullCert.words (listGetD b2FullCert.blocks 0 (emptyBlock 17)) 4 4 = true := by decide
theorem suite3_b2_blk1 :
    checkBlockWordSlice b2FullCert.L b2FullCert.lam b2FullCert.words (listGetD b2FullCert.blocks 1 (emptyBlock 17)) 0 8 = true := by decide
theorem suite3_b2_blk2 :
    checkBlockWordSlice b2FullCert.L b2FullCert.lam b2FullCert.words (listGetD b2FullCert.blocks 2 (emptyBlock 17)) 0 8 = true := by decide
theorem suite3_b2_certified : checkFullMultiBlockCert b2FullCert = true := by
  unfold checkFullMultiBlockCert
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨suite3_b2_similarity, fun b hb => ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨(List.all_eq_true.mp suite3_b2_ranks) b hb, ?_⟩
  change checkBlockWordSlice b2FullCert.L b2FullCert.lam b2FullCert.words b 0 (4 + 4) = true
  obtain ⟨i, hi_len, rfl⟩ := listGetD_eq_of_mem_d b2FullCert.blocks (emptyBlock 17) b hb
  have hlen : b2FullCert.blocks.length = 3 := rfl
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · unfold checkBlockWordSlice
    rw [range_all_append_d 4 4, Bool.and_eq_true]
    exact ⟨suite3_b2_blk0_b0, suite3_b2_blk0_b1⟩
  · exact suite3_b2_blk1
  · exact suite3_b2_blk2

-- 4. `V1_TM_Stern`: d=5, blocks=[4,1], L=4, D=577 (all 2 blocks = 176 inclusions)
theorem suite3_v1_similarity : checkMultiSimilarity v1FullCert = true := by decide
theorem suite3_v1_ranks : v1FullCert.blocks.all checkBlockFullRank = true := by decide
theorem suite3_v1_blk0_b0 :
    checkBlockWordSlice v1FullCert.L v1FullCert.lam v1FullCert.words (listGetD v1FullCert.blocks 0 (emptyBlock 577)) 0 4 = true := by decide
theorem suite3_v1_blk0_b1 :
    checkBlockWordSlice v1FullCert.L v1FullCert.lam v1FullCert.words (listGetD v1FullCert.blocks 0 (emptyBlock 577)) 4 4 = true := by decide
theorem suite3_v1_blk0_b2 :
    checkBlockWordSlice v1FullCert.L v1FullCert.lam v1FullCert.words (listGetD v1FullCert.blocks 0 (emptyBlock 577)) 8 4 = true := by decide
theorem suite3_v1_blk0_b3 :
    checkBlockWordSlice v1FullCert.L v1FullCert.lam v1FullCert.words (listGetD v1FullCert.blocks 0 (emptyBlock 577)) 12 4 = true := by decide
theorem suite3_v1_blk1 :
    checkBlockWordSlice v1FullCert.L v1FullCert.lam v1FullCert.words (listGetD v1FullCert.blocks 1 (emptyBlock 577)) 0 16 = true := by decide
theorem suite3_v1_certified : checkFullMultiBlockCert v1FullCert = true := by
  unfold checkFullMultiBlockCert
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨suite3_v1_similarity, fun b hb => ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨(List.all_eq_true.mp suite3_v1_ranks) b hb, ?_⟩
  change checkBlockWordSlice v1FullCert.L v1FullCert.lam v1FullCert.words b 0 (4 + 4 + 4 + 4) = true
  obtain ⟨i, hi_len, rfl⟩ := listGetD_eq_of_mem_d v1FullCert.blocks (emptyBlock 577) b hb
  have hlen : v1FullCert.blocks.length = 2 := rfl
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · unfold checkBlockWordSlice
    rw [range_all_append_d (4 + 4 + 4) 4, Bool.and_eq_true]
    refine ⟨?_, suite3_v1_blk0_b3⟩
    rw [range_all_append_d (4 + 4) 4, Bool.and_eq_true]
    refine ⟨?_, suite3_v1_blk0_b2⟩
    rw [range_all_append_d 4 4, Bool.and_eq_true]
    exact ⟨suite3_v1_blk0_b0, suite3_v1_blk0_b1⟩
  · exact suite3_v1_blk1

-- 5. `B2_14`: d=5, blocks=[1,2,2], L=1, D=5, rate=phi (all 3 blocks = 12 inclusions)
theorem suite3_b214_similarity : checkMultiSimilarity b214FullCert = true := by decide
theorem suite3_b214_ranks : b214FullCert.blocks.all checkBlockFullRank = true := by decide
theorem suite3_b214_polytopes :
    b214FullCert.blocks.all (fun b =>
      checkBlockWordSlice b214FullCert.L b214FullCert.lam b214FullCert.words b 0 2) = true := by decide
theorem suite3_b214_certified : checkFullMultiBlockCert b214FullCert = true := by
  unfold checkFullMultiBlockCert
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨suite3_b214_similarity, fun b hb => ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨(List.all_eq_true.mp suite3_b214_ranks) b hb, (List.all_eq_true.mp suite3_b214_polytopes) b hb⟩

-- 6. `M2_mul3_both`: d=8, blocks=[1,1,4,1,1], L=4, D=1, rate=3 (all 5 blocks = 128 inclusions)
theorem suite3_m2Mul3_similarity : checkMultiSimilarity m2Mul3FullCert = true := by decide
theorem suite3_m2Mul3_ranks : m2Mul3FullCert.blocks.all checkBlockFullRank = true := by decide
theorem suite3_m2Mul3_b0 :
    m2Mul3FullCert.blocks.all (fun b =>
      checkBlockWordSlice m2Mul3FullCert.L m2Mul3FullCert.lam m2Mul3FullCert.words b 0 4) = true := by decide
theorem suite3_m2Mul3_b1 :
    m2Mul3FullCert.blocks.all (fun b =>
      checkBlockWordSlice m2Mul3FullCert.L m2Mul3FullCert.lam m2Mul3FullCert.words b 4 4) = true := by decide
theorem suite3_m2Mul3_b2 :
    m2Mul3FullCert.blocks.all (fun b =>
      checkBlockWordSlice m2Mul3FullCert.L m2Mul3FullCert.lam m2Mul3FullCert.words b 8 4) = true := by decide
theorem suite3_m2Mul3_b3 :
    m2Mul3FullCert.blocks.all (fun b =>
      checkBlockWordSlice m2Mul3FullCert.L m2Mul3FullCert.lam m2Mul3FullCert.words b 12 4) = true := by decide
theorem suite3_m2Mul3_certified : checkFullMultiBlockCert m2Mul3FullCert = true := by
  unfold checkFullMultiBlockCert
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨suite3_m2Mul3_similarity, fun b hb => ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨(List.all_eq_true.mp suite3_m2Mul3_ranks) b hb, ?_⟩
  change checkBlockWordSlice m2Mul3FullCert.L m2Mul3FullCert.lam m2Mul3FullCert.words b 0 (4 + 4 + 4 + 4) = true
  unfold checkBlockWordSlice
  rw [range_all_append_d (4 + 4 + 4) 4, Bool.and_eq_true]
  refine ⟨?_, (List.all_eq_true.mp suite3_m2Mul3_b3) b hb⟩
  rw [range_all_append_d (4 + 4) 4, Bool.and_eq_true]
  refine ⟨?_, (List.all_eq_true.mp suite3_m2Mul3_b2) b hb⟩
  rw [range_all_append_d 4 4, Bool.and_eq_true]
  exact ⟨(List.all_eq_true.mp suite3_m2Mul3_b0) b hb, (List.all_eq_true.mp suite3_m2Mul3_b1) b hb⟩

-- 7. `M2_add_c2_2`: d=8, blocks=[1,1,1,3,2], L=1, D=17, rate=(1+sqrt(17))/2 (all 5 blocks = 20 inclusions)
theorem suite3_m2AddC2_similarity : checkMultiSimilarity m2AddC2FullCert = true := by decide
theorem suite3_m2AddC2_ranks : m2AddC2FullCert.blocks.all checkBlockFullRank = true := by decide
theorem suite3_m2AddC2_polytopes :
    m2AddC2FullCert.blocks.all (fun b =>
      checkBlockWordSlice m2AddC2FullCert.L m2AddC2FullCert.lam m2AddC2FullCert.words b 0 2) = true := by decide
theorem suite3_m2AddC2_certified : checkFullMultiBlockCert m2AddC2FullCert = true := by
  unfold checkFullMultiBlockCert
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨suite3_m2AddC2_similarity, fun b hb => ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨(List.all_eq_true.mp suite3_m2AddC2_ranks) b hb, (List.all_eq_true.mp suite3_m2AddC2_polytopes) b hb⟩

-- 8. `rho_ab(a_2 mod 2)` (Paper C Thm 3 & Paper D Table 4): d=5, blocks=[1,2,2], L=1, D=5, rate=phi (12 inclusions)
theorem suite3_rhoAbA2_similarity : checkMultiSimilarity rhoAbA2FullCert = true := by decide
theorem suite3_rhoAbA2_ranks : rhoAbA2FullCert.blocks.all checkBlockFullRank = true := by decide
theorem suite3_rhoAbA2_polytopes :
    rhoAbA2FullCert.blocks.all (fun b =>
      checkBlockWordSlice rhoAbA2FullCert.L rhoAbA2FullCert.lam rhoAbA2FullCert.words b 0 2) = true := by decide
theorem suite3_rhoAbA2_certified : checkFullMultiBlockCert rhoAbA2FullCert = true := by
  unfold checkFullMultiBlockCert
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨suite3_rhoAbA2_similarity, fun b hb => ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨(List.all_eq_true.mp suite3_rhoAbA2_ranks) b hb, (List.all_eq_true.mp suite3_rhoAbA2_polytopes) b hb⟩

end MetaSeqFormal.PaperD

import MetaSeqFormal.Basic

/-!
Formalization of Collapse Theorems from Paper A and Paper B:
- Paper A, Lemma 2 (Window Contraction Bounds, ∀ q ≥ 2, M, N, n₁)
- Paper A, Theorem 1 (Stitched Prefix + Sliding-Window DFAO Universality, ∀ q ≥ 1, n₀ ≥ 1)
- Paper B, Theorem 2 (Skew-Product Block-Tensor Lifting to q-Regular Linear Representation, ∀ q, S, K ≥ 1)
-/

namespace MetaSeqFormal.Collapse

/-! ## 1. Paper A, Lemma 2: Window Contraction Under Nested Quotient Shift -/

private theorem nat_div_add_remainder_ge (x q : Nat) (hq : 0 < q) :
    q * (x / q) + (q - 1) ≥ x := by
  have hdm := Nat.div_add_mod x q
  have hmod : x % q < q := Nat.mod_lt x hq
  omega

theorem window_contraction_lower (q n' r δ M : Nat)
    (hq : 2 ≤ q) (hr : r < q) (hδM : δ ≤ M) (hδa : δ ≤ q * n' + r) :
    n' ≤ (q * n' + r - δ) / q + (M + q - 1) / q := by
  have hq0 : 0 < q := by omega
  have h1 : q * ((q * n' + r - δ) / q) + (q - 1) ≥ q * n' + r - δ :=
    nat_div_add_remainder_ge (q * n' + r - δ) q hq0
  have h2 : q * ((M + q - 1) / q) + (q - 1) ≥ M + q - 1 :=
    nat_div_add_remainder_ge (M + q - 1) q hq0
  have hsum : q * ((q * n' + r - δ) / q + (M + q - 1) / q) ≥ q * n' - (q - 1) := by
    rw [Nat.mul_add]
    omega
  by_cases hlt : n' ≤ (q * n' + r - δ) / q + (M + q - 1) / q
  · exact hlt
  · have hle : (q * n' + r - δ) / q + (M + q - 1) / q + 1 ≤ n' := by omega
    have hmul : q * ((q * n' + r - δ) / q + (M + q - 1) / q + 1) ≤ q * n' :=
      Nat.mul_le_mul_left q hle
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

theorem window_contraction_top (q n' r δ c N : Nat)
    (hq : 2 ≤ q) (hr : r < q) (hcN : c < N) :
    (q * n' + r - δ) / q + c < n' + N := by
  have hq0 : 0 < q := by omega
  have hle : q * n' + r - δ ≤ q * n' + r := Nat.sub_le _ _
  have hdiv_le : (q * n' + r - δ) / q ≤ (q * n' + r) / q := Nat.div_le_div_right hle
  have hdiv_exact : (q * n' + r) / q = n' := by
    rw [Nat.add_comm (q * n') r, Nat.mul_comm q n', Nat.add_mul_div_right r n' hq0,
      Nat.div_eq_of_lt hr, Nat.zero_add]
  omega

theorem window_shift_domain (q n' r δ c M N : Nat)
    (hq : 2 ≤ q) (hr : r < q) (hδM : δ ≤ M) (hδa : δ ≤ q * n' + r) (hcN : c < N)
    (hn' : (M + q - 1) / q ≤ n') :
    let idx := (q * n' + r - δ) / q + c
    n' - (M + q - 1) / q ≤ idx ∧ idx < n' + N := by
  have hlow := window_contraction_lower q n' r δ M hq hr hδM hδa
  have htop := window_contraction_top q n' r δ c N hq hr hcN
  exact ⟨by omega, htop⟩

/-! ## 2. Paper A, Theorem 1: Unconditional Stitched Prefix + Window DFAO Collapse -/

/-- Transition rule stitching exact prefix values `k < n0` into a closed terminal window automaton `σ_win`. -/
def stitchedDFAO {q n0 : Nat} {α σ_win : Type} (hn0 : 0 < n0)
    (U : Nat → α) (winOf : Nat → σ_win) (nextWin : σ_win → Fin q → σ_win)
    (outWin : σ_win → α) : DFAO q α (Sum (Fin n0) σ_win) where
  init := Sum.inl ⟨0, hn0⟩
  step st d :=
    match st with
    | Sum.inl k =>
      let m := q * k.val + d.val
      if h : m < n0 then Sum.inl ⟨m, h⟩ else Sum.inr (winOf m)
    | Sum.inr s => Sum.inr (nextWin s d)
  out st :=
    match st with
    | Sum.inl k => U k.val
    | Sum.inr s => outWin s

theorem stitchedDFAO_leading_zero {q n0 : Nat} {α σ_win : Type} (hq : 0 < q) (hn0 : 0 < n0)
    (U : Nat → α) (winOf : Nat → σ_win) (nextWin : σ_win → Fin q → σ_win)
    (outWin : σ_win → α) (w : List (Fin q)) :
    let M := stitchedDFAO hn0 U winOf nextWin outWin
    dfaoEval M (⟨0, hq⟩ :: w) = dfaoEval M w := by
  apply dfaoEval_zero_cons
  dsimp [stitchedDFAO]
  simp [hn0]

theorem stitchedDFAO_correct {q n0 : Nat} {α σ_win : Type} (hq : 0 < q) (hn0 : 0 < n0)
    (U : Nat → α) (winOf : Nat → σ_win) (nextWin : σ_win → Fin q → σ_win)
    (outWin : σ_win → α)
    (hwin_step : ∀ n ≥ n0, ∀ d : Fin q, winOf (q * n + d.val) = nextWin (winOf n) d)
    (hwin_out : ∀ n ≥ n0, outWin (winOf n) = U n)
    (w : List (Fin q)) :
    dfaoEval (stitchedDFAO hn0 U winOf nextWin outWin) w = U (wordVal q w) := by
  let M := stitchedDFAO hn0 U winOf nextWin outWin
  have hinv : ∀ (xs : List (Fin q)) (acc : Nat) (st : Sum (Fin n0) σ_win),
      (if h : acc < n0 then st = Sum.inl ⟨acc, h⟩ else st = Sum.inr (winOf acc)) →
      let finalN := xs.foldl (fun a d => q * a + d.val) acc
      let finalSt := xs.foldl M.step st
      if h : finalN < n0 then finalSt = Sum.inl ⟨finalN, h⟩ else finalSt = Sum.inr (winOf finalN) := by
    intro xs
    induction xs with
    | nil =>
      intro acc st hst
      exact hst
    | cons d ds ih =>
      intro acc st hst
      simp only [List.foldl_cons]
      apply ih (q * acc + d.val) (M.step st d)
      by_cases hacc : acc < n0
      · have hst' : st = Sum.inl ⟨acc, hacc⟩ := by simpa [hacc] using hst
        subst hst'
        dsimp [M, stitchedDFAO]
        by_cases hm : q * acc + d.val < n0
        · simp [hm]
        · simp [hm]
      · have hst' : st = Sum.inr (winOf acc) := by simpa [hacc] using hst
        subst hst'
        have hge : acc ≥ n0 := by omega
        have hmge : q * acc + d.val ≥ n0 := by
          have h1 : 1 * acc ≤ q * acc := Nat.mul_le_mul_right acc hq
          omega
        have hmneg : ¬ (q * acc + d.val < n0) := by omega
        simp only [hmneg, ↓reduceDIte]
        dsimp [M, stitchedDFAO]
        rw [hwin_step acc hge d]
  have hfin := hinv w 0 M.init (by simp [M, stitchedDFAO, hn0])
  dsimp [dfaoEval, wordVal]
  by_cases hlt : wordVal q w < n0
  · have hlt' : w.foldl (fun a d => q * a + d.val) 0 < n0 := hlt
    have hfin' : w.foldl M.step M.init = Sum.inl ⟨w.foldl (fun a d => q * a + d.val) 0, hlt'⟩ := by
      simpa [hlt'] using hfin
    rw [hfin']
    rfl
  · have hge : wordVal q w ≥ n0 := by omega
    have hneg : ¬ (w.foldl (fun a d => q * a + d.val) 0 < n0) := hlt
    have hfin' : w.foldl M.step M.init = Sum.inr (winOf (w.foldl (fun a d => q * a + d.val) 0)) := by
      simpa [hneg] using hfin
    rw [hfin']
    exact hwin_out (wordVal q w) hge

/-! ## 3. Paper B, Theorem 2: Skew-Product Block-Tensor Lifting Over Z -/

/-- One-hot block vector in `Z^{S * K}` placing `v` into block `s` and `0` elsewhere. -/
def oneHotBlock (S K : Nat) (s : Fin S) (v : List Int) : List Int :=
  (List.range S).flatMap fun j =>
    if j == s.val then v else List.replicate K 0

private theorem flatMap_range_length (K : Nat) :
    ∀ (m : Nat) (f : Nat → List Int),
      (∀ j, (f j).length = K) →
      ((List.range m).flatMap f).length = m * K := by
  intro m f hf
  induction m with
  | zero => simp [List.range_zero]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hf k, Nat.succ_mul]

theorem oneHotBlock_length (S K : Nat) (s : Fin S) (v : List Int) (hv : v.length = K) :
    (oneHotBlock S K s v).length = S * K := by
  unfold oneHotBlock
  apply flatMap_range_length
  intro j
  by_cases hj : j == s.val
  · simp [hj, hv]
  · simp [hj, List.length_replicate]

private def extractBlock (K : Nat) (j : Nat) (vec : List Int) : List Int :=
  (vec.drop (j * K)).take K

private theorem take_append_exact {α : Type} (a b : List α) : (a ++ b).take a.length = a := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem drop_append_exact {α : Type} (a b : List α) : (a ++ b).drop a.length = b := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem take_replicate_zero (K : Nat) : (List.replicate K (0 : Int)).take K = List.replicate K 0 := by
  simp [List.take_replicate]

private theorem extractBlock_oneHot_match (K : Nat) (v : List Int) (hv : v.length = K) :
    ∀ (m : Nat) (s : Nat),
      s < m →
      extractBlock K s ((List.range m).flatMap fun j => if j == s then v else List.replicate K 0) = v := by
  intro m s hsm
  induction m with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    let pref := (List.range k).flatMap fun j => if j == s then v else List.replicate K 0
    have hplen : pref.length = k * K := by
      apply flatMap_range_length
      intro j
      by_cases hj : j == s <;> simp [hj, hv, List.length_replicate]
    by_cases hsk : s = k
    · subst hsk
      have hbeq : (s == s) = true := beq_self_eq_true s
      simp only [hbeq, ite_true, extractBlock]
      rw [← hplen, drop_append_exact]
      rw [← hv]
      exact (List.take_length).symm ▸ rfl
    · have hs_lt : s < k := by omega
      have ihs := ih hs_lt
      unfold extractBlock at ihs ⊢
      have hdrop : (pref ++ if k == s then v else List.replicate K 0).drop (s * K) =
          pref.drop (s * K) ++ (if k == s then v else List.replicate K 0) :=
        List.drop_append_of_le_length (by rw [hplen]; exact Nat.mul_le_mul_right K (Nat.le_of_lt hs_lt))
      rw [hdrop]
      have hdrop_len : (pref.drop (s * K)).length ≥ K := by
        rw [List.length_drop, hplen]
        have hmul : s * K + K ≤ k * K := by
          have : s + 1 ≤ k := hs_lt
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right K this
        omega
      rw [List.take_append_of_le_length hdrop_len]
      exact ihs

private theorem extractBlock_oneHot_ne (K : Nat) (v : List Int) (hv : v.length = K) :
    ∀ (m s j : Nat),
      j < m → j ≠ s →
      extractBlock K j ((List.range m).flatMap fun i => if i == s then v else List.replicate K 0) =
        List.replicate K 0 := by
  intro m s j hjm hne
  induction m with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    let pref := (List.range k).flatMap fun i => if i == s then v else List.replicate K 0
    have hplen : pref.length = k * K := by
      apply flatMap_range_length
      intro i
      by_cases hi : i == s <;> simp [hi, hv, List.length_replicate]
    by_cases hjk : j = k
    · subst hjk
      have hbeq : (j == s) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ite_false, extractBlock]
      rw [← hplen, drop_append_exact, take_replicate_zero]
    · have hj_lt : j < k := by omega
      have ihj := ih hj_lt
      unfold extractBlock at ihj ⊢
      have hdrop : (pref ++ if k == s then v else List.replicate K 0).drop (j * K) =
          pref.drop (j * K) ++ (if k == s then v else List.replicate K 0) :=
        List.drop_append_of_le_length (by rw [hplen]; exact Nat.mul_le_mul_right K (Nat.le_of_lt hj_lt))
      rw [hdrop]
      have hdrop_len : (pref.drop (j * K)).length ≥ K := by
        rw [List.length_drop, hplen]
        have hmul : j * K + K ≤ k * K := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right K hj_lt
        omega
      rw [List.take_append_of_le_length hdrop_len]
      exact ihj

/-- Block-tensor lifted linear step over `Z^{S * K}` acting directly by summing incoming block maps `B s d`. -/
def blockTensorStep (S K : Nat) (sStep : Fin S → Fin q → Fin S)
    (B : Fin S → Fin q → List Int → List Int) (d : Fin q) (vec : List Int) : List Int :=
  (List.range S).flatMap fun dst =>
    (List.range S).foldl
      (fun acc src =>
        if hsrc : src < S then
          let srcF : Fin S := ⟨src, hsrc⟩
          if (sStep srcF d).val == dst then
            vecAdd acc (B srcF d (extractBlock K src vec))
          else acc
        else acc)
      (List.replicate K 0)

def blockTensorOut (S K : Nat) (rowOut : Fin S → List Int → Int) (vec : List Int) : Int :=
  (List.range S).foldl
    (fun acc src =>
      if hsrc : src < S then
        acc + rowOut ⟨src, hsrc⟩ (extractBlock K src vec)
      else acc)
    0

theorem blockTensorStep_oneHot (q S K : Nat) (sStep : Fin S → Fin q → Fin S)
    (B : Fin S → Fin q → List Int → List Int)
    (hB_zero : ∀ s d, B s d (List.replicate K 0) = List.replicate K 0)
    (hB_len : ∀ s d v, v.length = K → (B s d v).length = K)
    (s : Fin S) (d : Fin q) (v : List Int) (hv : v.length = K) :
    blockTensorStep S K sStep B d (oneHotBlock S K s v) =
    oneHotBlock S K (sStep s d) (B s d v) := by
  unfold blockTensorStep oneHotBlock
  congr 1
  funext dst
  let tgt := sStep s d
  have hdst_fold :
      (List.range S).foldl
        (fun acc src =>
          if hsrc : src < S then
            let srcF : Fin S := ⟨src, hsrc⟩
            if (sStep srcF d).val == dst then
              vecAdd acc (B srcF d (extractBlock K src ((List.range S).flatMap fun j => if j == s.val then v else List.replicate K 0)))
            else acc
          else acc)
        (List.replicate K 0) =
      if dst == tgt.val then B s d v else List.replicate K 0 := by
    have hstep_gen : ∀ (m : Nat) (hm : m ≤ S),
        (List.range m).foldl
          (fun acc src =>
            if hsrc : src < S then
              let srcF : Fin S := ⟨src, hsrc⟩
              if (sStep srcF d).val == dst then
                vecAdd acc (B srcF d (extractBlock K src ((List.range S).flatMap fun j => if j == s.val then v else List.replicate K 0)))
              else acc
            else acc)
          (List.replicate K 0) =
        if s.val < m ∧ dst == tgt.val then B s d v else List.replicate K 0 := by
      intro m hm
      induction m with
      | zero => simp [List.range_zero]
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ih (by omega)]
        have hkS : k < S := by omega
        simp only [hkS, ↓reduceDIte]
        by_cases hks : k = s.val
        · have hnot : ¬ (s.val < k) := by omega
          simp only [hnot, false_and, ite_false]
          have hFin : (⟨k, hkS⟩ : Fin S) = s := Fin.ext hks
          rw [hFin]
          have hmatch := extractBlock_oneHot_match K v hv S s.val s.isLt
          have hlt_succ : s.val < k + 1 := by omega
          by_cases hdt : (sStep s d).val == dst
          · have hdt' : (dst == tgt.val) = true := by
              rw [beq_iff_eq] at hdt ⊢; exact hdt.symm
            simp only [hdt, ite_true, hlt_succ, hdt', and_self]
            have hex : extractBlock K k ((List.range S).flatMap fun j => if j == s.val then v else List.replicate K 0) = v := by
              rw [hks]; exact hmatch
            rw [hex, ← hB_len s d v hv]
            exact vecAdd_replicate_zero_left (B s d v)
          · have hdt' : (dst == tgt.val) = false := by
              cases h : dst == tgt.val with
              | false => rfl
              | true =>
                rw [beq_iff_eq] at h
                have : (sStep s d).val = dst := h.symm
                rw [← beq_iff_eq] at this
                rw [this] at hdt; contradiction
            simp [hdt, hdt']
        · have hne : k ≠ s.val := hks
          have hzero := extractBlock_oneHot_ne K v hv S s.val k hkS hne
          rw [hzero, hB_zero ⟨k, hkS⟩ d]
          have hiff : s.val < k + 1 ↔ s.val < k := by omega
          simp only [hiff]
          by_cases hbranch : (sStep ⟨k, hkS⟩ d).val == dst
          · simp only [hbranch, ite_true]
            by_cases hcond : s.val < k ∧ dst == tgt.val
            · simp only [hcond]
              rw [← hB_len s d v hv]
              exact vecAdd_replicate_zero_right (B s d v)
            · simp only [hcond, ite_false]
              have hzz := vecAdd_replicate_zero_left (List.replicate K 0)
              rwa [List.length_replicate] at hzz
          · simp [hbranch]
    have hres := hstep_gen S (Nat.le_refl S)
    simpa [s.isLt] using hres
  exact hdst_fold

theorem blockTensorOut_oneHot (S K : Nat) (rowOut : Fin S → List Int → Int)
    (hOut_zero : ∀ s, rowOut s (List.replicate K 0) = 0)
    (s : Fin S) (v : List Int) (hv : v.length = K) :
    blockTensorOut S K rowOut (oneHotBlock S K s v) = rowOut s v := by
  unfold blockTensorOut oneHotBlock
  have hgen : ∀ (m : Nat) (hm : m ≤ S),
      (List.range m).foldl
        (fun acc src =>
          if hsrc : src < S then
            acc + rowOut ⟨src, hsrc⟩ (extractBlock K src ((List.range S).flatMap fun j => if j == s.val then v else List.replicate K 0))
          else acc) 0 =
      if s.val < m then rowOut s v else 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hkS : k < S := by omega
      simp only [hkS, ↓reduceDIte]
      by_cases hks : k = s.val
      · have hnot : ¬ (s.val < k) := by omega
        have hlt : s.val < k + 1 := by omega
        simp only [hnot, hlt, ite_false, ite_true, Int.zero_add]
        have hFin : (⟨k, hkS⟩ : Fin S) = s := Fin.ext hks
        rw [hFin]
        have hex := extractBlock_oneHot_match K v hv S s.val s.isLt
        rw [hks, hex]
      · have hzero := extractBlock_oneHot_ne K v hv S s.val k hkS hks
        rw [hzero, hOut_zero ⟨k, hkS⟩, Int.add_zero]
        have hiff : s.val < k + 1 ↔ s.val < k := by omega
        simp [hiff]
  simpa [s.isLt] using hgen S (Nat.le_refl S)

/-- Paper B Theorem 2: Skew-product lifting realizes any bounded-shift recurrence
    coupled to a q-automatic auxiliary state machine as an exact `q`-regular linear
    representation over `Z^{S * K}` (reading MSB-first). -/
theorem skewProduct_blockTensor_correct
    (q S K : Nat)
    (sOf : Nat → Fin S) (sInit : Fin S) (sStep : Fin S → Fin q → Fin S)
    (hs0 : sOf 0 = sInit)
    (hs_step : ∀ n d, sOf (q * n + d.val) = sStep (sOf n) d)
    (B : Fin S → Fin q → List Int → List Int)
    (hB_zero : ∀ s d, B s d (List.replicate K 0) = List.replicate K 0)
    (hB_len : ∀ s d v, v.length = K → (B s d v).length = K)
    (vecOf : Nat → List Int) (u0 : List Int) (hvec0 : vecOf 0 = u0)
    (hvec_len : ∀ n, (vecOf n).length = K)
    (hvec_step : ∀ n d, vecOf (q * n + d.val) = B (sOf n) d (vecOf n))
    (rowOut : Fin S → List Int → Int)
    (hOut_zero : ∀ s, rowOut s (List.replicate K 0) = 0)
    (X : Nat → Int)
    (hX : ∀ n, X n = rowOut (sOf n) (vecOf n))
    (w : List (Fin q)) :
    blockTensorOut S K rowOut
      (w.foldl (fun vec d => blockTensorStep S K sStep B d vec) (oneHotBlock S K sInit u0)) =
    X (wordVal q w) := by
  have hinv : ∀ (xs : List (Fin q)) (acc : Nat),
      xs.foldl (fun vec d => blockTensorStep S K sStep B d vec)
        (oneHotBlock S K (sOf acc) (vecOf acc)) =
      oneHotBlock S K (sOf (xs.foldl (fun a d => q * a + d.val) acc))
        (vecOf (xs.foldl (fun a d => q * a + d.val) acc)) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons d ds ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [blockTensorStep_oneHot q S K sStep B hB_zero hB_len (sOf acc) d (vecOf acc) (hvec_len acc)]
      rw [← hs_step acc d, ← hvec_step acc d]
      exact ih (q * acc + d.val)
  have h0 : oneHotBlock S K sInit u0 = oneHotBlock S K (sOf 0) (vecOf 0) := by
    rw [hs0, hvec0]
  rw [h0, hinv w 0]
  change blockTensorOut S K rowOut (oneHotBlock S K (sOf (wordVal q w)) (vecOf (wordVal q w))) =
    X (wordVal q w)
  rw [blockTensorOut_oneHot S K rowOut hOut_zero (sOf (wordVal q w)) (vecOf (wordVal q w)) (hvec_len (wordVal q w))]
  exact (hX (wordVal q w)).symm

theorem skewProduct_leading_zero
    (q S K : Nat) (hq : 0 < q)
    (sStep : Fin S → Fin q → Fin S)
    (B : Fin S → Fin q → List Int → List Int)
    (hB_zero : ∀ s d, B s d (List.replicate K 0) = List.replicate K 0)
    (hB_len : ∀ s d v, v.length = K → (B s d v).length = K)
    (sInit : Fin S) (u0 : List Int) (hu0 : u0.length = K)
    (hs_loop : sStep sInit ⟨0, hq⟩ = sInit)
    (hu_loop : B sInit ⟨0, hq⟩ u0 = u0)
    (w : List (Fin q)) :
    ((⟨0, hq⟩ :: w).foldl (fun vec d => blockTensorStep S K sStep B d vec) (oneHotBlock S K sInit u0)) =
    w.foldl (fun vec d => blockTensorStep S K sStep B d vec) (oneHotBlock S K sInit u0) := by
  simp only [List.foldl_cons]
  rw [blockTensorStep_oneHot q S K sStep B hB_zero hB_len sInit ⟨0, hq⟩ u0 hu0, hs_loop, hu_loop]

end MetaSeqFormal.Collapse

import MetaSeqFormal.Basic

/-!
Formalization of Separation & Boundary Theorems from Paper A and Paper B:
- Paper A, Theorem 2 (Non-power-ratio scaling 5/2 contradicts b-automaticity)
- Paper A, Lemma 3 & Theorem 3 Case 1 (Same-level binary sequence `aSame`, dyadic markers `(e, c)`,
  empty dyadic tails on `[3*2^(k-1), 2^(k+1))`, exact toggle invariant `|2*mu(k+1) - 3*mu(k)| <= 1`,
  and 2-adic parity obstruction)
- Paper B, Theorem 4 (Same-level non-regular integer sequence `B`, bounds `0 <= B(n) <= n/2`,
  exact Jacobsthal identity `3 * B(2^k) = 2^k - (-1)^k`, and `B(n) mod 2 = aSame n`)
-/

namespace MetaSeqFormal.Boundaries

/-! ## 1. Paper A, Theorem 2: Non-Power-Ratio Scaling -/

def mSeq : Nat → Nat
  | 0 => 2
  | k + 1 => (3 * mSeq k) / 2

theorem mSeq_ge_two (k : Nat) : 2 ≤ mSeq k := by
  induction k with
  | zero => decide
  | succ r ih =>
    dsimp [mSeq]
    omega

theorem mSeq_succ_gt (k : Nat) : mSeq k < mSeq (k + 1) := by
  have h := mSeq_ge_two k
  dsimp [mSeq]
  omega

theorem mSeq_strictMono {r s : Nat} (hrs : r < s) : mSeq r < mSeq s := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hrk : r = k
    · subst hrk; exact mSeq_succ_gt r
    · exact Nat.lt_trans (ih (by omega)) (mSeq_succ_gt k)

theorem mSeq_not_mod3_two (k : Nat) : mSeq (k + 1) % 3 ≠ 2 := by
  dsimp [mSeq]
  omega

def U_nonpowAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 0
  | _ + 1, 2 => 1
  | fuel + 1, k + 3 =>
    let n := k / 3 + 1
    match k % 3 with
    | 0 => U_nonpowAux fuel (2 * n)
    | 1 => U_nonpowAux fuel (2 * n + 1)
    | _ => 0

def U_nonpow (n : Nat) : Nat := U_nonpowAux (n + 1) n

theorem U_nonpowAux_fuel_eq : ∀ (m f : Nat), m < f → U_nonpowAux f m = U_nonpow m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro f hf
    unfold U_nonpow
    rcases f with _ | f'
    · omega
    · rcases m with _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        have hs1 : U_nonpowAux (f' + 1) (k + 3) =
            let n := k / 3 + 1
            match k % 3 with
            | 0 => U_nonpowAux f' (2 * n)
            | 1 => U_nonpowAux f' (2 * n + 1)
            | _ => 0 := rfl
        have hs2 : U_nonpowAux (k + 3 + 1) (k + 3) =
            let n := k / 3 + 1
            match k % 3 with
            | 0 => U_nonpowAux (k + 3) (2 * n)
            | 1 => U_nonpowAux (k + 3) (2 * n + 1)
            | _ => 0 := rfl
        rw [hs1, hs2]
        rcases hmod with h | h | h <;> simp only [h]
        · have hlt : 2 * (k / 3 + 1) < k + 3 := by omega
          rw [ih _ hlt f' (by omega), ih _ hlt (k + 3) hlt]
        · have hlt : 2 * (k / 3 + 1) + 1 < k + 3 := by omega
          rw [ih _ hlt f' (by omega), ih _ hlt (k + 3) hlt]

private theorem U_nonpow_unfold_step (k : Nat) :
    U_nonpow (k + 3) =
      let n := k / 3 + 1
      match k % 3 with
      | 0 => U_nonpowAux (k + 3) (2 * n)
      | 1 => U_nonpowAux (k + 3) (2 * n + 1)
      | _ => 0 := rfl

theorem U_nonpow_3n (n : Nat) (hn : 1 ≤ n) : U_nonpow (3 * n) = U_nonpow (2 * n) := by
  obtain ⟨k, hk⟩ : ∃ k, 3 * n = k + 3 := ⟨3 * n - 3, by omega⟩
  rw [hk, U_nonpow_unfold_step k]
  have hdiv : k / 3 + 1 = n := by omega
  have hmod : k % 3 = 0 := by omega
  have h3 : k + 3 = 3 * n := by omega
  simp only [hdiv, hmod, h3]
  exact U_nonpowAux_fuel_eq (2 * n) (3 * n) (by omega)

theorem U_nonpow_3n1 (n : Nat) (hn : 1 ≤ n) : U_nonpow (3 * n + 1) = U_nonpow (2 * n + 1) := by
  obtain ⟨k, hk⟩ : ∃ k, 3 * n + 1 = k + 3 := ⟨3 * n - 2, by omega⟩
  rw [hk, U_nonpow_unfold_step k]
  have hdiv : k / 3 + 1 = n := by omega
  have hmod : k % 3 = 1 := by omega
  have h3 : k + 3 = 3 * n + 1 := by omega
  simp only [hdiv, hmod, h3]
  exact U_nonpowAux_fuel_eq (2 * n + 1) (3 * n + 1) (by omega)

theorem U_nonpow_3n2 (n : Nat) (hn : 1 ≤ n) : U_nonpow (3 * n + 2) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, 3 * n + 2 = k + 3 := ⟨3 * n - 1, by omega⟩
  rw [hk, U_nonpow_unfold_step k]
  have hmod : k % 3 = 2 := by omega
  simp only [hmod]

theorem U_nonpow_eq_one_iff (n : Nat) : U_nonpow n = 1 ↔ ∃ k, n = mSeq k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨r, hr⟩; have := mSeq_ge_two r; omega
    · constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨r, hr⟩; have := mSeq_ge_two r; omega
    · constructor
      · intro _; exact ⟨0, rfl⟩
      · intro _; decide
    · let q := (k + 3) / 3
      let rem := (k + 3) % 3
      have hq : 1 ≤ q := by omega
      have hk_decomp : k + 3 = 3 * q + rem := by omega
      have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
      rcases hrem with hr0 | hr1 | hr2
      · have heq : k + 3 = 3 * q := by omega
        rw [heq, U_nonpow_3n q hq, ih (2 * q) (by omega)]
        constructor
        · rintro ⟨r, hr⟩
          refine ⟨r + 1, ?_⟩
          dsimp [mSeq]
          omega
        · rintro ⟨r, hr⟩
          cases r with
          | zero => dsimp [mSeq] at hr; omega
          | succ j =>
            refine ⟨j, ?_⟩
            dsimp [mSeq] at hr
            omega
      · have heq : k + 3 = 3 * q + 1 := by omega
        rw [heq, U_nonpow_3n1 q hq, ih (2 * q + 1) (by omega)]
        constructor
        · rintro ⟨r, hr⟩
          refine ⟨r + 1, ?_⟩
          dsimp [mSeq]
          omega
        · rintro ⟨r, hr⟩
          cases r with
          | zero => dsimp [mSeq] at hr; omega
          | succ j =>
            refine ⟨j, ?_⟩
            dsimp [mSeq] at hr
            omega
      · have heq : k + 3 = 3 * q + 2 := by omega
        rw [heq, U_nonpow_3n2 q hq]
        constructor
        · intro h; omega
        · rintro ⟨r, hr⟩
          cases r with
          | zero => dsimp [mSeq] at hr; omega
          | succ j =>
            have hnm := mSeq_not_mod3_two j
            omega

theorem parity_pow2_mul_ne_pow_odd (u b v p : Nat) (hu : 1 ≤ u) (hp_odd : p % 2 = 1) :
    2 ^ u * b ^ v ≠ p ^ u := by
  have hpow_odd : ∀ k : Nat, p ^ k % 2 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, hp_odd]
  have heven : (2 ^ u * b ^ v) % 2 = 0 := by
    have h2 : 2 ^ u % 2 = 0 := by
      cases u with
      | zero => omega
      | succ k =>
        rw [Nat.pow_succ]
        omega
    rw [Nat.mul_mod, h2, Nat.zero_mul, Nat.zero_mod]
  intro heq
  have hmod := congrArg (· % 2) heq
  rw [heven, hpow_odd u] at hmod
  exact absurd hmod (by decide)

theorem nonpow_scaling_ratio_5_2 (u b v : Nat) (hu : 1 ≤ u) : 2 ^ u * b ^ v ≠ 5 ^ u :=
  parity_pow2_mul_ne_pow_odd u b v 5 hu rfl

theorem nonpow_scaling_ratio_3_2 (u b v : Nat) (hu : 1 ≤ u) : 2 ^ u * b ^ v ≠ 3 ^ u :=
  parity_pow2_mul_ne_pow_odd u b v 3 hu rfl

/-! ## 2. Paper A Lemma 3 & Paper B Lemma 1: Same-Level Binary Sequence `aSame` -/

def aSameAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 0
  | _ + 1, 2 => 1
  | _ + 1, 3 => 0
  | fuel + 1, k + 4 =>
    let n := k / 4 + 1
    match k % 4 with
    | 0 => aSameAux fuel (2 * n)
    | 1 => (aSameAux fuel (4 * n - 1) + aSameAux fuel (2 * n)) % 2
    | 2 => aSameAux fuel (2 * n) * aSameAux fuel (4 * n - 1)
    | _ => aSameAux fuel (4 * n + 1)

def aSame (m : Nat) : Nat := aSameAux (m + 1) m

theorem aSameAux_fuel_eq : ∀ (m f : Nat), m < f → aSameAux f m = aSame m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro f hf
    unfold aSame
    rcases f with _ | f'
    · omega
    · rcases m with _ | _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · rfl
      · have hkmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        have hstep1 : aSameAux (f' + 1) (k + 4) =
            let n := k / 4 + 1
            match k % 4 with
            | 0 => aSameAux f' (2 * n)
            | 1 => (aSameAux f' (4 * n - 1) + aSameAux f' (2 * n)) % 2
            | 2 => aSameAux f' (2 * n) * aSameAux f' (4 * n - 1)
            | _ => aSameAux f' (4 * n + 1) := rfl
        have hstep2 : aSameAux (k + 4 + 1) (k + 4) =
            let n := k / 4 + 1
            match k % 4 with
            | 0 => aSameAux (k + 4) (2 * n)
            | 1 => (aSameAux (k + 4) (4 * n - 1) + aSameAux (k + 4) (2 * n)) % 2
            | 2 => aSameAux (k + 4) (2 * n) * aSameAux (k + 4) (4 * n - 1)
            | _ => aSameAux (k + 4) (4 * n + 1) := rfl
        rw [hstep1, hstep2]
        rcases hkmod with h | h | h | h <;> simp only [h]
        · have hlt : 2 * (k / 4 + 1) < k + 4 := by omega
          rw [ih _ hlt f' (by omega), ih _ hlt (k + 4) hlt]
        · have hlt1 : 4 * (k / 4 + 1) - 1 < k + 4 := by omega
          have hlt2 : 2 * (k / 4 + 1) < k + 4 := by omega
          rw [ih _ hlt1 f' (by omega), ih _ hlt1 (k + 4) hlt1]
          rw [ih _ hlt2 f' (by omega), ih _ hlt2 (k + 4) hlt2]
        · have hlt1 : 2 * (k / 4 + 1) < k + 4 := by omega
          have hlt2 : 4 * (k / 4 + 1) - 1 < k + 4 := by omega
          rw [ih _ hlt1 f' (by omega), ih _ hlt1 (k + 4) hlt1]
          rw [ih _ hlt2 f' (by omega), ih _ hlt2 (k + 4) hlt2]
        · have hlt : 4 * (k / 4 + 1) + 1 < k + 4 := by omega
          rw [ih _ hlt f' (by omega), ih _ hlt (k + 4) hlt]

theorem aSame_lt_two (m : Nat) : aSame m < 2 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · have hkmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      have hsub : aSame (k + 4) =
          let n := k / 4 + 1
          match k % 4 with
          | 0 => aSameAux (k + 4) (2 * n)
          | 1 => (aSameAux (k + 4) (4 * n - 1) + aSameAux (k + 4) (2 * n)) % 2
          | 2 => aSameAux (k + 4) (2 * n) * aSameAux (k + 4) (4 * n - 1)
          | _ => aSameAux (k + 4) (4 * n + 1) := rfl
      rw [hsub]
      rcases hkmod with h | h | h | h <;> simp only [h]
      · have hlt : 2 * (k / 4 + 1) < k + 4 := by omega
        rw [aSameAux_fuel_eq _ _ hlt]
        exact ih _ hlt
      · exact Nat.mod_lt _ (by decide)
      · have hlt1 : 2 * (k / 4 + 1) < k + 4 := by omega
        have hlt2 : 4 * (k / 4 + 1) - 1 < k + 4 := by omega
        rw [aSameAux_fuel_eq _ _ hlt1, aSameAux_fuel_eq _ _ hlt2]
        have ha := ih _ hlt1
        have hb := ih _ hlt2
        by_cases ha0 : aSame (2 * (k / 4 + 1)) = 0
        · simp [ha0]
        · have ha1 : aSame (2 * (k / 4 + 1)) = 1 := by omega
          simp [ha1, hb]
      · have hlt : 4 * (k / 4 + 1) + 1 < k + 4 := by omega
        rw [aSameAux_fuel_eq _ _ hlt]
        exact ih _ hlt

private theorem aSame_unfold_step (k : Nat) :
    aSame (k + 4) =
      let n := k / 4 + 1
      match k % 4 with
      | 0 => aSameAux (k + 4) (2 * n)
      | 1 => (aSameAux (k + 4) (4 * n - 1) + aSameAux (k + 4) (2 * n)) % 2
      | 2 => aSameAux (k + 4) (2 * n) * aSameAux (k + 4) (4 * n - 1)
      | _ => aSameAux (k + 4) (4 * n + 1) := rfl

theorem aSame_4n (n : Nat) (hn : 1 ≤ n) : aSame (4 * n) = aSame (2 * n) := by
  obtain ⟨k, hk⟩ : ∃ k, 4 * n = k + 4 := ⟨4 * n - 4, by omega⟩
  rw [hk, aSame_unfold_step k]
  have hdiv : k / 4 + 1 = n := by omega
  have hmod : k % 4 = 0 := by omega
  have h4 : k + 4 = 4 * n := by omega
  simp only [hdiv, hmod, h4]
  exact aSameAux_fuel_eq (2 * n) (4 * n) (by omega)

theorem aSame_4n1 (n : Nat) (hn : 1 ≤ n) :
    aSame (4 * n + 1) = (aSame (4 * n - 1) + aSame (2 * n)) % 2 := by
  obtain ⟨k, hk⟩ : ∃ k, 4 * n + 1 = k + 4 := ⟨4 * n - 3, by omega⟩
  rw [hk, aSame_unfold_step k]
  have hdiv : k / 4 + 1 = n := by omega
  have hmod : k % 4 = 1 := by omega
  have h4 : k + 4 = 4 * n + 1 := by omega
  simp only [hdiv, hmod, h4]
  rw [aSameAux_fuel_eq (4 * n - 1) (4 * n + 1) (by omega)]
  rw [aSameAux_fuel_eq (2 * n) (4 * n + 1) (by omega)]

theorem aSame_4n2 (n : Nat) (hn : 1 ≤ n) :
    aSame (4 * n + 2) = aSame (2 * n) * aSame (4 * n - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, 4 * n + 2 = k + 4 := ⟨4 * n - 2, by omega⟩
  rw [hk, aSame_unfold_step k]
  have hdiv : k / 4 + 1 = n := by omega
  have hmod : k % 4 = 2 := by omega
  have h4 : k + 4 = 4 * n + 2 := by omega
  simp only [hdiv, hmod, h4]
  rw [aSameAux_fuel_eq (2 * n) (4 * n + 2) (by omega)]
  rw [aSameAux_fuel_eq (4 * n - 1) (4 * n + 2) (by omega)]

theorem aSame_4n3 (n : Nat) (hn : 1 ≤ n) : aSame (4 * n + 3) = aSame (4 * n + 1) := by
  obtain ⟨k, hk⟩ : ∃ k, 4 * n + 3 = k + 4 := ⟨4 * n - 1, by omega⟩
  rw [hk, aSame_unfold_step k]
  have hdiv : k / 4 + 1 = n := by omega
  have hmod : k % 4 = 3 := by omega
  have h4 : k + 4 = 4 * n + 3 := by omega
  simp only [hdiv, hmod, h4]
  exact aSameAux_fuel_eq (4 * n + 1) (4 * n + 3) (by omega)

def eStream (m : Nat) : Nat := aSame (2 * m)
def cStream (n : Nat) : Nat := aSame (4 * n + 3)

theorem eStream_zero : eStream 0 = 0 := rfl
theorem eStream_one : eStream 1 = 1 := rfl
theorem cStream_zero : cStream 0 = 0 := rfl

theorem cStream_eq_4n1 (n : Nat) (hn : 1 ≤ n) : cStream n = aSame (4 * n + 1) :=
  aSame_4n3 n hn

theorem eStream_even (n : Nat) (hn : 1 ≤ n) : eStream (2 * n) = eStream n := by
  unfold eStream
  have h : 2 * (2 * n) = 4 * n := by omega
  rw [h, aSame_4n n hn]

theorem cStream_step (n : Nat) (hn : 1 ≤ n) :
    cStream n = (cStream (n - 1) + eStream n) % 2 := by
  rw [cStream_eq_4n1 n hn, aSame_4n1 n hn]
  unfold cStream eStream
  have h : 4 * (n - 1) + 3 = 4 * n - 1 := by omega
  rw [h]

theorem eStream_odd (n : Nat) (hn : 1 ≤ n) :
    eStream (2 * n + 1) = eStream n * cStream (n - 1) := by
  unfold eStream cStream
  have h1 : 2 * (2 * n + 1) = 4 * n + 2 := by omega
  have h2 : 4 * (n - 1) + 3 = 4 * n - 1 := by omega
  rw [h1, aSame_4n2 n hn, h2]

theorem eStream_pow2 (k : Nat) : eStream (2 ^ k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [Nat.pow_succ, Nat.mul_comm, eStream_even (2 ^ k) hge, ih]

theorem eStream_tail_zero (k : Nat) (hk : 2 ≤ k) (m : Nat)
    (hlo : 3 * 2 ^ (k - 1) ≤ m) (hhi : m < 2 ^ (k + 1)) : eStream m = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k + 1 = 2
    · have hk1 : k = 1 := by omega
      rw [hk1] at hlo hhi
      have hm : m = 6 ∨ m = 7 := by omega
      rcases hm with rfl | rfl <;> decide
    · have hk_ge : 2 ≤ k := by omega
      have hksub : k + 1 - 1 = k := by omega
      rw [hksub] at hlo
      have hkpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        rw [Nat.pow_succ, Nat.mul_comm]
        rfl
      have hdiv_ge1 : 1 ≤ m / 2 := by
        have hp : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
        rw [hkpow] at hlo
        omega
      have hlo_half : 3 * 2 ^ (k - 1) ≤ m / 2 := by
        rw [hkpow] at hlo
        omega
      have hhi_half : m / 2 < 2 ^ (k + 1) := by
        have hk2p : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hk2p] at hhi
        omega
      have hzero_half := ih hk_ge (m / 2) hlo_half hhi_half
      by_cases hmpar : m % 2 = 0
      · have hm2 : m = 2 * (m / 2) := by omega
        rw [hm2, eStream_even (m / 2) hdiv_ge1, hzero_half]
      · have hm2 : m = 2 * (m / 2) + 1 := by omega
        rw [hm2, eStream_odd (m / 2) hdiv_ge1, hzero_half, Nat.zero_mul]

/-! ### Marker Toggle Identity, Recurrence Bound `|2*mu(k+1) - 3*mu(k)| <= 1`, & 2-Adic Obstruction -/

def muCount (k : Nat) : Nat :=
  (List.range (2 ^ k)).foldl (fun acc j => acc + eStream (2 ^ k + j)) 0

private theorem eStream_lt_two (m : Nat) : eStream m < 2 := aSame_lt_two (2 * m)
private theorem cStream_lt_two (n : Nat) : cStream n < 2 := aSame_lt_two (4 * n + 3)

private theorem eStream_pair_sum (n : Nat) (hn : 1 ≤ n) :
    eStream (2 * n) + eStream (2 * n + 1) =
    if eStream n = 1 then 1 + cStream (n - 1) else 0 := by
  rw [eStream_even n hn, eStream_odd n hn]
  have he := eStream_lt_two n
  have hcas : eStream n = 0 ∨ eStream n = 1 := by omega
  rcases hcas with h0 | h1
  · simp [h0]
  · simp [h1]

private def toggleFold (base len : Nat) : Nat × Nat :=
  (List.range len).foldl (fun (st : Nat × Nat) j =>
    let n := base + j
    (st.1 + eStream n, st.2 + (eStream (2 * n) + eStream (2 * n + 1)))) (0, 0)

private theorem ofNat_add_def (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem ofNat_2_mul (x : Nat) : Int.ofNat (2 * x) = 2 * Int.ofNat x := by
  have h2x : 2 * x = x + x := by omega
  rw [h2x, ofNat_add_def]
  omega

private theorem ofNat_4_mul (x : Nat) : Int.ofNat (4 * x) = 4 * Int.ofNat x := by
  have h4x : 4 * x = x + x + x + x := by omega
  rw [h4x, ofNat_add_def, ofNat_add_def, ofNat_add_def]
  omega

private theorem toggleFold_invariant (base : Nat) (hbase : 1 ≤ base) (len : Nat) :
    let st := toggleFold base len
    cStream (base + len - 1) = (cStream (base - 1) + st.1) % 2 ∧
    Int.ofNat (2 * st.2) - 3 * Int.ofNat st.1 =
      if cStream (base - 1) = 0 then -(Int.ofNat (st.1 % 2)) else Int.ofNat (st.1 % 2) := by
  induction len with
  | zero =>
    dsimp [toggleFold]
    have hc : cStream (base - 1) < 2 := cStream_lt_two (base - 1)
    have hcmod : cStream (base - 1) = cStream (base - 1) % 2 := by omega
    refine ⟨hcmod, ?_⟩
    split <;> rfl
  | succ k ih =>
    rcases ih with ⟨ihc, ihbal⟩
    have hstep : toggleFold base (k + 1) =
        ((toggleFold base k).1 + eStream (base + k),
         (toggleFold base k).2 + (eStream (2 * (base + k)) + eStream (2 * (base + k) + 1))) := by
      unfold toggleFold
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep]
    dsimp only at ihc ihbal ⊢
    let n := base + k
    have hn1 : 1 ≤ n := by omega
    have hprev_c : cStream (n - 1) = (cStream (base - 1) + (toggleFold base k).1) % 2 := by
      have hidx : n - 1 = base + k - 1 := by omega
      rw [hidx]; exact ihc
    have hnext_c : cStream (base + (k + 1) - 1) = cStream n := by
      rw [show base + (k + 1) - 1 = base + k from by omega]
    rw [hnext_c, cStream_step n hn1, hprev_c]
    have hc0 : cStream (base - 1) < 2 := cStream_lt_two (base - 1)
    have he := eStream_lt_two n
    have hp := eStream_pair_sum n hn1
    constructor
    · rw [Nat.mod_add_mod, Nat.add_assoc]
    · rw [hp]
      have hcas : eStream n = 0 ∨ eStream n = 1 := by omega
      rcases hcas with he0 | he1
      · change Int.ofNat (2 * ((toggleFold base k).2 + (if eStream n = 1 then 1 + cStream (n - 1) else 0))) -
            3 * Int.ofNat ((toggleFold base k).1 + eStream n) =
          if cStream (base - 1) = 0 then -Int.ofNat (((toggleFold base k).1 + eStream n) % 2)
          else Int.ofNat (((toggleFold base k).1 + eStream n) % 2)
        simp only [he0, Nat.zero_ne_one, ↓reduceIte, Nat.add_zero]
        exact ihbal
      · change Int.ofNat (2 * ((toggleFold base k).2 + (if eStream n = 1 then 1 + cStream (n - 1) else 0))) -
            3 * Int.ofNat ((toggleFold base k).1 + eStream n) =
          if cStream (base - 1) = 0 then -Int.ofNat (((toggleFold base k).1 + eStream n) % 2)
          else Int.ofNat (((toggleFold base k).1 + eStream n) % 2)
        simp only [he1, ↓reduceIte]
        have heq1 : Int.ofNat (2 * ((toggleFold base k).2 + (1 + cStream (n - 1)))) -
            3 * Int.ofNat ((toggleFold base k).1 + 1) =
            (Int.ofNat (2 * (toggleFold base k).2) - 3 * Int.ofNat (toggleFold base k).1) +
            2 * Int.ofNat (cStream (n - 1)) - 1 := by
          rw [ofNat_2_mul, ofNat_2_mul, ofNat_add_def, ofNat_add_def, ofNat_add_def]
          have h1 : Int.ofNat 1 = 1 := rfl
          rw [h1]
          omega
        rw [heq1, ihbal, hprev_c]
        by_cases hcb : cStream (base - 1) = 0 <;> by_cases hpar : (toggleFold base k).1 % 2 = 0
        · have hm1 : ((toggleFold base k).1 + 1) % 2 = 1 := by omega
          simp [hcb, hpar, hm1]
        · have hm1 : (cStream (base - 1) + (toggleFold base k).1) % 2 = 1 := by omega
          have hm0 : ((toggleFold base k).1 + 1) % 2 = 0 := by omega
          simp [hcb, hm0]
          omega
        · have hcb1 : cStream (base - 1) = 1 := by omega
          have hm1 : (cStream (base - 1) + (toggleFold base k).1) % 2 = 1 := by omega
          have hm1b : ((toggleFold base k).1 + 1) % 2 = 1 := by omega
          simp [hcb1, hpar, hm1b]
          omega
        · have hcb1 : cStream (base - 1) = 1 := by omega
          have hm0 : (cStream (base - 1) + (toggleFold base k).1) % 2 = 0 := by omega
          have hm0b : ((toggleFold base k).1 + 1) % 2 = 0 := by omega
          simp [hcb1, hm0b]
          omega

private theorem sum_pair_eq_doubled (base len : Nat) :
    (List.range len).foldl (fun acc j => acc + (eStream (2 * (base + j)) + eStream (2 * (base + j) + 1))) 0 =
    (List.range (2 * len)).foldl (fun acc i => acc + eStream (2 * base + i)) 0 := by
  induction len with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    rw [h2, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 : 2 * base + 2 * k = 2 * (base + k) := by omega
    have h3 : 2 * base + (2 * k + 1) = 2 * (base + k) + 1 := by omega
    rw [h1, h3]
    omega

private theorem toggleFold_fst_snd (base len : Nat) :
    (toggleFold base len).1 = (List.range len).foldl (fun acc j => acc + eStream (base + j)) 0 ∧
    (toggleFold base len).2 = (List.range len).foldl (fun acc j => acc + (eStream (2 * (base + j)) + eStream (2 * (base + j) + 1))) 0 := by
  have hgen : ∀ (n : Nat),
      (toggleFold base n).1 = (List.range n).foldl (fun acc j => acc + eStream (base + j)) 0 ∧
      (toggleFold base n).2 = (List.range n).foldl (fun acc j => acc + (eStream (2 * (base + j)) + eStream (2 * (base + j) + 1))) 0 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have ht1 : (toggleFold base (k + 1)).1 = (toggleFold base k).1 + eStream (base + k) := by
        unfold toggleFold
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ht2 : (toggleFold base (k + 1)).2 =
          (toggleFold base k).2 + (eStream (2 * (base + k)) + eStream (2 * (base + k) + 1)) := by
        unfold toggleFold
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih with ⟨h1, h2⟩
      constructor
      · rw [ht1, h1, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      · rw [ht2, h2, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact hgen len

theorem muCount_recurrence_bound (k : Nat) :
    let d := 2 * (muCount (k + 1) : Int) - 3 * (muCount k : Int)
    (-1 : Int) ≤ d ∧ d ≤ 1 := by
  have hge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hinv := (toggleFold_invariant (2 ^ k) hge (2 ^ k)).2
  have hfs := toggleFold_fst_snd (2 ^ k) (2 ^ k)
  have hmu0 : (toggleFold (2 ^ k) (2 ^ k)).1 = muCount k := hfs.1
  have hmu1 : (toggleFold (2 ^ k) (2 ^ k)).2 = muCount (k + 1) := by
    rw [hfs.2, sum_pair_eq_doubled (2 ^ k) (2 ^ k)]
    unfold muCount
    have hp : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]
  rw [hmu0, hmu1, ofNat_2_mul] at hinv
  change 2 * (muCount (k + 1) : Int) - 3 * (muCount k : Int) =
      if cStream (2 ^ k - 1) = 0 then -((muCount k % 2 : Nat) : Int) else ((muCount k % 2 : Nat) : Int) at hinv
  dsimp only
  rw [hinv]
  have hm : muCount k % 2 < 2 := Nat.mod_lt _ (by decide)
  split <;> omega

/-- Paper A Theorem 3 (2-adic parity obstruction): `D(2/3) = 0` for any monic integer-coefficient
    denominator polynomial `D(x) = 1 + q_1 x + ... + q_d x^d` forces `3^d = -2 * S`, impossible in Z. -/
theorem two_adic_annihilator_impossible (d : Nat) (S : Int) : (3 : Int) ^ d ≠ -2 * S := by
  have hodd : (3 : Int) ^ d % 2 = 1 := by
    induction d with
    | zero => decide
    | succ k ih =>
      rw [Int.pow_succ]
      omega
  intro h
  have hm := congrArg (· % 2) h
  rw [hodd] at hm
  omega

/-! ## 3. Paper B, Theorem 4: Same-Level Non-Regular Sequence `B(n)` Over N -/

def BSameAux : Nat → Nat → Int
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 0
  | _ + 1, 2 => 1
  | _ + 1, 3 => 0
  | fuel + 1, k + 4 =>
    let n := k / 4 + 1
    match k % 4 with
    | 0 => BSameAux fuel (2 * n) + 2 * BSameAux fuel n
    | 1 => BSameAux fuel (2 * n) + BSameAux fuel (4 * n - 1) % 2
    | 2 =>
      let r41 := BSameAux fuel (4 * n + 1)
      let idx := 4 * n + 1 - Int.toNat (BSameAux fuel (2 * n) % 2)
      r41 + BSameAux fuel idx - 2 * BSameAux fuel (2 * n)
    | _ => BSameAux fuel (4 * n + 1) + 2 * BSameAux fuel n

def BSame (m : Nat) : Int := BSameAux (m + 1) m

theorem BSameAux_fuel_eq : ∀ (m f : Nat), m < f → BSameAux f m = BSame m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro f hf
    unfold BSame
    rcases f with _ | f'
    · omega
    · rcases m with _ | _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · rfl
      · have hkmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        have hstep1 : BSameAux (f' + 1) (k + 4) =
            let n := k / 4 + 1
            match k % 4 with
            | 0 => BSameAux f' (2 * n) + 2 * BSameAux f' n
            | 1 => BSameAux f' (2 * n) + BSameAux f' (4 * n - 1) % 2
            | 2 =>
              let r41 := BSameAux f' (4 * n + 1)
              let idx := 4 * n + 1 - Int.toNat (BSameAux f' (2 * n) % 2)
              r41 + BSameAux f' idx - 2 * BSameAux f' (2 * n)
            | _ => BSameAux f' (4 * n + 1) + 2 * BSameAux f' n := rfl
        have hstep2 : BSameAux (k + 4 + 1) (k + 4) =
            let n := k / 4 + 1
            match k % 4 with
            | 0 => BSameAux (k + 4) (2 * n) + 2 * BSameAux (k + 4) n
            | 1 => BSameAux (k + 4) (2 * n) + BSameAux (k + 4) (4 * n - 1) % 2
            | 2 =>
              let r41 := BSameAux (k + 4) (4 * n + 1)
              let idx := 4 * n + 1 - Int.toNat (BSameAux (k + 4) (2 * n) % 2)
              r41 + BSameAux (k + 4) idx - 2 * BSameAux (k + 4) (2 * n)
            | _ => BSameAux (k + 4) (4 * n + 1) + 2 * BSameAux (k + 4) n := rfl
        rw [hstep1, hstep2]
        rcases hkmod with h | h | h | h <;> simp only [h]
        · have h1 : 2 * (k / 4 + 1) < k + 4 := by omega
          have h2 : k / 4 + 1 < k + 4 := by omega
          rw [ih _ h1 f' (by omega), ih _ h1 (k + 4) h1]
          rw [ih _ h2 f' (by omega), ih _ h2 (k + 4) h2]
        · have h1 : 2 * (k / 4 + 1) < k + 4 := by omega
          have h2 : 4 * (k / 4 + 1) - 1 < k + 4 := by omega
          rw [ih _ h1 f' (by omega), ih _ h1 (k + 4) h1]
          rw [ih _ h2 f' (by omega), ih _ h2 (k + 4) h2]
        · have h1 : 4 * (k / 4 + 1) + 1 < k + 4 := by omega
          have h2 : 2 * (k / 4 + 1) < k + 4 := by omega
          have heq2 : BSameAux f' (2 * (k / 4 + 1)) = BSameAux (k + 4) (2 * (k / 4 + 1)) := by
            rw [ih _ h2 f' (by omega), ih _ h2 (k + 4) h2]
          rw [heq2]
          have hidx : 4 * (k / 4 + 1) + 1 - Int.toNat (BSameAux (k + 4) (2 * (k / 4 + 1)) % 2) < k + 4 := by omega
          rw [ih _ h1 f' (by omega), ih _ h1 (k + 4) h1]
          rw [ih _ hidx f' (by omega), ih _ hidx (k + 4) hidx]
        · have h1 : 4 * (k / 4 + 1) + 1 < k + 4 := by omega
          have h2 : k / 4 + 1 < k + 4 := by omega
          rw [ih _ h1 f' (by omega), ih _ h1 (k + 4) h1]
          rw [ih _ h2 f' (by omega), ih _ h2 (k + 4) h2]

private theorem BSame_unfold_step (k : Nat) :
    BSame (k + 4) =
      let n := k / 4 + 1
      match k % 4 with
      | 0 => BSameAux (k + 4) (2 * n) + 2 * BSameAux (k + 4) n
      | 1 => BSameAux (k + 4) (2 * n) + BSameAux (k + 4) (4 * n - 1) % 2
      | 2 =>
        let r41 := BSameAux (k + 4) (4 * n + 1)
        let idx := 4 * n + 1 - Int.toNat (BSameAux (k + 4) (2 * n) % 2)
        r41 + BSameAux (k + 4) idx - 2 * BSameAux (k + 4) (2 * n)
      | _ => BSameAux (k + 4) (4 * n + 1) + 2 * BSameAux (k + 4) n := rfl

theorem BSame_4n (n : Nat) (hn : 1 ≤ n) : BSame (4 * n) = BSame (2 * n) + 2 * BSame n := by
  obtain ⟨k, hk⟩ : ∃ k, 4 * n = k + 4 := ⟨4 * n - 4, by omega⟩
  rw [hk, BSame_unfold_step k]
  have hdiv : k / 4 + 1 = n := by omega
  have hmod : k % 4 = 0 := by omega
  have h4 : k + 4 = 4 * n := by omega
  simp only [hdiv, hmod, h4]
  rw [BSameAux_fuel_eq (2 * n) (4 * n) (by omega), BSameAux_fuel_eq n (4 * n) (by omega)]

theorem BSame_4n1 (n : Nat) (hn : 1 ≤ n) : BSame (4 * n + 1) = BSame (2 * n) + BSame (4 * n - 1) % 2 := by
  obtain ⟨k, hk⟩ : ∃ k, 4 * n + 1 = k + 4 := ⟨4 * n - 3, by omega⟩
  rw [hk, BSame_unfold_step k]
  have hdiv : k / 4 + 1 = n := by omega
  have hmod : k % 4 = 1 := by omega
  have h4 : k + 4 = 4 * n + 1 := by omega
  simp only [hdiv, hmod, h4]
  rw [BSameAux_fuel_eq (2 * n) (4 * n + 1) (by omega), BSameAux_fuel_eq (4 * n - 1) (4 * n + 1) (by omega)]

theorem BSame_4n2 (n : Nat) (hn : 1 ≤ n) :
    BSame (4 * n + 2) =
    BSame (4 * n + 1) + BSame (4 * n + 1 - Int.toNat (BSame (2 * n) % 2)) - 2 * BSame (2 * n) := by
  obtain ⟨k, hk⟩ : ∃ k, 4 * n + 2 = k + 4 := ⟨4 * n - 2, by omega⟩
  rw [hk, BSame_unfold_step k]
  have hdiv : k / 4 + 1 = n := by omega
  have hmod : k % 4 = 2 := by omega
  have h4 : k + 4 = 4 * n + 2 := by omega
  simp only [hdiv, hmod, h4]
  have heq2n := BSameAux_fuel_eq (2 * n) (4 * n + 2) (by omega)
  have heq41 := BSameAux_fuel_eq (4 * n + 1) (4 * n + 2) (by omega)
  rw [heq2n, heq41]
  have hidx : 4 * n + 1 - Int.toNat (BSame (2 * n) % 2) < 4 * n + 2 := by omega
  rw [BSameAux_fuel_eq _ (4 * n + 2) hidx]

theorem BSame_4n3 (n : Nat) (hn : 1 ≤ n) : BSame (4 * n + 3) = BSame (4 * n + 1) + 2 * BSame n := by
  obtain ⟨k, hk⟩ : ∃ k, 4 * n + 3 = k + 4 := ⟨4 * n - 1, by omega⟩
  rw [hk, BSame_unfold_step k]
  have hdiv : k / 4 + 1 = n := by omega
  have hmod : k % 4 = 3 := by omega
  have h4 : k + 4 = 4 * n + 3 := by omega
  simp only [hdiv, hmod, h4]
  rw [BSameAux_fuel_eq (4 * n + 1) (4 * n + 3) (by omega), BSameAux_fuel_eq n (4 * n + 3) (by omega)]

theorem BSame_bounds (m : Nat) : 0 ≤ BSame m ∧ 2 * BSame m ≤ Int.ofNat m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · let n := k / 4 + 1
      have hn : 1 ≤ n := by omega
      have hBn := ih n (by omega)
      have hB2n := ih (2 * n) (by omega)
      have hc2n : Int.ofNat (2 * n) = 2 * Int.ofNat n := ofNat_2_mul n
      have hc4n : Int.ofNat (4 * n) = 4 * Int.ofNat n := ofNat_4_mul n
      have hc4n1 : Int.ofNat (4 * n + 1) = 4 * Int.ofNat n + 1 := by
        rw [ofNat_add_def, hc4n]; rfl
      have hc4n2 : Int.ofNat (4 * n + 2) = 4 * Int.ofNat n + 2 := by
        rw [ofNat_add_def, hc4n]; rfl
      have hc4n3 : Int.ofNat (4 * n + 3) = 4 * Int.ofNat n + 3 := by
        rw [ofNat_add_def, hc4n]; rfl
      have hcge : (1 : Int) ≤ Int.ofNat n := Int.ofNat_le.mpr hn
      have hj : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hj with hj | hj | hj | hj
      · have hm : k + 4 = 4 * n := by omega
        rw [hm, BSame_4n n hn]
        omega
      · have hm : k + 4 = 4 * n + 1 := by omega
        rw [hm, BSame_4n1 n hn]
        omega
      · have hm : k + 4 = 4 * n + 2 := by omega
        rw [hm, BSame_4n2 n hn]
        by_cases hu : BSame (2 * n) % 2 = 0
        · rw [hu]
          simp only [Int.toNat_zero, Nat.sub_zero]
          rw [BSame_4n1 n hn]
          omega
        · have hu1 : BSame (2 * n) % 2 = 1 := by omega
          rw [hu1]
          rw [show Int.toNat 1 = 1 from rfl, show 4 * n + 1 - 1 = 4 * n from by omega,
            BSame_4n1 n hn, BSame_4n n hn]
          omega
      · have hm : k + 4 = 4 * n + 3 := by omega
        rw [hm, BSame_4n3 n hn, BSame_4n1 n hn]
        omega

theorem BSame_pow2 (k : Nat) (hk : 1 ≤ k) :
    3 * BSame (2 ^ k) = (2 : Int) ^ k - (-1 : Int) ^ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1; decide
    · by_cases hk2 : k = 2
      · subst hk2; decide
      · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
        have hstep1 := ih (r + 1) (by omega) (by omega)
        have hstep2 := ih r (by omega) (by omega)
        have hk_eq : 2 ^ (r + 2) = 4 * 2 ^ r := by
          rw [Nat.pow_add]; omega
        have hge2 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
        have h2mul : 2 * 2 ^ r = 2 ^ (r + 1) := by
          rw [Nat.pow_succ]; omega
        rw [hk_eq, BSame_4n (2 ^ r) hge2, h2mul]
        have hpow2k1 : (2 : Int) ^ (r + 1) = 2 * (2 : Int) ^ r := by
          rw [Int.pow_succ]; omega
        have hpow2k : (2 : Int) ^ (r + 2) = 4 * (2 : Int) ^ r := by
          rw [Int.pow_add]; omega
        have hm1k1 : (-1 : Int) ^ (r + 1) = - ((-1 : Int) ^ r) := by
          rw [Int.pow_succ]; omega
        have hm1k : (-1 : Int) ^ (r + 2) = (-1 : Int) ^ r := by
          rw [Int.pow_add]; omega
        rw [hpow2k1, hm1k1] at hstep1
        rw [hpow2k, hm1k]
        omega

theorem BSame_mod2 (m : Nat) : BSame m % 2 = Int.ofNat (aSame m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · let n := k / 4 + 1
      have hn : 1 ≤ n := by omega
      have ih2n := ih (2 * n) (by omega)
      have ih4m1 := ih (4 * n - 1) (by omega)
      have ha2n := aSame_lt_two (2 * n)
      have ha4m1 := aSame_lt_two (4 * n - 1)
      have hcge : (1 : Int) ≤ Int.ofNat n := Int.ofNat_le.mpr hn
      have hj : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hj with hj | hj | hj | hj
      · have hm : k + 4 = 4 * n := by omega
        rw [hm, BSame_4n n hn, aSame_4n n hn]
        omega
      · have hm : k + 4 = 4 * n + 1 := by omega
        rw [hm, BSame_4n1 n hn, aSame_4n1 n hn]
        have hcas1 : aSame (2 * n) = 0 ∨ aSame (2 * n) = 1 := by omega
        have hcas2 : aSame (4 * n - 1) = 0 ∨ aSame (4 * n - 1) = 1 := by omega
        rcases hcas1 with h1 | h1 <;> rcases hcas2 with h2 | h2 <;>
          simp [h1, h2] at ih2n ih4m1 ⊢ <;> omega
      · have hm : k + 4 = 4 * n + 2 := by omega
        rw [hm, BSame_4n2 n hn, aSame_4n2 n hn, ih2n]
        have hcas1 : aSame (2 * n) = 0 ∨ aSame (2 * n) = 1 := by omega
        rcases hcas1 with hu0 | hu1
        · rw [hu0]
          have ht0 : Int.toNat (Int.ofNat 0) = 0 := rfl
          have hz0 : Int.ofNat (0 * aSame (4 * n - 1)) = 0 := by simp [Nat.zero_mul]
          rw [ht0, Nat.sub_zero, BSame_4n1 n hn, hz0]
          omega
        · rw [hu1]
          have ht1 : Int.toNat (Int.ofNat 1) = 1 := rfl
          rw [ht1, show 4 * n + 1 - 1 = 4 * n from by omega, BSame_4n1 n hn, BSame_4n n hn]
          have hcas2 : aSame (4 * n - 1) = 0 ∨ aSame (4 * n - 1) = 1 := by omega
          rcases hcas2 with h2 | h2 <;> simp [h2] at ih4m1 ⊢ <;> omega
      · have hm : k + 4 = 4 * n + 3 := by omega
        rw [hm, BSame_4n3 n hn, BSame_4n1 n hn, aSame_4n3 n hn, aSame_4n1 n hn]
        have hcas1 : aSame (2 * n) = 0 ∨ aSame (2 * n) = 1 := by omega
        have hcas2 : aSame (4 * n - 1) = 0 ∨ aSame (4 * n - 1) = 1 := by omega
        rcases hcas1 with h1 | h1 <;> rcases hcas2 with h2 | h2 <;>
          simp [h1, h2] at ih2n ih4m1 ⊢ <;> omega

end MetaSeqFormal.Boundaries

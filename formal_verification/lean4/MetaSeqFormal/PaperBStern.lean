import MetaSeqFormal.Basic
import MetaSeqFormal.PolytopeCerts

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

/-!
Formalization of Stern & Exact Algebraic JSR Theorems from Paper B:
- Lemma 2 (Prefix freezing formula for `a_m` across all moduli `m ≥ 2`)
- Lemma 3 & Theorem 5 (Hankel annihilation functional `Ω_w` three regimes & triangular elimination lower bound)
- Theorem 6 (`w_3` rank-3 linear representation `(A0, A1)`, rescaled norm `≤ 3`, sharp attainment `w_3(2^k-1) = 3^{k-1}`)
- Lemma 4, Theorem 7 (`b_2`, `Q(√17)`, 64 inclusions), & Theorem 8 (`a_V1`, `Q(√577)`, 160 inclusions):
  pure Lean 4 kernel `decide` certification (zero `native_decide`, zero floating point).
-/

namespace MetaSeqFormal.PaperBStern

open MetaSeqFormal
open MetaSeqFormal.PolytopeCerts

/-! ## 1. Paper B, Lemma 2: Stern Prefix Freezing (∀ m ≥ 2) -/

def sternAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, k + 2 =>
    let n := (k + 2) / 2
    if (k + 2) % 2 = 0 then sternAux fuel n
    else sternAux fuel n + sternAux fuel (n + 1)

def stern (n : Nat) : Nat := sternAux (n + 1) n

theorem sternAux_fuel_eq : ∀ (n f : Nat), n < f → sternAux f n = stern n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf
    unfold stern
    rcases f with _ | f'
    · omega
    · rcases n with _ | _ | k
      · rfl
      · rfl
      · have hs1 : sternAux (f' + 1) (k + 2) =
            let m := (k + 2) / 2
            if (k + 2) % 2 = 0 then sternAux f' m else sternAux f' m + sternAux f' (m + 1) := rfl
        have hs2 : sternAux (k + 2 + 1) (k + 2) =
            let m := (k + 2) / 2
            if (k + 2) % 2 = 0 then sternAux (k + 2) m else sternAux (k + 2) m + sternAux (k + 2) (m + 1) := rfl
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

private theorem stern_unfold_step (k : Nat) :
    stern (k + 2) =
      let n := (k + 2) / 2
      if (k + 2) % 2 = 0 then sternAux (k + 2) n
      else sternAux (k + 2) n + sternAux (k + 2) (n + 1) := rfl

theorem stern_even (n : Nat) (hn : 1 ≤ n) : stern (2 * n) = stern n := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 2 := ⟨2 * n - 2, by omega⟩
  rw [hk, stern_unfold_step k]
  have hk2 : k + 2 = 2 * n := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  have hmod : (2 * n) % 2 = 0 := by omega
  rw [hk2]
  simp only [hmod, ↓reduceIte, hdiv]
  exact sternAux_fuel_eq n (2 * n) (by omega)

theorem stern_odd (n : Nat) (hn : 1 ≤ n) : stern (2 * n + 1) = stern n + stern (n + 1) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * n + 1 = k + 2 := ⟨2 * n - 1, by omega⟩
  rw [hk, stern_unfold_step k]
  have hk2 : k + 2 = 2 * n + 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  rw [hk2]
  simp only [hmod, ↓reduceIte, hdiv]
  rw [sternAux_fuel_eq n (2 * n + 1) (by omega), sternAux_fuel_eq (n + 1) (2 * n + 1) (by omega)]

theorem stern_pow2 (k : Nat) : stern (2 ^ k) = 1 := by
  induction k with
  | zero => decide
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [Nat.pow_succ, Nat.mul_comm, stern_even (2 ^ r) hpos, ih]

def sternModIndAux (m : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, k + 2 =>
    let n := (k + 2) / 2
    if (k + 2) % 2 = 0 then sternModIndAux m fuel n
    else
      let v := sternModIndAux m fuel n
      let d := if v % m = 0 then 0 else 1
      v + sternModIndAux m fuel (n + d)

def sternModInd (m n : Nat) : Nat := sternModIndAux m (n + 1) n

theorem sternModIndAux_fuel_eq (m : Nat) :
    ∀ (n f : Nat), n < f → sternModIndAux m f n = sternModInd m n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf
    unfold sternModInd
    rcases f with _ | f'
    · omega
    · rcases n with _ | _ | k
      · rfl
      · rfl
      · have hs1 : sternModIndAux m (f' + 1) (k + 2) =
            let r := (k + 2) / 2
            if (k + 2) % 2 = 0 then sternModIndAux m f' r
            else
              let v := sternModIndAux m f' r
              v + sternModIndAux m f' (r + if v % m = 0 then 0 else 1) := rfl
        have hs2 : sternModIndAux m (k + 2 + 1) (k + 2) =
            let r := (k + 2) / 2
            if (k + 2) % 2 = 0 then sternModIndAux m (k + 2) r
            else
              let v := sternModIndAux m (k + 2) r
              v + sternModIndAux m (k + 2) (r + if v % m = 0 then 0 else 1) := rfl
        rw [hs1, hs2]
        by_cases hp : (k + 2) % 2 = 0
        · simp only [hp, ↓reduceIte]
          have hlt : (k + 2) / 2 < k + 2 := by omega
          rw [ih _ hlt f' (by omega), ih _ hlt (k + 2) hlt]
        · simp only [hp, ↓reduceIte]
          have hlt1 : (k + 2) / 2 < k + 2 := by omega
          have hv : sternModIndAux m f' ((k + 2) / 2) = sternModIndAux m (k + 2) ((k + 2) / 2) := by
            rw [ih _ hlt1 f' (by omega), ih _ hlt1 (k + 2) hlt1]
          rw [hv]
          have hlt2 : (k + 2) / 2 + (if sternModIndAux m (k + 2) ((k + 2) / 2) % m = 0 then 0 else 1) < k + 2 := by
            split <;> omega
          rw [ih _ hlt2 f' (by omega), ih _ hlt2 (k + 2) hlt2]

private theorem sternModInd_unfold_step (m k : Nat) :
    sternModInd m (k + 2) =
      let r := (k + 2) / 2
      if (k + 2) % 2 = 0 then sternModIndAux m (k + 2) r
      else
        let v := sternModIndAux m (k + 2) r
        v + sternModIndAux m (k + 2) (r + if v % m = 0 then 0 else 1) := rfl

theorem sternModInd_even (m n : Nat) (hn : 1 ≤ n) : sternModInd m (2 * n) = sternModInd m n := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 2 := ⟨2 * n - 2, by omega⟩
  rw [hk, sternModInd_unfold_step m k]
  have hk2 : k + 2 = 2 * n := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  have hmod : (2 * n) % 2 = 0 := by omega
  rw [hk2]
  simp only [hmod, ↓reduceIte, hdiv]
  exact sternModIndAux_fuel_eq m n (2 * n) (by omega)

theorem sternModInd_odd (m n : Nat) (hn : 1 ≤ n) :
    sternModInd m (2 * n + 1) =
    sternModInd m n + sternModInd m (n + if sternModInd m n % m = 0 then 0 else 1) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * n + 1 = k + 2 := ⟨2 * n - 1, by omega⟩
  rw [hk, sternModInd_unfold_step m k]
  have hk2 : k + 2 = 2 * n + 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  rw [hk2]
  simp only [hmod, ↓reduceIte, hdiv]
  rw [sternModIndAux_fuel_eq m n (2 * n + 1) (by omega)]
  have hlt : n + (if sternModInd m n % m = 0 then 0 else 1) < 2 * n + 1 := by split <;> omega
  rw [sternModIndAux_fuel_eq m _ (2 * n + 1) hlt]

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, k + 1 => ((k + 1) % 2) + popcountAux fuel ((k + 1) / 2)

def popcount (n : Nat) : Nat := popcountAux (n + 1) n

theorem popcount_zero : popcount 0 = 0 := rfl

theorem popcountAux_fuel_eq : ∀ (n f : Nat), n < f → popcountAux f n = popcount n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf
    unfold popcount
    rcases f with _ | f'
    · omega
    · rcases n with _ | k
      · rfl
      · have hs1 : popcountAux (f' + 1) (k + 1) = ((k + 1) % 2) + popcountAux f' ((k + 1) / 2) := rfl
        have hs2 : popcountAux (k + 1 + 1) (k + 1) = ((k + 1) % 2) + popcountAux (k + 1) ((k + 1) / 2) := rfl
        rw [hs1, hs2]
        have hlt : (k + 1) / 2 < k + 1 := by omega
        rw [ih _ hlt f' (by omega), ih _ hlt (k + 1) hlt]

theorem popcount_bit (e j : Nat) (hj : j < 2) : popcount (2 * e + j) = popcount e + j := by
  by_cases h0 : 2 * e + j = 0
  · have he : e = 0 := by omega
    have hj0 : j = 0 := by omega
    subst he hj0; rfl
  · obtain ⟨k, hk⟩ : ∃ k, 2 * e + j = k + 1 := ⟨2 * e + j - 1, by omega⟩
    have hstep : popcount (k + 1) = ((k + 1) % 2) + popcountAux (k + 1) ((k + 1) / 2) := rfl
    rw [hk, hstep]
    have hk2 : k + 1 = 2 * e + j := by omega
    have hdiv : (k + 1) / 2 = e := by omega
    have hmod : (k + 1) % 2 = j := by omega
    rw [hmod, hdiv]
    rw [popcountAux_fuel_eq e (k + 1) (by omega), Nat.add_comm]

theorem stern_mul_pow2 (q : Nat) (hq : 1 ≤ q) :
    ∀ e : Nat, stern (2 ^ e * q) = stern q := by
  intro e
  induction e with
  | zero => simp
  | succ r ih =>
    have hp : 1 ≤ 2 ^ r * q := Nat.mul_pos (Nat.one_le_pow r 2 (by decide)) hq
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc, stern_even (2 ^ r * q) hp, ih]

def NoFrozenPrefix (m n : Nat) : Prop :=
  ∀ e : Nat, 1 ≤ n / 2 ^ e → ¬ (m ∣ stern (n / 2 ^ e))

/-- Paper B Lemma 2 (Complete characterization across both active and frozen regimes for all `m ≥ 2, n ≥ 1`):
    either no binary prefix `q = ⌊n/2^e⌋ ≥ 1` has `m ∣ s(q)`, in which case `a_m(n) = s(n)` with `m ∤ a_m(n)`;
    or there exists a binary prefix `q ≥ 1` with `n = 2^e q + j` (`j < 2^e`), `m ∣ s(q)`,
    `a_m(q) = s(q)`, `a_m(n) = 2^{s_2(j)} s(q)`, and `m ∣ a_m(n)`. -/
theorem prefix_freezing_active_or_frozen (m : Nat) (hm : 2 ≤ m) (n : Nat) (hn : 1 ≤ n) :
    (NoFrozenPrefix m n ∧ sternModInd m n = stern n ∧ ¬ (m ∣ sternModInd m n)) ∨
    (∃ q e j : Nat, 1 ≤ q ∧ j < 2 ^ e ∧ n = 2 ^ e * q + j ∧
      m ∣ stern q ∧ sternModInd m q = stern q ∧
      sternModInd m n = 2 ^ (popcount j) * stern q ∧ m ∣ sternModInd m n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      left
      refine ⟨fun e he => ?_, rfl, ?_⟩
      · have h1e : 1 / 2 ^ e = 1 := by
          cases e with
          | zero => rfl
          | succ r =>
            have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
            have hpow : 2 ≤ 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
            have hdiv : 1 / 2 ^ (r + 1) = 0 := Nat.div_eq_of_lt (by omega)
            omega
        rw [h1e]
        intro hd
        have : stern 1 = 1 := rfl
        rw [this] at hd
        have := Nat.le_of_dvd (by decide) hd
        omega
      · intro hd
        have h1 : sternModInd m 1 = 1 := rfl
        rw [h1] at hd
        have := Nat.le_of_dvd (by decide) hd
        omega
    · have hn2 : 2 ≤ n := by omega
      by_cases hpar : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        have hk1 : 1 ≤ k := by omega
        have hkn : k < 2 * k := by omega
        rcases ih k hkn hk1 with ⟨hnfp, hval, hndvd⟩ | ⟨q, e, j, hq, hj, hkeq, hsq, hmq, hval, hdvd⟩
        · left
          have heq : sternModInd m (2 * k) = stern (2 * k) := by
            rw [sternModInd_even m k hk1, hval, stern_even k hk1]
          have hnd2 : ¬ (m ∣ sternModInd m (2 * k)) := by
            rw [sternModInd_even m k hk1]; exact hndvd
          refine ⟨fun t ht => ?_, heq, hnd2⟩
          cases t with
          | zero =>
            rw [Nat.pow_zero, Nat.div_one, stern_even k hk1]
            rwa [hval] at hndvd
          | succ r =>
            have hdiv : (2 * k) / 2 ^ (r + 1) = k / 2 ^ r := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_div_mul_left _ _ (by decide)]
            rw [hdiv] at ht ⊢
            exact hnfp r ht
        · right
          refine ⟨q, e + 1, 2 * j, hq, ?_, ?_, hsq, hmq, ?_, ?_⟩
          · rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2]; omega
          · have h2p : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [hkeq, h2p, Nat.mul_add, Nat.mul_assoc]
          · have hp0 : popcount (2 * j) = popcount j := by simpa using popcount_bit j 0 (by decide)
            rw [sternModInd_even m k hk1, hval, hp0]
          · rw [sternModInd_even m k hk1]; exact hdvd
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        have hk1 : 1 ≤ k := by omega
        have hkn : k < 2 * k + 1 := by omega
        rcases ih k hkn hk1 with ⟨hnfp, hval, hndvd⟩ | ⟨q, e, j, hq, hj, hkeq, hsq, hmq, hval, hdvd⟩
        · have hmod_ne : sternModInd m k % m ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
          have hstep : sternModInd m (2 * k + 1) = stern k + sternModInd m (k + 1) := by
            rw [sternModInd_odd m k hk1]
            simp only [hmod_ne, ↓reduceIte]
            rw [hval]
          have hkp1_lt : k + 1 < 2 * k + 1 := by omega
          have hkp1_eq : sternModInd m (k + 1) = stern (k + 1) := by
            rcases ih (k + 1) hkp1_lt (by omega) with ⟨_, hv1, _⟩ | ⟨q, e, j, hq, hj, hk1eq, hsq, hmq, hv1, _⟩
            · exact hv1
            · by_cases hj0 : j = 0
              · subst hj0
                rw [hv1, hk1eq, Nat.add_zero, stern_mul_pow2 q hq e, popcount_zero, Nat.pow_zero, Nat.one_mul]
              · have hkeq' : k = 2 ^ e * q + (j - 1) := by omega
                have hkdiv : k / 2 ^ e = q := by
                  rw [hkeq', Nat.add_comm, Nat.mul_comm (2 ^ e) q, Nat.add_mul_div_right _ _ (Nat.one_le_pow e 2 (by decide)),
                    Nat.div_eq_of_lt (by omega), Nat.zero_add]
                exact absurd (by rw [hkdiv]; exact hsq) (hnfp e (by rw [hkdiv]; exact hq))
          have htot : sternModInd m (2 * k + 1) = stern (2 * k + 1) := by
            rw [hstep, hkp1_eq, stern_odd k hk1]
          by_cases hd : m ∣ stern (2 * k + 1)
          · right
            refine ⟨2 * k + 1, 0, 0, by omega, by decide, by omega, hd, htot, ?_, ?_⟩
            · simp [popcount_zero, htot]
            · rwa [htot]
          · left
            refine ⟨fun t ht => ?_, htot, by rwa [htot]⟩
            cases t with
            | zero =>
              simpa using hd
            | succ r =>
              have hdiv : (2 * k + 1) / 2 ^ (r + 1) = k / 2 ^ r := by
                have h21 : 2 * k + 1 = 1 + 2 * k := by omega
                rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, ← Nat.div_div_eq_div_mul]
                have hk2 : (2 * k + 1) / 2 = k := by omega
                rw [hk2]
              rw [hdiv] at ht ⊢
              exact hnfp r ht
        · right
          have hmod0 : sternModInd m k % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have h2k1 : sternModInd m (2 * k + 1) = 2 * sternModInd m k := by
            rw [sternModInd_odd m k hk1, hmod0]
            simp only [↓reduceIte, Nat.add_zero]
            omega
          refine ⟨q, e + 1, 2 * j + 1, hq, ?_, ?_, hsq, hmq, ?_, ?_⟩
          · rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2]; omega
          · have h2p : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [hkeq, h2p, Nat.mul_add, Nat.mul_assoc]; omega
          · rw [h2k1, hval, popcount_bit j 1 (by decide), Nat.pow_succ, Nat.mul_comm (2 ^ popcount j) 2, Nat.mul_assoc]
          · rw [h2k1]; exact Nat.dvd_mul_left_of_dvd hdvd 2

/-- Paper B Lemma 2 (Frozen propagation): once `m ∣ sternModInd m q`,
    extending by any `e`-bit suffix `j < 2^e` freezes to `2^{s_2(j)} * sternModInd m q` and preserves divisibility by `m`. -/
theorem prefix_freezing_frozen (m : Nat) (q : Nat) (hq : 1 ≤ q) (hdvd : m ∣ sternModInd m q) :
    ∀ (e j : Nat), j < 2 ^ e →
      sternModInd m (2 ^ e * q + j) = 2 ^ (popcount j) * sternModInd m q ∧
      m ∣ sternModInd m (2 ^ e * q + j) := by
  intro e
  induction e with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [popcount_zero] using hdvd
  | succ r ih =>
    intro j hj
    have hj2 : j / 2 < 2 ^ r := by
      have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    rcases ih (j / 2) hj2 with ⟨ihval, ihdvd⟩
    have hpos_idx : 1 ≤ 2 ^ r * q + j / 2 := by
      have hp : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      have hmul : 1 ≤ 2 ^ r * q := Nat.mul_pos hp hq
      omega
    have heq_idx : 2 ^ (r + 1) * q + j = 2 * (2 ^ r * q + j / 2) + j % 2 := by
      have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp, Nat.mul_assoc, Nat.mul_add]
      omega
    have hmod0 : sternModInd m (2 ^ r * q + j / 2) % m = 0 := Nat.mod_eq_zero_of_dvd ihdvd
    have hpop := popcount_bit (j / 2) (j % 2) (Nat.mod_lt j (by decide))
    rw [Nat.div_add_mod j 2] at hpop
    rw [heq_idx]
    by_cases hpar : j % 2 = 0
    · rw [hpar, Nat.add_zero, sternModInd_even m _ hpos_idx, hpop, hpar, Nat.add_zero]
      exact ⟨ihval, ihdvd⟩
    · have hpar1 : j % 2 = 1 := by omega
      rw [hpar1, sternModInd_odd m _ hpos_idx, hmod0]
      simp only [↓reduceIte, Nat.add_zero]
      rw [hpop, hpar1, Nat.pow_succ]
      refine ⟨?_, Nat.dvd_add ihdvd ihdvd⟩
      rw [ihval, Nat.mul_comm (2 ^ popcount (j / 2)) 2, Nat.mul_assoc, Nat.two_mul]

/-! ## 2. Paper B, Lemma 3 & Theorem 5: Hankel Annihilation `Ω_w` & Triangular Elimination -/

def annihilatorOmega (g : List (Fin 2) → Int) (w : List (Fin 2)) : Int :=
  g (w ++ [1, 1]) + g (w ++ [0, 1]) - 3 * g (w ++ [1])

theorem annihilatorOmega_frozen (g : List (Fin 2) → Int) (w : List (Fin 2)) (C : Int)
    (h1 : g (w ++ [1]) = 2 * C)
    (h01 : g (w ++ [0, 1]) = 2 * C)
    (h11 : g (w ++ [1, 1]) = 4 * C) :
    annihilatorOmega g w = 0 := by
  unfold annihilatorOmega
  rw [h1, h01, h11]
  omega

theorem annihilatorOmega_active_nonfreezing (g : List (Fin 2) → Int) (w : List (Fin 2)) (u' v' : Int)
    (h1 : g (w ++ [1]) = u' + v')
    (h01 : g (w ++ [0, 1]) = 2 * u' + v')
    (h11 : g (w ++ [1, 1]) = u' + 2 * v') :
    annihilatorOmega g w = 0 := by
  unfold annihilatorOmega
  rw [h1, h01, h11]
  omega

theorem annihilatorOmega_active_freezing (g : List (Fin 2) → Int) (w : List (Fin 2)) (u' v' : Int)
    (h1 : g (w ++ [1]) = u' + v')
    (h01 : g (w ++ [0, 1]) = 2 * u' + v')
    (h11 : g (w ++ [1, 1]) = 2 * (u' + v')) :
    annihilatorOmega g w = u' := by
  unfold annihilatorOmega
  rw [h1, h01, h11]
  omega

/-- Abstract upper-triangular functional elimination (core of Lemma 3 Hankel rank ≥ D):
    if functionals `Ω_i` satisfy `Ω_i(f_j) = 0` for `j < i` (or `i < j`) and `Ω_i(f_i) ≠ 0`,
    any integer linear dependence `∑_{j<d} c_j Ω_i(f_j) = 0` forces `c = 0`. -/
theorem triangular_functional_indep (d : Nat) (M : Nat → Nat → Int) (c : Nat → Int)
    (hdiag : ∀ i < d, M i i ≠ 0)
    (hlower : ∀ i < d, ∀ j < d, i < j → M i j = 0)
    (hdep : ∀ i < d, (List.range d).foldl (fun acc j => acc + c j * M i j) 0 = 0) :
    ∀ j < d, c j = 0 := by
  intro j hj
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hrow := hdep j hj
    have hsplit : ∀ (m : Nat), m ≤ d →
        (List.range m).foldl (fun acc t => acc + c t * M j t) 0 =
        if m ≤ j then 0 else c j * M j j := by
      intro m hm
      induction m with
      | zero => simp [List.range_zero]
      | succ k ik =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ik (by omega)]
        by_cases hkj : k < j
        · have hk_lt_d : k < d := by omega
          have hck : c k = 0 := ih k hkj hk_lt_d
          have h1 : k ≤ j := by omega
          have h2 : k + 1 ≤ j := by omega
          simp only [h1, h2, ↓reduceIte, hck, Int.zero_mul, Int.add_zero]
        · by_cases heq : k = j
          · subst heq
            have hle : k ≤ k := Nat.le_refl k
            have hnot : ¬ (k + 1 ≤ k) := by omega
            simp [hnot]
          · have hgt : j < k := by omega
            have hnot1 : ¬ (k ≤ j) := by omega
            have hnot2 : ¬ (k + 1 ≤ j) := by omega
            have hz := hlower j hj k (by omega) hgt
            simp [hnot1, hnot2, hz]
    have htot := hsplit d (Nat.le_refl d)
    have hnot : ¬ (d ≤ j) := by omega
    rw [hrow] at htot
    simp only [hnot, ↓reduceIte] at htot
    rcases Int.mul_eq_zero.mp htot.symm with hc0 | hm0
    · exact hc0
    · exact absurd hm0 (hdiag j hj)

/-! ## 3. Paper B, Theorem 6: Exact Rank-3 Linear Representation & JSR = 3 for `w_3` -/

def w3SeqAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, k + 2 =>
    let n := (k + 2) / 2
    let w := w3SeqAux fuel n
    let idx := n + 1 - w % 2
    if (k + 2) % 2 = 0 then w + w3SeqAux fuel idx
    else 2 * w + w3SeqAux fuel idx

def w3Seq (n : Nat) : Nat := w3SeqAux (n + 1) n

theorem w3SeqAux_fuel_eq : ∀ (n f : Nat), n < f → w3SeqAux f n = w3Seq n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hf
    unfold w3Seq
    rcases f with _ | f'
    · omega
    · rcases n with _ | _ | k
      · rfl
      · rfl
      · have hs1 : w3SeqAux (f' + 1) (k + 2) =
            let m := (k + 2) / 2
            let w := w3SeqAux f' m
            let idx := m + 1 - w % 2
            if (k + 2) % 2 = 0 then w + w3SeqAux f' idx else 2 * w + w3SeqAux f' idx := rfl
        have hs2 : w3SeqAux (k + 2 + 1) (k + 2) =
            let m := (k + 2) / 2
            let w := w3SeqAux (k + 2) m
            let idx := m + 1 - w % 2
            if (k + 2) % 2 = 0 then w + w3SeqAux (k + 2) idx else 2 * w + w3SeqAux (k + 2) idx := rfl
        rw [hs1, hs2]
        have hm_lt : (k + 2) / 2 < k + 2 := by omega
        have hw : w3SeqAux f' ((k + 2) / 2) = w3SeqAux (k + 2) ((k + 2) / 2) := by
          rw [ih _ hm_lt f' (by omega), ih _ hm_lt (k + 2) hm_lt]
        have hidx_lt : (k + 2) / 2 + 1 - (w3SeqAux (k + 2) ((k + 2) / 2)) % 2 < k + 2 := by
          by_cases hk0 : k = 0
          · subst hk0; decide
          · omega
        by_cases hp : (k + 2) % 2 = 0
        · simp only [hp, ↓reduceIte, hw]
          rw [ih _ hidx_lt f' (by omega), ih _ hidx_lt (k + 2) hidx_lt]
        · simp only [hp, ↓reduceIte, hw]
          rw [ih _ hidx_lt f' (by omega), ih _ hidx_lt (k + 2) hidx_lt]

private theorem w3Seq_unfold_step (k : Nat) :
    w3Seq (k + 2) =
      let n := (k + 2) / 2
      let w := w3SeqAux (k + 2) n
      let idx := n + 1 - w % 2
      if (k + 2) % 2 = 0 then w + w3SeqAux (k + 2) idx
      else 2 * w + w3SeqAux (k + 2) idx := rfl

theorem w3Seq_even (n : Nat) (hn : 1 ≤ n) :
    w3Seq (2 * n) = w3Seq n + w3Seq (n + 1 - w3Seq n % 2) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 2 := ⟨2 * n - 2, by omega⟩
  rw [hk, w3Seq_unfold_step k]
  have hk2 : k + 2 = 2 * n := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  have hmod : (2 * n) % 2 = 0 := by omega
  rw [hk2]
  simp only [hmod, ↓reduceIte, hdiv]
  have hwn := w3SeqAux_fuel_eq n (2 * n) (by omega)
  rw [hwn]
  have hidx_lt : n + 1 - w3Seq n % 2 < 2 * n := by
    by_cases hn1 : n = 1
    · subst hn1; decide
    · omega
  rw [w3SeqAux_fuel_eq _ (2 * n) hidx_lt]

theorem w3Seq_odd (n : Nat) (hn : 1 ≤ n) :
    w3Seq (2 * n + 1) = 2 * w3Seq n + w3Seq (n + 1 - w3Seq n % 2) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * n + 1 = k + 2 := ⟨2 * n - 1, by omega⟩
  rw [hk, w3Seq_unfold_step k]
  have hk2 : k + 2 = 2 * n + 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  rw [hk2]
  simp only [hmod, ↓reduceIte, hdiv]
  have hwn := w3SeqAux_fuel_eq n (2 * n + 1) (by omega)
  rw [hwn]
  have hidx_lt : n + 1 - w3Seq n % 2 < 2 * n + 1 := by omega
  rw [w3SeqAux_fuel_eq _ (2 * n + 1) hidx_lt]

/-- Paper B Theorem 6 structural invariant on `w_3`: every odd index gives an odd value,
    and every even-valued `n ≥ 1` satisfies `n % 2 = 0`, `w_3(n) = 2 * w_3(n/2)`, and
    `w_3(n + 1) = 3 * w_3(n/2)`. -/
theorem w3Seq_parity_invariant : ∀ n : Nat, 1 ≤ n →
    (n % 2 = 1 → w3Seq n % 2 = 1) ∧
    (w3Seq n % 2 = 0 → n % 2 = 0 ∧ 1 ≤ n / 2 ∧ w3Seq n = 2 * w3Seq (n / 2) ∧ w3Seq (n + 1) = 3 * w3Seq (n / 2)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; decide
    · have hn2 : 2 ≤ n := by omega
      by_cases hpar : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        have hk1 : 1 ≤ k := by omega
        have hklt : k < 2 * k := by omega
        have ihk := ih k hklt hk1
        have hdiv : (2 * k) / 2 = k := by omega
        have hev := w3Seq_even k hk1
        have hodd := w3Seq_odd k hk1
        constructor
        · intro hm; omega
        · intro hmod0
          rw [hdiv]
          by_cases hkpar : w3Seq k % 2 = 1
          · rw [hev, hkpar] at hmod0 ⊢
            rw [hodd, hkpar]
            simp only [Nat.add_sub_cancel] at hmod0 ⊢
            refine ⟨by omega, by omega, by omega, by omega⟩
          · have hk0 : w3Seq k % 2 = 0 := by omega
            obtain ⟨_, _, _, hk_odd3⟩ := ihk.2 hk0
            have hk_odd_par : w3Seq (k + 1) % 2 = 1 := (ih (k + 1) (by omega) (by omega)).1 (by omega)
            rw [hev, hk0, Nat.sub_zero] at hmod0
            omega
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        have hk1 : 1 ≤ k := by omega
        have hklt : k < 2 * k + 1 := by omega
        have ihk := ih k hklt hk1
        have hodd := w3Seq_odd k hk1
        constructor
        · intro _
          rw [hodd]
          by_cases hkpar : w3Seq k % 2 = 1
          · rw [hkpar]; simp only [Nat.add_sub_cancel]; omega
          · have hk0 : w3Seq k % 2 = 0 := by omega
            obtain ⟨hk_ev, _, _, _⟩ := ihk.2 hk0
            have hk1_odd : w3Seq (k + 1) % 2 = 1 := (ih (k + 1) (by omega) (by omega)).1 (by omega)
            rw [hk0, Nat.sub_zero]
            omega
        · intro hmod0
          have h1 : w3Seq (2 * k + 1) % 2 = 1 := by
            rw [hodd]
            by_cases hkpar : w3Seq k % 2 = 1
            · rw [hkpar]; simp only [Nat.add_sub_cancel]; omega
            · have hk0 : w3Seq k % 2 = 0 := by omega
              obtain ⟨hk_ev, _, _, _⟩ := ihk.2 hk0
              have hk1_odd : w3Seq (k + 1) % 2 = 1 := (ih (k + 1) (by omega) (by omega)).1 (by omega)
              rw [hk0, Nat.sub_zero]
              omega
          omega

/-- Paper B Theorem 6 Part 1 directly on `w_3`: `X(n) = (w_3(n), w_3(2n), w_3(2n+1))` satisfies
    `X(2n) = A_0 X(n)` and `X(2n+1) = A_1 X(n)` for all `n ≥ 0`. -/
theorem w3Seq_linear_rep (n : Nat) :
    w3Seq (4 * n) = 5 * w3Seq n ∧
    w3Seq (4 * n + 1) = 4 * w3Seq n + w3Seq (2 * n + 1) ∧
    w3Seq (4 * n + 2) = 2 * w3Seq (2 * n + 1) ∧
    w3Seq (4 * n + 3) = 3 * w3Seq (2 * n + 1) := by
  by_cases hn0 : n = 0
  · subst hn0; decide
  · have hn1 : 1 ≤ n := by omega
    have h2n1 : 1 ≤ 2 * n := by omega
    have hodd_val : w3Seq (2 * n + 1) % 2 = 1 :=
      (w3Seq_parity_invariant (2 * n + 1) (by omega)).1 (by omega)
    have hr2 : w3Seq (4 * n + 2) = 2 * w3Seq (2 * n + 1) := by
      rw [show 4 * n + 2 = 2 * (2 * n + 1) from by omega, w3Seq_even (2 * n + 1) (by omega), hodd_val]
      simp only [Nat.add_sub_cancel]; omega
    have hr3 : w3Seq (4 * n + 3) = 3 * w3Seq (2 * n + 1) := by
      rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 from by omega, w3Seq_odd (2 * n + 1) (by omega), hodd_val]
      simp only [Nat.add_sub_cancel]; omega
    by_cases hpar : w3Seq n % 2 = 1
    · have h2n_val : w3Seq (2 * n) = 2 * w3Seq n := by
        rw [w3Seq_even n hn1, hpar]; simp only [Nat.add_sub_cancel]; omega
      have h2n1_val : w3Seq (2 * n + 1) = 3 * w3Seq n := by
        rw [w3Seq_odd n hn1, hpar]; simp only [Nat.add_sub_cancel]; omega
      have h2n_par : w3Seq (2 * n) % 2 = 0 := by rw [h2n_val]; omega
      obtain ⟨_, _, h2n_ev, h2n_odd3⟩ := (w3Seq_parity_invariant (2 * n) h2n1).2 h2n_par
      have h2n_div : (2 * n) / 2 = n := by omega
      rw [h2n_div] at h2n_ev h2n_odd3
      have hr0 : w3Seq (4 * n) = 5 * w3Seq n := by
        rw [show 4 * n = 2 * (2 * n) from by omega, w3Seq_even (2 * n) h2n1, h2n_par, Nat.sub_zero, h2n_ev, h2n_odd3]
        omega
      have hr1 : w3Seq (4 * n + 1) = 4 * w3Seq n + w3Seq (2 * n + 1) := by
        rw [show 4 * n + 1 = 2 * (2 * n) + 1 from by omega, w3Seq_odd (2 * n) h2n1, h2n_par, Nat.sub_zero, h2n_ev, h2n_odd3]
        omega
      exact ⟨hr0, hr1, hr2, hr3⟩
    · have hn0p : w3Seq n % 2 = 0 := by omega
      obtain ⟨hn_ev, hn_half1, hn_d, hn_n1⟩ := (w3Seq_parity_invariant n hn1).2 hn0p
      have h2n_val : 2 * w3Seq (2 * n) = 5 * w3Seq n := by
        rw [w3Seq_even n hn1, hn0p, Nat.sub_zero, hn_n1, hn_d]; omega
      have h2n1_val : 2 * w3Seq (2 * n + 1) = 7 * w3Seq n := by
        rw [w3Seq_odd n hn1, hn0p, Nat.sub_zero, hn_n1, hn_d]; omega
      have h2n_par : w3Seq (2 * n) % 2 = 1 := by
        by_cases hc : w3Seq (2 * n) % 2 = 1
        · exact hc
        · have hc0 : w3Seq (2 * n) % 2 = 0 := by omega
          have := (w3Seq_parity_invariant (2 * n) h2n1).2 hc0
          have hdiv : (2 * n) / 2 = n := by omega
          rw [hdiv] at this
          rw [this.2.2.1, hn0p] at *
          omega
      have hr0 : w3Seq (4 * n) = 5 * w3Seq n := by
        rw [show 4 * n = 2 * (2 * n) from by omega, w3Seq_even (2 * n) h2n1, h2n_par]
        simp only [Nat.add_sub_cancel]
        omega
      have hr1 : w3Seq (4 * n + 1) = 4 * w3Seq n + w3Seq (2 * n + 1) := by
        rw [show 4 * n + 1 = 2 * (2 * n) + 1 from by omega, w3Seq_odd (2 * n) h2n1, h2n_par]
        simp only [Nat.add_sub_cancel]
        omega
      exact ⟨hr0, hr1, hr2, hr3⟩

/-- Paper B Theorem 6 attainment directly on `w_3`: `w_3(2^k - 1) = 3^(k - 1)` for all `k ≥ 1`. -/
theorem w3Seq_pow2_minus_1 (k : Nat) (hk : 1 ≤ k) : w3Seq (2 ^ k - 1) = 3 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; decide
    · have hr1 : 1 ≤ r := by omega
      have hih := ih hr1
      have hpow_ge2 : 2 ≤ 2 ^ r := by
        obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
        rw [Nat.pow_succ]; exact Nat.mul_le_mul_right 2 (Nat.one_le_pow t 2 (by decide))
      have heq : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by
        rw [Nat.pow_succ, Nat.mul_comm]; omega
      have hodd_idx : (2 ^ r - 1) % 2 = 1 := by
        obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
        rw [Nat.pow_succ, Nat.mul_comm]; omega
      have hodd_val : w3Seq (2 ^ r - 1) % 2 = 1 :=
        (w3Seq_parity_invariant (2 ^ r - 1) (by omega)).1 hodd_idx
      rw [heq, w3Seq_odd (2 ^ r - 1) (by omega), hodd_val]
      simp only [Nat.add_sub_cancel]
      have hmul3 : 2 * w3Seq (2 ^ r - 1) + w3Seq (2 ^ r - 1) = 3 * w3Seq (2 ^ r - 1) := by omega
      rw [hmul3, hih, Nat.mul_comm 3 (3 ^ (r - 1)), ← Nat.pow_succ]
      congr 1
      omega

private theorem nat_max_le_iff (a b c : Nat) : Nat.max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  simp only [Nat.max_def]; split <;> omega

def w3Norm (x : Int × Int × Int) : Nat :=
  Nat.max (3 * Int.natAbs x.1) (Nat.max (Int.natAbs x.2.1) (Int.natAbs x.2.2))

theorem w3_mat_rescaled_norm_A0 (x : Int × Int × Int) (B : Nat) (hx : w3Norm x ≤ B) :
    w3Norm (x.2.1, 5 * x.1, 4 * x.1 + x.2.2) ≤ 3 * B := by
  dsimp [w3Norm] at hx ⊢
  simp only [nat_max_le_iff] at hx ⊢
  have hmul5 : Int.natAbs (5 * x.1) = 5 * Int.natAbs x.1 := by simpa using Int.natAbs_mul 5 x.1
  have htri : Int.natAbs (4 * x.1 + x.2.2) ≤ Int.natAbs (4 * x.1) + Int.natAbs x.2.2 :=
    Int.natAbs_add_le _ _
  have hmul4 : Int.natAbs (4 * x.1) = 4 * Int.natAbs x.1 := by simpa using Int.natAbs_mul 4 x.1
  rw [hmul4] at htri
  rw [hmul5]
  omega

theorem w3_mat_rescaled_norm_A1 (x : Int × Int × Int) (B : Nat) (hx : w3Norm x ≤ B) :
    w3Norm (x.2.2, 2 * x.2.2, 3 * x.2.2) ≤ 3 * B := by
  dsimp [w3Norm] at hx ⊢
  simp only [nat_max_le_iff] at hx ⊢
  have hmul2 : Int.natAbs (2 * x.2.2) = 2 * Int.natAbs x.2.2 := by simpa using Int.natAbs_mul 2 x.2.2
  have hmul3 : Int.natAbs (3 * x.2.2) = 3 * Int.natAbs x.2.2 := by simpa using Int.natAbs_mul 3 x.2.2
  rw [hmul2, hmul3]
  omega

/-- Sharp lower attainment `A1^k X(0) = (3^{k-1}, 2*3^{k-1}, 3^k)^T` giving `w_3(2^k - 1) = 3^{k-1}`. -/
def w3A1Step (v : Int × Int × Int) : Int × Int × Int :=
  (v.2.2, 2 * v.2.2, 3 * v.2.2)

def w3A1Iter : Nat → (Int × Int × Int) → (Int × Int × Int)
  | 0, v => v
  | k + 1, v => w3A1Step (w3A1Iter k v)

theorem w3_pow2_minus_1_attainment (k : Nat) (hk : 1 ≤ k) :
    (w3A1Iter k (0, 0, 1)).1 = (3 : Int) ^ (k - 1) ∧
    (w3A1Iter k (0, 0, 1)).2.1 = 2 * (3 : Int) ^ (k - 1) ∧
    (w3A1Iter k (0, 0, 1)).2.2 = (3 : Int) ^ k := by
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; decide
    · have ih' := ih (by omega)
      dsimp [w3A1Iter, w3A1Step]
      rw [ih'.2.2]
      have hp : (3 : Int) ^ (r + 1) = (3 : Int) ^ r * 3 := Int.pow_succ 3 r
      rw [hp]
      refine ⟨by rfl, by rfl, Int.mul_comm 3 ((3 : Int) ^ r)⟩

/-! ## 4. Paper B, Theorems 7 & 8: Exact Q(√D) Extremal Polytope JSR Kernel Certifications -/

def idQSqrt (D : Int) (d : Nat) : List (List (QSqrt D)) :=
  (List.range d).map fun i => (List.range d).map fun j => if i == j then QSqrt.one else QSqrt.zero

def matMulQSqrt {D : Int} (A B : List (List (QSqrt D))) : List (List (QSqrt D)) :=
  let BT := transposeList B
  A.map fun row => BT.map fun col =>
    (List.zipWith (· * ·) row col).foldl (· + ·) QSqrt.zero

def matEqQSqrt {D : Int} : List (List (QSqrt D)) → List (List (QSqrt D)) → Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 =>
    r1.length == r2.length && vecEqQSqrt r1 r2 && matEqQSqrt rs1 rs2
  | _, _ => false

/-- Direct cross-multiplied integer discriminant nonnegativity test for `x : QSqrt D`
    (avoids rational `Nat.gcd` normalization during kernel `decide`), proven sound in ANY
    `OrderedSqrtDomain D` (such as `ℝ`) via `QSqrt.surd_nonneg_sound`. -/
def qsqrtNonnegRaw {D : Int} (x : QSqrt D) : Bool :=
  let a := x.re.num * Int.ofNat x.im.den
  let b := x.im.num * Int.ofNat x.re.den
  if (a ≥ 0) && (b ≥ 0) then true
  else if (a ≥ 0) && (b < 0) then D * (b * b) ≤ a * a
  else if (a < 0) && (b > 0) then a * a ≤ D * (b * b)
  else false

theorem qsqrtNonnegRaw_sound {D : Int} (R : QSqrt.OrderedSqrtDomain D) (x : QSqrt D)
    (hchk : qsqrtNonnegRaw x = true) :
    R.le R.zero (QSqrt.evalNum R x) := by
  let a := x.re.num * Int.ofNat x.im.den
  let b := x.im.num * Int.ofNat x.re.den
  apply QSqrt.surd_nonneg_sound R a b
  unfold qsqrtNonnegRaw at hchk
  dsimp only at hchk
  split at hchk
  · rename_i h12
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h12
    exact Or.inl h12
  · split at hchk
    · rename_i h12'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h12' hchk
      exact Or.inr (Or.inl ⟨h12'.1, h12'.2, hchk⟩)
    · split at hchk
      · rename_i h3'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3' hchk
        exact Or.inr (Or.inr ⟨h3'.1, h3'.2, hchk⟩)
      · contradiction

/-- Non-vacuousness witness for `QSqrt.OrderedSqrtDomain 1` (`Carrier := Int, sqrtD := 1`). -/
def intOrderedSqrtDomain_one : QSqrt.OrderedSqrtDomain 1 where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  le := (· ≤ ·)
  ofInt := id
  sqrtD := 1
  ofInt_zero := rfl
  ofInt_add _ _ := rfl
  ofInt_mul _ _ := rfl
  ofInt_neg _ := rfl
  ofInt_le _ _ h := h
  sqrtD_nonneg := by omega
  sqrtD_sq := rfl
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  add_mul := Int.add_mul
  le_refl := Int.le_refl
  add_nonneg h1 h2 := by omega
  mul_nonneg h1 h2 := Int.mul_nonneg h1 h2
  mul_pos_cancel_right hprod hy hne := Int.nonneg_of_mul_nonneg_left hprod (by omega)
  add_nonneg_eq_zero h1 h2 hsum := ⟨by omega, by omega⟩

/-- General submultiplicative polytope norm theorem:
    if a non-negative scalar functional `M` maps `step w v` into at most `μ * M v`
    (e.g. `ℓ₁` barycentric polytope norm under block word `w`), then any `t`-fold block product
    satisfies `M (iter t v) ≤ μ^t * M v`. -/
theorem polytope_block_iteration_bound {V : Type} (step : Nat → V → V)
    (M : V → Int) (μ : Int) (hμ : 0 ≤ μ)
    (hstep : ∀ idx v, 0 ≤ M v → M (step idx v) ≤ μ * M v ∧ 0 ≤ M (step idx v)) :
    ∀ (seq : List Nat) (v : V), 0 ≤ M v →
      M (seq.foldl (fun acc idx => step idx acc) v) ≤ μ ^ seq.length * M v := by
  intro seq v hv
  induction seq generalizing v with
  | nil => simp [Int.one_mul]
  | cons idx rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := hstep idx v hv
    have h2 := ih (step idx v) h1.2
    have hpow : μ ^ (rest.length + 1) = μ ^ rest.length * μ := Int.pow_succ μ rest.length
    have hm1 : μ ^ rest.length * M (step idx v) ≤ μ ^ rest.length * (μ * M v) := by
      have hp0 : 0 ≤ μ ^ rest.length := by
        clear h2 h1
        induction rest.length with
        | zero => simp
        | succ k ik => rw [Int.pow_succ]; exact Int.mul_nonneg ik hμ
      exact Int.mul_le_mul_of_nonneg_left h1.1 hp0
    have hassoc : μ ^ rest.length * (μ * M v) = μ ^ (rest.length + 1) * M v := by
      rw [hpow, Int.mul_assoc]
    omega

def checkUpperBlockTri (dFull dDom : Nat) (T B : List (List QRat)) : Bool :=
  (T.length == dFull) && (B.length == dDom) &&
  ((List.range dDom).all fun i =>
    (List.range dDom).all fun j =>
      QRat.eqRat (listGetD (listGetD T i []) j QRat.zero) (listGetD (listGetD B i []) j QRat.zero)) &&
  ((List.range (dFull - dDom)).all fun iOff =>
    let i := dDom + iOff
    (List.range dDom).all fun j =>
      QRat.eqRat (listGetD (listGetD T i []) j QRat.zero) QRat.zero)

def checkPolytopeSimilarity {D : Int} (dDom : Nat) (cert : PolytopeJSRData D) : Bool :=
  let PP := matMulQRat cert.P cert.PInv
  let PP2 := matMulQRat cert.PInv cert.P
  let T0 := matMulQRat cert.PInv (matMulQRat cert.M0 cert.P)
  let T1 := matMulQRat cert.PInv (matMulQRat cert.M1 cert.P)
  let vSub := cert.pivIndices.map fun idx => listGetD cert.verts idx []
  isRectMat cert.dimFull cert.dimFull cert.M0 &&
  isRectMat cert.dimFull cert.dimFull cert.M1 &&
  isRectMat cert.dimFull cert.dimFull cert.P &&
  isRectMat cert.dimFull cert.dimFull cert.PInv &&
  isRectMat dDom dDom cert.B0 &&
  isRectMat dDom dDom cert.B1 &&
  isRectMat cert.K dDom cert.verts &&
  isRectMat dDom dDom cert.vSubInv &&
  (cert.pivIndices.length == dDom) &&
  (cert.pivIndices.all fun idx => idx < cert.K) &&
  matEqQSqrt (matMulQSqrt vSub cert.vSubInv) (idQSqrt D dDom) &&
  (cert.words == allBinWords cert.L) &&
  qsqrtNonnegRaw cert.lam && !(QSqrt.eqQ cert.lam QSqrt.zero) &&
  matEqQRat PP (idQRat cert.dimFull) &&
  matEqQRat PP2 (idQRat cert.dimFull) &&
  checkUpperBlockTri cert.dimFull dDom T0 cert.B0 &&
  checkUpperBlockTri cert.dimFull dDom T1 cert.B1

def wordProdQRatLeft (B0 B1 : List (List QRat)) (w : List (Fin 2)) : List (List QRat) :=
  w.foldl (fun acc d => matMulQRat acc (if d.val == 0 then B0 else B1)) (idQRat B0.length)

def checkPolytopeWordStep {D : Int} (dDom : Nat) (cert : PolytopeJSRData D) (wi : Nat) : Bool :=
  let w := listGetD cert.words wi []
  let Bw := wordProdQRatLeft cert.B0 cert.B1 w
  let wRows := listGetD cert.witnesses wi []
  (w.length == cert.L) &&
  (wRows.length == cert.K) &&
  ((List.range cert.K).all fun vi =>
    let v := listGetD cert.verts vi []
    let coeffs := listGetD wRows vi []
    let scaledCombo := (combineVerts coeffs cert.verts dDom).map (fun x => QSqrt.mul cert.lam x)
    (coeffs.length == cert.K) &&
    vecEqQSqrt scaledCombo (matVecQRatQSqrt Bw v) &&
    qsqrtNonnegRaw (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs)))

def checkPolytopeWordSlice {D : Int} (dDom : Nat) (cert : PolytopeJSRData D)
    (lo count : Nat) : Bool :=
  (List.range count).all fun off => checkPolytopeWordStep dDom cert (lo + off)

def checkFullPolytopeJSR {D : Int} (dDom : Nat) (cert : PolytopeJSRData D) : Bool :=
  checkPolytopeSimilarity dDom cert &&
  checkPolytopeWordSlice dDom cert 0 (2 ^ cert.L)

private theorem range_all_append_b (a b : Nat) (P : Nat → Bool) :
    (List.range (a + b)).all P = ((List.range a).all P && (List.range b).all (fun t => P (a + t))) := by
  have hsplit : List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
    induction b with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc]
  rw [hsplit, List.all_append, List.all_map]
  rfl

private theorem listGetD_eq_of_mem {α : Type} (xs : List α) (dflt : α) :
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

/-- Semantic soundness of `checkFullPolytopeJSR`:
    every certified polytope bundle guarantees full rank, `GL(Q)` similarity to `B_r`,
    and for **every** binary word `w ∈ {0, 1}^L` and **every** vertex `vi < K`,
    the exact `Q(√D)` convex-combination inclusion `λ v'_i ∈ conv(±V)` with `‖c‖_1 ≤ 1`. -/
theorem polytope_jsr_cert_sound {D : Int} (dDom : Nat) (cert : PolytopeJSRData D)
    (hfull : checkFullPolytopeJSR dDom cert = true) :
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
          qsqrtNonnegRaw (QSqrt.sub QSqrt.one (l1NormQSqrt coeffs)) = true := by
  unfold checkFullPolytopeJSR at hfull
  rw [Bool.and_eq_true] at hfull
  rcases hfull with ⟨hsim, hall⟩
  refine ⟨hsim, fun w hw => ?_⟩
  have hwords : cert.words = allBinWords cert.L := by
    unfold checkPolytopeSimilarity at hsim
    repeat rw [Bool.and_eq_true] at hsim
    exact beq_iff_eq.mp hsim.1.1.1.1.1.1.2
  have hmem : w ∈ cert.words := by
    rw [hwords]
    exact (mem_allBinWords_iff cert.L w).mpr hw
  obtain ⟨wi, hwi_len, hwi_eq⟩ := listGetD_eq_of_mem cert.words [] w hmem
  have hlen : cert.words.length = 2 ^ cert.L := by rw [hwords]; exact allBinWords_length cert.L
  have hwi : wi < 2 ^ cert.L := by omega
  refine ⟨wi, hwi, hwi_eq, fun vi hvi => ?_⟩
  unfold checkPolytopeWordSlice at hall
  have hstep := (List.all_eq_true.mp hall) wi (List.mem_range.mpr hwi)
  rw [Nat.zero_add] at hstep
  unfold checkPolytopeWordStep at hstep
  repeat rw [Bool.and_eq_true] at hstep
  have hvert := (List.all_eq_true.mp hstep.2) vi (List.mem_range.mpr hvi)
  repeat rw [Bool.and_eq_true] at hvert
  rcases hvert with ⟨⟨_, hvec⟩, hl1⟩
  dsimp only at hvec hl1 ⊢
  rw [hwi_eq] at hvec
  exact ⟨hvec, hl1⟩

-- Pure kernel `decide` certifications for Paper B Theorem 7 (`b_2`, D = 17, L = 3, K = 8 -> 64 inclusions)
theorem b2_similarity_certified : checkPolytopeSimilarity 4 b2Cert = true := by decide
theorem b2_quotient_S_certified :
    let S0 : List (List QRat) := [[{ num := 1, den := 1 }, { num := 0, den := 1 }], [{ num := 1, den := 1 }, { num := 1, den := 1 }]]
    let S1 : List (List QRat) := [[{ num := 1, den := 1 }, { num := 1, den := 1 }], [{ num := 0, den := 1 }, { num := 1, den := 1 }]]
    matEqQRat (matMulQRat b2PS b2PSInv) (idQRat 2) &&
    matEqQRat (matMulQRat b2PSInv (matMulQRat b2Q0 b2PS)) S0 &&
    matEqQRat (matMulQRat b2PSInv (matMulQRat b2Q1 b2PS)) S1 = true := by decide
theorem b2_polytope_batch0 : checkPolytopeWordSlice 4 b2Cert 0 4 = true := by decide
theorem b2_polytope_batch1 : checkPolytopeWordSlice 4 b2Cert 4 4 = true := by decide

theorem b2_full_polytope_jsr_certified : checkFullPolytopeJSR 4 b2Cert = true := by
  unfold checkFullPolytopeJSR
  rw [Bool.and_eq_true]
  refine ⟨b2_similarity_certified, ?_⟩
  change checkPolytopeWordSlice 4 b2Cert 0 (4 + 4) = true
  unfold checkPolytopeWordSlice
  rw [range_all_append_b 4 4 (fun off => checkPolytopeWordStep 4 b2Cert (0 + off)), Bool.and_eq_true]
  exact ⟨b2_polytope_batch0, b2_polytope_batch1⟩

-- Pure kernel `decide` certifications for Paper B Theorem 8 (`a_V1`, D = 577, L = 4, K = 10 -> 160 inclusions)
theorem v1_similarity_certified : checkPolytopeSimilarity 4 v1Cert = true := by decide
theorem v1_polytope_batch0 : checkPolytopeWordSlice 4 v1Cert 0 4 = true := by decide
theorem v1_polytope_batch1 : checkPolytopeWordSlice 4 v1Cert 4 4 = true := by decide
theorem v1_polytope_batch2 : checkPolytopeWordSlice 4 v1Cert 8 4 = true := by decide
theorem v1_polytope_batch3 : checkPolytopeWordSlice 4 v1Cert 12 4 = true := by decide

theorem v1_full_polytope_jsr_certified : checkFullPolytopeJSR 4 v1Cert = true := by
  unfold checkFullPolytopeJSR
  rw [Bool.and_eq_true]
  refine ⟨v1_similarity_certified, ?_⟩
  change checkPolytopeWordSlice 4 v1Cert 0 (4 + 4 + 4 + 4) = true
  unfold checkPolytopeWordSlice
  rw [range_all_append_b (4 + 4 + 4) 4 (fun off => checkPolytopeWordStep 4 v1Cert (0 + off)), Bool.and_eq_true]
  refine ⟨?_, v1_polytope_batch3⟩
  rw [range_all_append_b (4 + 4) 4 (fun off => checkPolytopeWordStep 4 v1Cert (0 + off)), Bool.and_eq_true]
  refine ⟨?_, v1_polytope_batch2⟩
  rw [range_all_append_b 4 4 (fun off => checkPolytopeWordStep 4 v1Cert (0 + off)), Bool.and_eq_true]
  exact ⟨v1_polytope_batch0, v1_polytope_batch1⟩

end MetaSeqFormal.PaperBStern

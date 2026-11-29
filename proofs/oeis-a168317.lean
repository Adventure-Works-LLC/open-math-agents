import OMAStatements.S_oeis_a168317
import Mathlib.Tactic

namespace A168317Proof

open OMA.S_oeis_a168317 Filter
open scoped Topology

-- Step 1: Unpack tab and a into a clean recurrence

private lemma tab_length (n : ℕ) : (tab n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [tab, ih]

private lemma tab_getD_of_le {n k : ℕ} (hkn : k ≤ n) : (tab n).getD k 0 = a k := by
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    rfl
  | succ n ih =>
    by_cases h : k = n + 1
    · subst h
      rfl
    · have hkn' : k ≤ n := by omega
      have hlen : k < (tab n).length := by rw [tab_length]; omega
      simp only [tab, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      simpa [List.getD_eq_getElem?_getD] using ih hkn'

private lemma a_succ (m : ℕ) : a (m + 1) = ∑ k ∈ Finset.range (m + 1), T m k * a k := by
  unfold a
  have hlen : (tab m).length = m + 1 := tab_length m
  simp only [tab, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h := tab_getD_of_le hkm
  simpa [a, List.getD_eq_getElem?_getD] using congrArg (T m k * ·) h

-- Step 2: Closed-form formula for T m k and its second difference

private lemma T_eq_closed (m k : ℕ) :
    T m k = if max ((m + 1) / 2) k ≤ min m (2 * k) then
        min m (2 * k) + 1 - max ((m + 1) / 2) k else 0 := by
  unfold T
  have hsum : ∑ r ∈ Finset.range (m + 1), B m r * B r k =
      ((Finset.range (m + 1)).filter fun r =>
        max ((m + 1) / 2) k ≤ r ∧ r ≤ min m (2 * k)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    unfold B
    split_ifs <;> omega
  rw [hsum]
  have hfilt : (Finset.range (m + 1)).filter (fun r =>
      max ((m + 1) / 2) k ≤ r ∧ r ≤ min m (2 * k)) =
      Finset.Icc (max ((m + 1) / 2) k) (min m (2 * k)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hfilt, Nat.card_Icc]
  split_ifs with h
  · rfl
  · omega

private lemma T_eq_zero_of_gt {m k : ℕ} (h : m < k) : T m k = 0 := by
  rw [T_eq_closed]
  split_ifs <;> omega

private lemma T_self (m : ℕ) : T m m = 1 := by
  rw [T_eq_closed]
  split_ifs <;> omega

private lemma T_sub_one {m : ℕ} (hm : 2 ≤ m) : T m (m - 1) = 2 := by
  rw [T_eq_closed]
  split_ifs <;> omega

private lemma T_sub_two {m : ℕ} (hm : 4 ≤ m) : T m (m - 2) = 3 := by
  rw [T_eq_closed]
  split_ifs <;> omega

private def diffCoeff (m k : ℕ) : ℤ :=
  (T m k : ℤ) - 2 * (T (m - 1) k : ℤ) + (T (m - 2) k : ℤ)

private lemma diffCoeff_top_zero {m k : ℕ} (hm : 2 ≤ m) (hlo : (m + 1) / 2 ≤ k) (hhi : k ≤ m - 2) :
    diffCoeff m k = 0 := by
  unfold diffCoeff
  rw [T_eq_closed, T_eq_closed, T_eq_closed]
  split_ifs <;> omega

private lemma diffCoeff_self {m : ℕ} (hm : 2 ≤ m) : diffCoeff m m = 1 := by
  unfold diffCoeff
  rw [T_self, T_eq_zero_of_gt (by omega), T_eq_zero_of_gt (by omega)]
  norm_num

private lemma diffCoeff_sub_one {m : ℕ} (hm : 2 ≤ m) : diffCoeff m (m - 1) = 0 := by
  unfold diffCoeff
  rw [T_sub_one hm, T_self, T_eq_zero_of_gt (by omega)]
  norm_num

private lemma diffCoeff_bounds {m k : ℕ} (hm : 2 ≤ m) (hk : k < m) :
    -2 ≤ diffCoeff m k ∧ diffCoeff m k ≤ 1 := by
  unfold diffCoeff
  rw [T_eq_closed, T_eq_closed, T_eq_closed]
  split_ifs <;> omega

-- Step 3: Exact second-difference identity for a

private lemma second_diff_eq {m : ℕ} (hm : 2 ≤ m) :
    (a (m + 1) : ℤ) - 3 * (a m : ℤ) + (a (m - 1) : ℤ) =
      ∑ k ∈ Finset.range ((m + 1) / 2), diffCoeff m k * (a k : ℤ) := by
  have hm1 : a m = ∑ k ∈ Finset.range (m + 1), T (m - 1) k * a k := by
    have h1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rw [a_succ (m - 1)]
    have hsub : Finset.range m ⊆ Finset.range (m + 1) := Finset.range_mono (by omega)
    rw [← h1]
    apply Finset.sum_subset hsub
    intro k hk hnot
    have hkm : m - 1 < k := by
      simp only [Finset.mem_range] at hk hnot
      omega
    rw [T_eq_zero_of_gt hkm, zero_mul]
  have hm2 : a (m - 1) = ∑ k ∈ Finset.range (m + 1), T (m - 2) k * a k := by
    have h2 : m - 1 = (m - 2) + 1 := by omega
    conv_lhs => rw [h2]
    rw [a_succ (m - 2)]
    have hsub : Finset.range (m - 1) ⊆ Finset.range (m + 1) := Finset.range_mono (by omega)
    rw [← h2]
    apply Finset.sum_subset hsub
    intro k hk hnot
    have hkm : m - 2 < k := by
      simp only [Finset.mem_range] at hk hnot
      omega
    rw [T_eq_zero_of_gt hkm, zero_mul]
  have hsumAll : (a (m + 1) : ℤ) - 2 * (a m : ℤ) + (a (m - 1) : ℤ) =
      ∑ k ∈ Finset.range (m + 1), diffCoeff m k * (a k : ℤ) := by
    rw [a_succ m]
    conv_lhs => rw [hm1, hm2]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold diffCoeff
    ring
  have hsplit : ∑ k ∈ Finset.range (m + 1), diffCoeff m k * (a k : ℤ) =
      (∑ k ∈ Finset.range ((m + 1) / 2), diffCoeff m k * (a k : ℤ)) + (a m : ℤ) := by
    rw [Finset.sum_range_succ, diffCoeff_self hm, one_mul]
    congr 1
    have hsub : Finset.range ((m + 1) / 2) ⊆ Finset.range m := Finset.range_mono (by omega)
    symm
    apply Finset.sum_subset hsub
    intro k hkm hnot
    simp only [Finset.mem_range] at hkm hnot
    by_cases hkm1 : k = m - 1
    · rw [hkm1, diffCoeff_sub_one hm, zero_mul]
    · rw [diffCoeff_top_zero hm (by omega) (by omega), zero_mul]
  linarith

-- Step 4: Monotonicity and exponential growth 2 * a m <= a (m + 1) <= 3 * a m

private lemma a_le_succ (m : ℕ) : a m ≤ a (m + 1) := by
  rw [a_succ m]
  calc a m = T m m * a m := by rw [T_self, one_mul]
    _ ≤ ∑ k ∈ Finset.range (m + 1), T m k * a k :=
        Finset.single_le_sum (f := fun k => T m k * a k) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_self m))

private lemma a_mono : Monotone a := monotone_nat_of_le_succ a_le_succ

private lemma a_pos (m : ℕ) : 0 < a m := by
  have h0 : 0 < a 0 := by decide
  exact lt_of_lt_of_le h0 (a_mono (Nat.zero_le m))

private lemma add_two_le_two_pow {d : ℕ} (hd : 2 ≤ d) : d + 2 ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd2 : d < 2
    · interval_cases d
      · omega
      · norm_num
    · have := ih (by omega)
      rw [pow_succ]
      omega

private lemma a_small_bounds :
    (∀ m ∈ Finset.Icc 2 5, 2 * a m ≤ a (m + 1) ∧ a (m + 1) ≤ 3 * a m) := by
  decide

private lemma a_growth_bounds :
    ∀ m : ℕ, 2 ≤ m → 2 * a m ≤ a (m + 1) ∧ a (m + 1) ≤ 3 * a m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm6 : m < 6
    · exact a_small_bounds m (Finset.mem_Icc.mpr ⟨hm, by omega⟩)
    · have hge6 : 6 ≤ m := by omega
      have hih1 := ih (m - 1) (by omega) (by omega)
      have hih2 := ih (m - 2) (by omega) (by omega)
      have hlower : 2 * a m ≤ a (m + 1) := by
        have h3 : a m + 2 * a (m - 1) + 3 * a (m - 2) ≤ a (m + 1) := by
          rw [a_succ m]
          have hsub : ({m, m - 1, m - 2} : Finset ℕ) ⊆ Finset.range (m + 1) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [Finset.mem_range]
            omega
          have hle := Finset.sum_le_sum_of_subset (f := fun k => T m k * a k) hsub
          have hnm1 : m ∉ ({m - 1, m - 2} : Finset ℕ) := by simp; omega
          have hnm2 : m - 1 ∉ ({m - 2} : Finset ℕ) := by simp; omega
          rw [Finset.sum_insert hnm1, Finset.sum_insert hnm2, Finset.sum_singleton] at hle
          rw [T_self m, T_sub_one (by omega), T_sub_two (by omega), one_mul] at hle
          omega
        have ha1 : a m ≤ 3 * a (m - 1) := by
          have : m - 1 + 1 = m := by omega
          simpa [this] using hih1.2
        have ha2 : a (m - 1) ≤ 3 * a (m - 2) := by
          have : m - 2 + 1 = m - 1 := by omega
          simpa [this] using hih2.2
        omega
      have hupper : a (m + 1) ≤ 3 * a m := by
        have hpow : ∀ k : ℕ, m / 2 + k ≤ m - 1 → 2 ^ k * a (m / 2) ≤ a (m / 2 + k) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ihk =>
            intro hk
            have hprev := ihk (by omega)
            have hstep := (ih (m / 2 + k) (by omega) (by omega)).1
            rw [pow_succ', ← Nat.add_assoc, mul_assoc]
            exact le_trans (Nat.mul_le_mul_left 2 hprev) hstep
        have hd : 2 ≤ (m - 1) - m / 2 := by omega
        have hpow_m := hpow ((m - 1) - m / 2) (by omega)
        have hadd : m / 2 + ((m - 1) - m / 2) = m - 1 := by omega
        rw [hadd] at hpow_m
        have hcoef : (m + 1) / 2 ≤ 2 ^ ((m - 1) - m / 2) :=
          le_trans (by omega) (add_two_le_two_pow hd)
        have hsum_le : ∑ k ∈ Finset.range ((m + 1) / 2), diffCoeff m k * (a k : ℤ) ≤
            (a (m - 1) : ℤ) := by
          calc ∑ k ∈ Finset.range ((m + 1) / 2), diffCoeff m k * (a k : ℤ)
              ≤ ∑ k ∈ Finset.range ((m + 1) / 2), (a (m / 2) : ℤ) := by
                  apply Finset.sum_le_sum
                  intro k hk
                  have hkl : k < (m + 1) / 2 := Finset.mem_range.mp hk
                  have hdb := (diffCoeff_bounds (m := m) (k := k) (by omega) (by omega)).2
                  have ham : (a k : ℤ) ≤ (a (m / 2) : ℤ) := by
                    exact_mod_cast a_mono (by omega : k ≤ m / 2)
                  nlinarith
            _ = (((m + 1) / 2 : ℕ) : ℤ) * (a (m / 2) : ℤ) := by simp
            _ ≤ ((2 ^ ((m - 1) - m / 2) : ℕ) : ℤ) * (a (m / 2) : ℤ) := by
                  gcongr
            _ ≤ (a (m - 1) : ℤ) := by exact_mod_cast hpow_m
        have hsd := second_diff_eq (m := m) (by omega)
        omega
      exact ⟨hlower, hupper⟩

private lemma a_two_pow_le {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) :
    2 ^ (j - i) * a i ≤ a j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Nat.add_assoc, mul_assoc]
    have hstep := (a_growth_bounds (i + k) (by omega)).1
    exact le_trans (Nat.mul_le_mul_left 2 ih) hstep

-- Step 5: Exponential decay of |E(m)| / a(m) and contraction to phi^2

private lemma contractive_tendsto_zero {r eps : ℕ → ℝ} {M0 : ℕ}
    (hr0 : ∀ m, 0 ≤ r m)
    (hstep : ∀ m, M0 ≤ m → r (m + 1) ≤ (1 / 2 : ℝ) * r m + eps m)
    (heps : Tendsto eps atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  rw [Metric.tendsto_atTop] at heps
  obtain ⟨N0, hN0⟩ := heps (δ / 4) (by linarith)
  set N := max M0 N0
  have hge : ∀ k : ℕ, r (N + k) ≤ (1 / 2 : ℝ) ^ k * r N + δ / 2 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ k ih =>
      have hNkM : M0 ≤ N + k := le_trans (le_max_left _ _) (Nat.le_add_right N k)
      have hNkN0 : N0 ≤ N + k := le_trans (le_max_right _ _) (Nat.le_add_right N k)
      have he : eps (N + k) ≤ δ / 4 := by
        have := hN0 (N + k) hNkN0
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans this.le
      have hs := hstep (N + k) hNkM
      rw [← Nat.add_assoc, pow_succ']
      linarith
  have ht : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * r N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (r N)
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨K, hK⟩ := ht (δ / 2) (by linarith)
  refine ⟨N + K, fun m hm => ?_⟩
  have hmk : K ≤ m - N := by omega
  have hadd : N + (m - N) = m := by omega
  have h1 := hge (m - N)
  rw [hadd] at h1
  have h2 := hK (m - N) hmk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (hr0 N))] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr0 m)]
  linarith

private lemma nat_mul_half_pow_tendsto_zero :
    Tendsto (fun m : ℕ => (2 : ℝ) * (m : ℝ) * ((1 / 2 : ℝ) ^ (m / 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div] using
      tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h2 : Tendsto (fun m : ℕ => (m / 2 : ℕ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun m hm => by omega⟩
  have hcomp : Tendsto (fun m : ℕ => ((m / 2 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (m / 2))) atTop (𝓝 0) :=
    h1.comp h2
  have hpow : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ (m / 2))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp h2
  have hdom : Tendsto (fun m : ℕ => (4 : ℝ) * (((m / 2 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (m / 2))) +
      (2 : ℝ) * ((1 / 2 : ℝ) ^ (m / 2))) atTop (𝓝 0) := by
    simpa using (hcomp.const_mul 4).add (hpow.const_mul 2)
  refine squeeze_zero (fun m => by positivity) (fun m => ?_) hdom
  have hm : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
    have : m ≤ 2 * (m / 2) + 1 := by omega
    exact_mod_cast this
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m / 2) := by positivity
  nlinarith

private lemma main_proof :
    Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) atTop (𝓝 (((1 + Real.sqrt 5) / 2) ^ 2)) := by
  set α : ℝ := ((1 + Real.sqrt 5) / 2) ^ 2
  set β : ℝ := ((1 - Real.sqrt 5) / 2) ^ 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum_ab : α + β = 3 := by
    dsimp only [α, β]
    nlinarith [hsq5]
  have hmul_ab : α * β = 1 := by
    dsimp only [α, β]
    have h1 : (1 + Real.sqrt 5) * (1 - Real.sqrt 5) = -4 := by nlinarith [hsq5]
    calc ((1 + Real.sqrt 5) / 2) ^ 2 * ((1 - Real.sqrt 5) / 2) ^ 2
        = (((1 + Real.sqrt 5) * (1 - Real.sqrt 5)) / 4) ^ 2 := by ring
      _ = ((-4 : ℝ) / 4) ^ 2 := by rw [h1]
      _ = 1 := by norm_num
  have hβ0 : 0 ≤ β := by dsimp only [β]; positivity
  have hβ1 : β ≤ 1 := by
    have hgt : (2 : ℝ) < Real.sqrt 5 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlt : Real.sqrt 5 < 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [β]
    nlinarith [hsq5]
  let r : ℕ → ℝ := fun n => |(a (n + 1) : ℝ) / (a n : ℝ) - α|
  let eps : ℕ → ℝ := fun m => (2 : ℝ) * ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ ((m + 1) / 2))
  have hr_step : ∀ m : ℕ, 4 ≤ m → r (m + 1) ≤ (1 / 2 : ℝ) * r m + eps m := by
    intro m hm
    set n := m + 1
    have hn4 : 5 ≤ n := by omega
    have han_pos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (a_pos n)
    have ham_pos : (0 : ℝ) < (a m : ℝ) := Nat.cast_pos.mpr (a_pos m)
    have hsdR : (a (n + 1) : ℝ) - 3 * (a n : ℝ) + (a m : ℝ) =
        ∑ k ∈ Finset.range ((n + 1) / 2), (diffCoeff n k : ℝ) * (a k : ℝ) := by
      have hsd := second_diff_eq (m := n) (by omega)
      have hnm : n - 1 = m := by omega
      rw [hnm] at hsd
      exact_mod_cast hsd
    have hrec : (a (n + 1) : ℝ) - α * (a n : ℝ) =
        β * ((a n : ℝ) - α * (a m : ℝ)) +
        ∑ k ∈ Finset.range ((n + 1) / 2), (diffCoeff n k : ℝ) * (a k : ℝ) := by
      linear_combination hsdR - (a n : ℝ) * hsum_ab + (a m : ℝ) * hmul_ab
    have hdiv : (a (n + 1) : ℝ) / (a n : ℝ) - α =
        β * ((a m : ℝ) / (a n : ℝ)) * ((a n : ℝ) / (a m : ℝ) - α) +
        (∑ k ∈ Finset.range ((n + 1) / 2), (diffCoeff n k : ℝ) * (a k : ℝ)) / (a n : ℝ) := by
      have h1 : (a (n + 1) : ℝ) / (a n : ℝ) - α =
          ((a (n + 1) : ℝ) - α * (a n : ℝ)) / (a n : ℝ) := by field_simp
      rw [h1, hrec, add_div]
      congr 1
      field_simp
    have hratio : (a m : ℝ) / (a n : ℝ) ≤ 1 / 2 := by
      have h2m : 2 * a m ≤ a n := (a_growth_bounds m (by omega)).1
      have h2mR : 2 * (a m : ℝ) ≤ (a n : ℝ) := by exact_mod_cast h2m
      rw [div_le_div_iff₀ han_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hE_abs : |∑ k ∈ Finset.range ((n + 1) / 2), (diffCoeff n k : ℝ) * (a k : ℝ)| ≤
        (2 : ℝ) * (n : ℝ) * (a (n / 2) : ℝ) := by
      calc |∑ k ∈ Finset.range ((n + 1) / 2), (diffCoeff n k : ℝ) * (a k : ℝ)|
          ≤ ∑ k ∈ Finset.range ((n + 1) / 2), |(diffCoeff n k : ℝ) * (a k : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range ((n + 1) / 2), (2 : ℝ) * (a (n / 2) : ℝ) := by
              apply Finset.sum_le_sum
              intro k hk
              have hkl : k < (n + 1) / 2 := Finset.mem_range.mp hk
              have hdb := diffCoeff_bounds (m := n) (k := k) (by omega) (by omega)
              have hcabs : |(diffCoeff n k : ℝ)| ≤ 2 := by
                rw [abs_le]
                constructor
                · exact_mod_cast hdb.1
                · exact_mod_cast (by omega : diffCoeff n k ≤ 2)
              have ham : (a k : ℝ) ≤ (a (n / 2) : ℝ) := by
                exact_mod_cast a_mono (by omega : k ≤ n / 2)
              rw [abs_mul, show |(a k : ℝ)| = (a k : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul hcabs ham (Nat.cast_nonneg _) (by norm_num)
        _ = (((n + 1) / 2 : ℕ) : ℝ) * ((2 : ℝ) * (a (n / 2) : ℝ)) := by simp
        _ ≤ (n : ℝ) * ((2 : ℝ) * (a (n / 2) : ℝ)) := by
              have hle : ((n + 1) / 2 : ℕ) ≤ n := by omega
              gcongr
        _ = (2 : ℝ) * (n : ℝ) * (a (n / 2) : ℝ) := by ring
    have hpow_le : (a (n / 2) : ℝ) / (a n : ℝ) ≤ (1 / 2 : ℝ) ^ (n / 2) := by
      have h1 : 2 ^ (n - n / 2) * a (n / 2) ≤ a n := a_two_pow_le (by omega) (by omega)
      have h2 : 2 ^ (n / 2) * a (n / 2) ≤ a n :=
        le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))) h1
      have h2R : (2 : ℝ) ^ (n / 2) * (a (n / 2) : ℝ) ≤ (a n : ℝ) := by exact_mod_cast h2
      rw [one_div, inv_pow, div_le_iff₀ han_pos]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n / 2) := by positivity
      calc (a (n / 2) : ℝ)
          = ((2 : ℝ) ^ (n / 2))⁻¹ * ((2 : ℝ) ^ (n / 2) * (a (n / 2) : ℝ)) := by field_simp
        _ ≤ ((2 : ℝ) ^ (n / 2))⁻¹ * (a n : ℝ) := by gcongr
    have hE_div : |∑ k ∈ Finset.range ((n + 1) / 2), (diffCoeff n k : ℝ) * (a k : ℝ)| / (a n : ℝ) ≤
        eps m := by
      dsimp only [eps]
      calc |∑ k ∈ Finset.range ((n + 1) / 2), (diffCoeff n k : ℝ) * (a k : ℝ)| / (a n : ℝ)
          ≤ ((2 : ℝ) * (n : ℝ) * (a (n / 2) : ℝ)) / (a n : ℝ) := by gcongr
        _ = (2 : ℝ) * (n : ℝ) * ((a (n / 2) : ℝ) / (a n : ℝ)) := by ring
        _ ≤ (2 : ℝ) * (n : ℝ) * ((1 / 2 : ℝ) ^ (n / 2)) := by gcongr
    dsimp only [r]
    rw [hdiv]
    calc |β * ((a m : ℝ) / (a n : ℝ)) * ((a n : ℝ) / (a m : ℝ) - α) +
            (∑ k ∈ Finset.range ((n + 1) / 2), (diffCoeff n k : ℝ) * (a k : ℝ)) / (a n : ℝ)|
        ≤ |β * ((a m : ℝ) / (a n : ℝ)) * ((a n : ℝ) / (a m : ℝ) - α)| +
            |(∑ k ∈ Finset.range ((n + 1) / 2), (diffCoeff n k : ℝ) * (a k : ℝ)) / (a n : ℝ)| :=
              abs_add_le _ _
      _ = β * ((a m : ℝ) / (a n : ℝ)) * |(a n : ℝ) / (a m : ℝ) - α| +
            |∑ k ∈ Finset.range ((n + 1) / 2), (diffCoeff n k : ℝ) * (a k : ℝ)| / (a n : ℝ) := by
              rw [abs_mul, abs_of_nonneg (mul_nonneg hβ0 (by positivity)), abs_div,
                abs_of_pos han_pos]
      _ ≤ (1 / 2 : ℝ) * |(a n : ℝ) / (a m : ℝ) - α| + eps m := by
              have hcoef : β * ((a m : ℝ) / (a n : ℝ)) ≤ 1 / 2 := by
                calc β * ((a m : ℝ) / (a n : ℝ)) ≤ 1 * (1 / 2 : ℝ) :=
                      mul_le_mul hβ1 hratio (by positivity) (by norm_num)
                  _ = 1 / 2 := one_mul _
              have hterm1 : β * ((a m : ℝ) / (a n : ℝ)) * |(a n : ℝ) / (a m : ℝ) - α| ≤
                  (1 / 2 : ℝ) * |(a n : ℝ) / (a m : ℝ) - α| :=
                mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
              linarith
  have heps : Tendsto eps atTop (𝓝 0) :=
    nat_mul_half_pow_tendsto_zero.comp (tendsto_add_atTop_nat 1)
  have hr0 : Tendsto r atTop (𝓝 0) :=
    contractive_tendsto_zero (fun n => abs_nonneg _) hr_step heps
  rw [Metric.tendsto_atTop] at hr0 ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := hr0 δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at this
  simpa [Real.dist_eq] using this

end A168317Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a168317.main :=
  A168317Proof.main_proof

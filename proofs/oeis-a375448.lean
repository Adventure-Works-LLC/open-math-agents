import OMAStatements.S_oeis_a375448
import Mathlib

/-!
# Proof of OEIS A375448: `a(n) ~ ((e - 1) / exp(3 * exp(-1))) * n^(n + 1)`

Proof architecture:
1. Polynomial truncation equivalence & `PolyAbsLe` (signed coefficient bounds without needing positivity).
2. Recurrence & initial values: `a 0 = 1, a 1 = 3, a 2 = 6, a 3 = 33`, `b(m) = a(m) / m^(m + 1)`.
3. Exact split at `H = (3 * n + 3) / 4` and exact convolution inversion identity with
   `K(r) = e^{-(r+1)} ∑_{s ≤ r} 3^s / s!`, `w(r) = (3/e)^r / r!`, `u(s) = (-3/e)^s / s!`.
4. Elementary analytic inequalities (convexity bounds, `|E_1|, |E_2|, |E_3|, |E_4|`, alternating sum
   bound on `∑ u(s)`, closed-form geometric/exponential series bounds).
5. Finite base case `1 ≤ m < 400` via verified `Nat` interval arithmetic (`decide`):
   - `m = 1..35` at scale `2^64` (exact interval polynomial exponentiation).
   - `m = 36..399` at scale `2^30` (zero-poly-mul convolution propagation).
6. Analytic strong induction for `m ≥ 400`: `|b(m)| ≤ 3` and `|D(m)| ≤ 18 / 100`.
7. Asymptotics: uniform boundedness gives `E_eq(m + 1) → 0` and `D(m) → 0`, and the exact
   convolution identity immediately yields `b(m) → (e - 1) / exp(3 * exp(-1))`.
-/

namespace OMA.A375448Proof

open OMA.S_oeis_a375448 Polynomial Filter Topology BigOperators

/-! ## Section 1: Polynomial truncation and `PolyAbsLe` -/

noncomputable def truncPoly (f : ℕ → ℝ) (m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range m, C (f j) * X ^ j

lemma coeff_truncPoly (f : ℕ → ℝ) (m k : ℕ) :
    (truncPoly f m).coeff k = if k < m then f k else 0 := by
  simp only [truncPoly, finset_sum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < m
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hkj : k ≠ j := fun h => hk (h ▸ hjm)
    simp [hkj]

lemma powerSeries_coeff_pow_eq_truncPoly (f : ℕ → ℝ) (m : ℕ) :
    ∀ n k : ℕ, k < m →
      PowerSeries.coeff k ((PowerSeries.mk f) ^ n) = ((truncPoly f m) ^ n).coeff k := by
  intro n
  induction n with
  | zero =>
    intro k _
    rw [pow_zero, pow_zero, PowerSeries.coeff_one, Polynomial.coeff_one]
  | succ n ih =>
    intro k hk
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 < m := by omega
    have hp2 : p.2 < m := by omega
    rw [ih p.1 hp1, PowerSeries.coeff_mk, coeff_truncPoly, if_pos hp2]

def PolyNonneg (p : Polynomial ℝ) : Prop := ∀ k, 0 ≤ p.coeff k
def PolyLe (p q : Polynomial ℝ) : Prop := ∀ k, p.coeff k ≤ q.coeff k
def PolyAbsLe (p q : Polynomial ℝ) : Prop := ∀ k, |p.coeff k| ≤ q.coeff k

lemma polyNonneg_zero : PolyNonneg 0 := fun _ => by simp
lemma polyNonneg_one : PolyNonneg 1 := fun k => by
  rw [Polynomial.coeff_one]; split_ifs <;> norm_num

lemma polyNonneg_C {c : ℝ} (hc : 0 ≤ c) : PolyNonneg (C c) := fun k => by
  rw [coeff_C]; split_ifs <;> linarith

lemma polyNonneg_X_pow (j : ℕ) : PolyNonneg (X ^ j : Polynomial ℝ) := fun k => by
  rw [coeff_X_pow]; split_ifs <;> norm_num

lemma polyNonneg_add {p q : Polynomial ℝ} (hp : PolyNonneg p) (hq : PolyNonneg q) :
    PolyNonneg (p + q) := fun k => by rw [coeff_add]; linarith [hp k, hq k]

lemma polyNonneg_mul {p q : Polynomial ℝ} (hp : PolyNonneg p) (hq : PolyNonneg q) :
    PolyNonneg (p * q) := fun k => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

lemma polyNonneg_pow {p : Polynomial ℝ} (hp : PolyNonneg p) (n : ℕ) :
    PolyNonneg (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact polyNonneg_one
  | succ n ih => rw [pow_succ]; exact polyNonneg_mul ih hp

lemma polyNonneg_truncPoly {f : ℕ → ℝ} {m : ℕ} (hf : ∀ j < m, 0 ≤ f j) :
    PolyNonneg (truncPoly f m) := fun k => by
  rw [coeff_truncPoly]; split_ifs with h
  · exact hf k h
  · exact le_rfl

lemma polyLe_refl (p : Polynomial ℝ) : PolyLe p p := fun _ => le_rfl

lemma polyLe_mul {p₁ q₁ p₂ q₂ : Polynomial ℝ}
    (hp₁ : PolyNonneg p₁) (hq₂ : PolyNonneg q₂) (h₁ : PolyLe p₁ q₁) (h₂ : PolyLe p₂ q₂) :
    PolyLe (p₁ * p₂) (q₁ * q₂) := fun k => by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_le_sum
  intro x _
  calc p₁.coeff x.1 * p₂.coeff x.2
      ≤ p₁.coeff x.1 * q₂.coeff x.2 := mul_le_mul_of_nonneg_left (h₂ x.2) (hp₁ x.1)
    _ ≤ q₁.coeff x.1 * q₂.coeff x.2 := mul_le_mul_of_nonneg_right (h₁ x.1) (hq₂ x.2)

lemma polyLe_pow {p q : Polynomial ℝ} (hp : PolyNonneg p) (h : PolyLe p q) (n : ℕ) :
    PolyLe (p ^ n) (q ^ n) := by
  have hq : PolyNonneg q := fun k => le_trans (hp k) (h k)
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact polyLe_refl 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact polyLe_mul (polyNonneg_pow hp n) hq ih h

lemma polyAbsLe_nonneg_right {p q : Polynomial ℝ} (h : PolyAbsLe p q) : PolyNonneg q :=
  fun k => le_trans (abs_nonneg _) (h k)

lemma polyAbsLe_one : PolyAbsLe 1 1 := fun k => by
  rw [Polynomial.coeff_one]; split_ifs <;> norm_num

lemma polyAbsLe_of_nonneg {p : Polynomial ℝ} (hp : PolyNonneg p) : PolyAbsLe p p :=
  fun k => by rw [abs_of_nonneg (hp k)]

lemma polyAbsLe_C_mul_X_pow (c : ℝ) (j : ℕ) :
    PolyAbsLe (C c * X ^ j) (C |c| * X ^ j) := fun k => by
  rw [coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  split_ifs <;> simp

lemma polyAbsLe_add {p₁ q₁ p₂ q₂ : Polynomial ℝ}
    (h₁ : PolyAbsLe p₁ q₁) (h₂ : PolyAbsLe p₂ q₂) :
    PolyAbsLe (p₁ + p₂) (q₁ + q₂) := fun k => by
  rw [coeff_add, coeff_add]
  exact le_trans (abs_add_le _ _) (add_le_add (h₁ k) (h₂ k))

lemma polyAbsLe_sum {ι : Type*} (s : Finset ι) (f g : ι → Polynomial ℝ)
    (h : ∀ i ∈ s, PolyAbsLe (f i) (g i)) :
    PolyAbsLe (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun k => by
  rw [finset_sum_coeff, finset_sum_coeff]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => h i hi k)

lemma polyAbsLe_mul {p₁ q₁ p₂ q₂ : Polynomial ℝ}
    (h₁ : PolyAbsLe p₁ q₁) (h₂ : PolyAbsLe p₂ q₂) :
    PolyAbsLe (p₁ * p₂) (q₁ * q₂) := fun k => by
  rw [coeff_mul, coeff_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h₁ x.1) (h₂ x.2) (abs_nonneg _) (polyAbsLe_nonneg_right h₁ x.1)

lemma polyAbsLe_pow {p q : Polynomial ℝ} (h : PolyAbsLe p q) (n : ℕ) :
    PolyAbsLe (p ^ n) (q ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact polyAbsLe_one
  | succ n ih => rw [pow_succ, pow_succ]; exact polyAbsLe_mul ih h

lemma polyAbsLe_nsmul {p q : Polynomial ℝ} (h : PolyAbsLe p q) (c : ℕ) :
    PolyAbsLe (p * (c : Polynomial ℝ)) (q * (c : Polynomial ℝ)) := by
  have hc : PolyAbsLe (c : Polynomial ℝ) (c : Polynomial ℝ) := fun k => by
    rw [show (c : Polynomial ℝ) = C (c : ℝ) by simp, coeff_C]
    split_ifs <;> simp
  exact polyAbsLe_mul h hc

lemma polyAbsLe_add_pow_sub {L L' S S' : Polynomial ℝ}
    (hL : PolyAbsLe L L') (hS : PolyAbsLe S S') (n : ℕ) :
    PolyAbsLe ((L + S) ^ n - L ^ n) ((L' + S') ^ n - L' ^ n) := by
  have hexpand : ∀ (A B : Polynomial ℝ),
      (A + B) ^ n - A ^ n =
        ∑ t ∈ (Finset.range (n + 1)).erase 0, B ^ t * A ^ (n - t) * (n.choose t : Polynomial ℝ) := by
    intro A B
    rw [add_comm A B, add_pow, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
    simp
  rw [hexpand L S, hexpand L' S']
  apply polyAbsLe_sum
  intro t _
  exact polyAbsLe_nsmul (polyAbsLe_mul (polyAbsLe_pow hS t) (polyAbsLe_pow hL (n - t))) _

lemma sum_coeff_mul_pow_le_eval {p : Polynomial ℝ} (hp : PolyNonneg p)
    {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ∑ k ∈ Finset.range m, p.coeff k * x ^ k ≤ p.eval x := by
  have heval : p.eval x = ∑ k ∈ Finset.range (max m (p.natDegree + 1)), p.coeff k * x ^ k := by
    rw [eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right m _))]
  rw [heval]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (le_max_left m _)
  · intro k _ _; exact mul_nonneg (hp k) (pow_nonneg hx k)

lemma abs_sum_coeff_le_eval_one {p q : Polynomial ℝ} (h : PolyAbsLe p q) (m : ℕ) :
    |∑ k ∈ Finset.range m, p.coeff k| ≤ q.eval 1 := by
  calc |∑ k ∈ Finset.range m, p.coeff k|
      ≤ ∑ k ∈ Finset.range m, |p.coeff k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range m, q.coeff k * (1 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ => by simpa using h k
    _ ≤ q.eval 1 := sum_coeff_mul_pow_le_eval (polyAbsLe_nonneg_right h) zero_le_one m

lemma coeff_pow_eq_zero_of_lt {p : Polynomial ℝ} {d : ℕ}
    (hp : ∀ k < d, p.coeff k = 0) :
    ∀ t k : ℕ, k < t * d → (p ^ t).coeff k = 0 := by
  intro t
  induction t with
  | zero => intro k hk; simp at hk
  | succ t ih =>
    intro k hk
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h2 : x.2 < d
    · rw [hp x.2 h2, mul_zero]
    · have h1 : x.1 < t * d := by nlinarith
      rw [ih x.1 h1, zero_mul]

lemma coeff_mul_eq_zero_of_right_lt {p q : Polynomial ℝ} {d k : ℕ}
    (hq : ∀ j < d, q.coeff j = 0) (hk : k < d) :
    (p * q).coeff k = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hq x.2 (by omega), mul_zero]

/-! ## Section 2: Recurrence form of `IsA375448` and initial values -/

noncomputable def bSeq (a : ℕ → ℝ) (j : ℕ) : ℝ := a j / (j : ℝ) ^ (j + 1)

noncomputable def Pfull (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  truncPoly (fun j => a j / (n : ℝ) ^ j) n

noncomputable def Pprev (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  truncPoly (fun j => a j / (n : ℝ) ^ j) (n - 1)

lemma isA375448_poly {a : ℕ → ℝ} (ha : IsA375448 a) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, ((Pfull a n) ^ n).coeff k = (n : ℝ) ^ 2 := by
  have h := ha n hn
  rw [← h]
  apply Finset.sum_congr rfl
  intro k hk
  exact (powerSeries_coeff_pow_eq_truncPoly _ n n k (Finset.mem_range.mp hk)).symm

lemma a_zero_eq_one {a : ℕ → ℝ} (ha : IsA375448 a) : a 0 = 1 := by
  have h := isA375448_poly ha (n := 1) le_rfl
  simp [Pfull, truncPoly] at h
  exact h

lemma Pfull_eq_Pprev_add {a : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    Pfull a n = Pprev a n + C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1) := by
  unfold Pfull Pprev truncPoly
  have hn' : n = (n - 1) + 1 := by omega
  conv_lhs => rw [show Finset.range n = Finset.range ((n - 1) + 1) by rw [← hn']]
  rw [Finset.sum_range_succ]

lemma coeff_Pprev_zero {a : ℕ → ℝ} (ha : IsA375448 a) {n : ℕ} (hn : 2 ≤ n) :
    (Pprev a n).coeff 0 = 1 := by
  rw [Pprev, coeff_truncPoly, if_pos (by omega), pow_zero, div_one, a_zero_eq_one ha]

lemma coeff_Pfull_pow_eq {a : ℕ → ℝ} (ha : IsA375448 a) {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    ((Pfull a n) ^ n).coeff k =
      ((Pprev a n) ^ n).coeff k +
      if k = n - 1 then (n : ℝ) * (a (n - 1) / (n : ℝ) ^ (n - 1)) else 0 := by
  rw [Pfull_eq_Pprev_add (by omega), add_comm, add_pow, finset_sum_coeff]
  have h2zero : ∀ t ∈ Finset.range (n + 1), 2 ≤ t →
      ((C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) ^ t * (Pprev a n) ^ (n - t) *
        (n.choose t : Polynomial ℝ)).coeff k = 0 := by
    intro t _ ht
    rw [mul_comm ((C _ * X ^ _) ^ t), mul_assoc, mul_comm ((C _ * X ^ _) ^ t), ← mul_assoc]
    apply coeff_mul_eq_zero_of_right_lt (d := t * (n - 1))
    · intro j hj
      exact coeff_pow_eq_zero_of_lt (d := n - 1) (fun i hi => by
        rw [coeff_C_mul_X_pow, if_neg (by omega)]) t j hj
    · have : 2 * (n - 1) ≤ t * (n - 1) := Nat.mul_le_mul_right _ ht
      omega
  have hsum : ∑ t ∈ Finset.range (n + 1),
        ((C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) ^ t * (Pprev a n) ^ (n - t) *
          (n.choose t : Polynomial ℝ)).coeff k =
      ((Pprev a n) ^ n).coeff k +
      ((Pprev a n) ^ (n - 1) * (C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) *
        (n : Polynomial ℝ)).coeff k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n + 1))]
    have h0 : ((C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) ^ 0 * (Pprev a n) ^ (n - 0) *
        (n.choose 0 : Polynomial ℝ)).coeff k = ((Pprev a n) ^ n).coeff k := by simp
    rw [h0]
    congr 1
    have h1mem : (1 : ℕ) ∈ (Finset.range (n + 1)).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_range]; omega
    rw [← Finset.add_sum_erase _ _ h1mem]
    have h1 : ((C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) ^ 1 * (Pprev a n) ^ (n - 1) *
        (n.choose 1 : Polynomial ℝ)).coeff k =
        ((Pprev a n) ^ (n - 1) * (C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) *
          (n : Polynomial ℝ)).coeff k := by
      simp only [pow_one, Nat.choose_one_right, mul_comm ((C _ * X ^ _))]
    rw [h1]
    have hrest : ∑ x ∈ ((Finset.range (n + 1)).erase 0).erase 1,
        ((C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) ^ x * (Pprev a n) ^ (n - x) *
          (n.choose x : Polynomial ℝ)).coeff k = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have htm : t ∈ Finset.range (n + 1) :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
      have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ht)).1
      exact h2zero t htm (by omega)
    rw [hrest, add_zero]
  rw [hsum]
  congr 1
  have hmul_c : ((Pprev a n) ^ (n - 1) * (C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) *
      (n : Polynomial ℝ)).coeff k =
      (n : ℝ) * (a (n - 1) / (n : ℝ) ^ (n - 1)) *
        ((Pprev a n) ^ (n - 1) * X ^ (n - 1)).coeff k := by
    have heq : (Pprev a n) ^ (n - 1) * (C (a (n - 1) / (n : ℝ) ^ (n - 1)) * X ^ (n - 1)) *
        (n : Polynomial ℝ) =
        C ((n : ℝ) * (a (n - 1) / (n : ℝ) ^ (n - 1))) * ((Pprev a n) ^ (n - 1) * X ^ (n - 1)) := by
      rw [map_mul, show C (n : ℝ) = (n : Polynomial ℝ) by simp]
      ring
    rw [heq, coeff_C_mul]
  rw [hmul_c]
  by_cases hkn : k = n - 1
  · subst hkn
    rw [if_pos rfl, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero,
        eval_pow, ← coeff_zero_eq_eval_zero, coeff_Pprev_zero ha hn, one_pow, mul_one]
  · rw [if_neg hkn, coeff_mul_X_pow', if_neg (by omega), mul_zero]

lemma recurrence_bSeq {a : ℕ → ℝ} (ha : IsA375448 a) {m : ℕ} (hm : 1 ≤ m) :
    bSeq a m * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) =
      1 - (1 / ((m + 1 : ℕ) : ℝ) ^ 2) *
        ∑ k ∈ Finset.range (m + 1), ((Pprev a (m + 1)) ^ (m + 1)).coeff k := by
  set n := m + 1
  have hn : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmain := isA375448_poly ha (n := n) (by omega)
  have hsum : ∑ k ∈ Finset.range n, ((Pfull a n) ^ n).coeff k =
      ∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k +
      (n : ℝ) * (a m / (n : ℝ) ^ m) := by
    calc ∑ k ∈ Finset.range n, ((Pfull a n) ^ n).coeff k
        = ∑ k ∈ Finset.range n, (((Pprev a n) ^ n).coeff k +
            if k = n - 1 then (n : ℝ) * (a (n - 1) / (n : ℝ) ^ (n - 1)) else 0) :=
          Finset.sum_congr rfl fun k hk => coeff_Pfull_pow_eq ha hn (Finset.mem_range.mp hk)
      _ = ∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k +
          ∑ k ∈ Finset.range n,
            (if k = m then (n : ℝ) * (a m / (n : ℝ) ^ m) else 0) := by
          rw [Finset.sum_add_distrib]; simp [n]
      _ = ∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k + (n : ℝ) * (a m / (n : ℝ) ^ m) := by
          rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.mpr (by omega))]
  rw [hsum] at hmain
  have hrel : bSeq a m * ((m : ℝ) / (n : ℝ)) ^ n = (n : ℝ) * (a m / (n : ℝ) ^ m) / (n : ℝ) ^ 2 := by
    unfold bSeq
    rw [div_pow, show (n : ℝ) ^ n = (n : ℝ) ^ m * (n : ℝ) by simp [n, pow_succ]]
    field_simp [hnpos.ne', hmpos.ne']
    simp [n, pow_succ]
  rw [hrel]
  have hdiv : ((n : ℝ) * (a m / (n : ℝ) ^ m) +
      ∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k) / (n : ℝ) ^ 2 = 1 := by
    rw [add_comm, hmain, div_self (pow_ne_zero 2 hnpos.ne')]
  have hsplit : ((n : ℝ) * (a m / (n : ℝ) ^ m) +
      ∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k) / (n : ℝ) ^ 2 =
      (n : ℝ) * (a m / (n : ℝ) ^ m) / (n : ℝ) ^ 2 +
      (1 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k := by ring
  linarith

lemma a_one_eq_three {a : ℕ → ℝ} (ha : IsA375448 a) : a 1 = 3 := by
  have h := recurrence_bSeq ha (m := 1) le_rfl
  have hp : Pprev a 2 = 1 := by
    ext k; rw [Pprev, coeff_truncPoly, Polynomial.coeff_one]
    by_cases hk : k = 0
    · subst hk; simp [a_zero_eq_one ha]
    · simp [hk, show ¬(k < 1) by omega]
  rw [hp, one_pow] at h
  simp only [bSeq, Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.coeff_one] at h
  norm_num at h
  linarith

lemma b_one_eq_three {a : ℕ → ℝ} (ha : IsA375448 a) : bSeq a 1 = 3 := by
  simp [bSeq, a_one_eq_three ha]

lemma a_two_eq_six {a : ℕ → ℝ} (ha : IsA375448 a) : a 2 = 6 := by
  have h := recurrence_bSeq ha (m := 2) (by omega)
  have hp : Pprev a 3 = 1 + X := by
    ext k; rw [Pprev, coeff_truncPoly, coeff_add, Polynomial.coeff_one, coeff_X]
    rcases k with _ | _ | k
    · simp [a_zero_eq_one ha]
    · simp [a_one_eq_three ha]
    · simp [show ¬(k + 2 < 2) by omega]
  rw [hp] at h
  have hpow : (1 + X : Polynomial ℝ) ^ 3 = 1 + C 3 * X + C 3 * X ^ 2 + X ^ 3 := by
    rw [show C (3 : ℝ) = (3 : Polynomial ℝ) from map_ofNat C 3]
    ring
  rw [hpow] at h
  simp only [bSeq, Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_C_mul,
    Polynomial.coeff_one, coeff_X, coeff_X_pow] at h
  norm_num at h
  linarith

lemma b_two_eq {a : ℕ → ℝ} (ha : IsA375448 a) : bSeq a 2 = 3 / 4 := by
  rw [bSeq, a_two_eq_six ha]; norm_num

lemma a_three_eq_33 {a : ℕ → ℝ} (ha : IsA375448 a) : a 3 = 33 := by
  have h := recurrence_bSeq ha (m := 3) (by omega)
  have hp : Pprev a 4 = 1 + C (3 / 4) * X + C (3 / 8) * X ^ 2 := by
    ext k
    rw [Pprev, coeff_truncPoly, coeff_add, coeff_add, Polynomial.coeff_one,
        coeff_C_mul, coeff_X, coeff_C_mul_X_pow]
    rcases k with _ | _ | _ | k
    · simp [a_zero_eq_one ha]
    · simp [a_one_eq_three ha]
    · simp [a_two_eq_six ha]; norm_num
    · simp [show ¬(k + 3 < 3) by omega]
  rw [hp] at h
  have hsum : ∑ k ∈ Finset.range 4, ((1 + C (3 / 4 : ℝ) * X + C (3 / 8 : ℝ) * X ^ 2) ^ 4).coeff k =
      (1 : ℝ) + 3 + 39 / 8 + 81 / 16 := by
    have h4 : (1 + C (3 / 4 : ℝ) * X + C (3 / 8 : ℝ) * X ^ 2) ^ 4 =
        C 1 + C 3 * X + C (39 / 8) * X ^ 2 + C (81 / 16) * X ^ 3 +
        X ^ 4 * (C (945 / 256) + C (243 / 128) * X + C (351 / 512) * X ^ 2 +
          C (81 / 512) * X ^ 3 + C (81 / 4096) * X ^ 4) := by
      have hexp : ∀ a b : Polynomial ℝ,
          (1 + a * X + b * X ^ 2) ^ 4 =
          1 + (4 * a) * X + (6 * a ^ 2 + 4 * b) * X ^ 2 + (4 * a ^ 3 + 12 * a * b) * X ^ 3 +
          X ^ 4 * ((a ^ 4 + 12 * a ^ 2 * b + 6 * b ^ 2) + (4 * a ^ 3 * b + 12 * a * b ^ 2) * X +
            (6 * a ^ 2 * b ^ 2 + 4 * b ^ 3) * X ^ 2 + (4 * a * b ^ 3) * X ^ 3 + b ^ 4 * X ^ 4) := by
        intro a b; ring
      rw [hexp]
      simp only [show (4 : Polynomial ℝ) = C 4 from (map_ofNat C 4).symm,
        show (6 : Polynomial ℝ) = C 6 from (map_ofNat C 6).symm,
        show (12 : Polynomial ℝ) = C 12 from (map_ofNat C 12).symm,
        ← map_pow, ← map_mul, ← map_add, ← map_one C]
      norm_num
    rw [h4]
    have hkill : ∀ k < 4,
        (X ^ 4 * (C (945 / 256 : ℝ) + C (243 / 128) * X + C (351 / 512) * X ^ 2 +
          C (81 / 512) * X ^ 3 + C (81 / 4096) * X ^ 4)).coeff k = 0 := by
      intro k hk
      rw [mul_comm]
      exact coeff_mul_eq_zero_of_right_lt (d := 4) (fun j hj => by
        rw [coeff_X_pow, if_neg (by omega)]) hk
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add,
      coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
    rw [hkill 0 (by omega), hkill 1 (by omega), hkill 2 (by omega), hkill 3 (by omega)]
    norm_num
  rw [hsum] at h
  simp only [bSeq] at h
  norm_num at h
  linarith

lemma b_three_eq {a : ℕ → ℝ} (ha : IsA375448 a) : bSeq a 3 = 11 / 27 := by
  rw [bSeq, a_three_eq_33 ha]; norm_num

/-! ## Section 3: Exact split at `H = (3 * n + 3) / 4` and convolution inversion -/

def splitH (n : ℕ) : ℕ := (3 * n + 3) / 4

lemma splitH_le_sub_one {n : ℕ} (hn : 4 ≤ n) : splitH n ≤ n - 1 := by
  unfold splitH; omega

lemma two_le_splitH {n : ℕ} (hn : 4 ≤ n) : 2 ≤ splitH n := by
  unfold splitH; omega

lemma n_le_two_mul_splitH {n : ℕ} (hn : 4 ≤ n) : n ≤ 2 * splitH n := by
  unfold splitH; omega

noncomputable def polyL (n : ℕ) : Polynomial ℝ :=
  1 + C (3 / (n : ℝ)) * X

noncomputable def polyS (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Ico 2 (splitH n), C (a j / (n : ℝ) ^ j) * X ^ j

noncomputable def polyH (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Ico (splitH n) n, C (a j / (n : ℝ) ^ j) * X ^ j

lemma Pfull_eq_L_add_S_add_H {a : ℕ → ℝ} (ha : IsA375448 a) {n : ℕ} (hn : 4 ≤ n) :
    Pfull a n = (polyL n + polyS a n) + polyH a n := by
  have hH2 : 2 ≤ splitH n := two_le_splitH hn
  have hHn : splitH n ≤ n := by have := splitH_le_sub_one hn; omega
  unfold Pfull truncPoly polyL polyS polyH
  have h1 : Finset.range n = Finset.range (splitH n) ∪ Finset.Ico (splitH n) n := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd1 : Disjoint (Finset.range (splitH n)) (Finset.Ico (splitH n) n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
  rw [h1, Finset.sum_union hd1]
  congr 1
  have h2 : Finset.range (splitH n) = Finset.range 2 ∪ Finset.Ico 2 (splitH n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd2 : Disjoint (Finset.range 2) (Finset.Ico 2 (splitH n)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
  rw [h2, Finset.sum_union hd2]
  congr 1
  simp [Finset.sum_range_succ, a_zero_eq_one ha, a_one_eq_three ha]

lemma coeff_polyH_eq_zero_of_lt {a : ℕ → ℝ} {n k : ℕ} (hk : k < splitH n) :
    (polyH a n).coeff k = 0 := by
  rw [polyH, finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  have hjH : splitH n ≤ j := (Finset.mem_Ico.mp hj).1
  rw [coeff_C_mul_X_pow, if_neg (by omega)]

lemma coeff_polyS_eq_zero_of_lt_two {a : ℕ → ℝ} {n k : ℕ} (hk : k < 2) :
    (polyS a n).coeff k = 0 := by
  rw [polyS, finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
  rw [coeff_C_mul_X_pow, if_neg (by omega)]

lemma coeff_Pfull_pow_split {a : ℕ → ℝ} (ha : IsA375448 a) {n k : ℕ} (hn : 4 ≤ n) (hk : k < n) :
    ((Pfull a n) ^ n).coeff k =
      ((polyL n + polyS a n) ^ n).coeff k +
      (n : ℝ) * (polyH a n * (polyL n) ^ (n - 1)).coeff k +
      (n : ℝ) * (polyH a n * ((polyL n + polyS a n) ^ (n - 1) - (polyL n) ^ (n - 1))).coeff k := by
  rw [Pfull_eq_L_add_S_add_H ha hn, add_comm (polyL n + polyS a n), add_pow, finset_sum_coeff]
  have h2zero : ∀ t ∈ Finset.range (n + 1), 2 ≤ t →
      ((polyH a n) ^ t * (polyL n + polyS a n) ^ (n - t) *
        (n.choose t : Polynomial ℝ)).coeff k = 0 := by
    intro t _ ht
    rw [mul_comm ((polyH a n) ^ t), mul_assoc, mul_comm ((polyH a n) ^ t), ← mul_assoc]
    apply coeff_mul_eq_zero_of_right_lt (d := t * splitH n)
    · intro j hj
      exact coeff_pow_eq_zero_of_lt (d := splitH n)
        (fun i hi => coeff_polyH_eq_zero_of_lt hi) t j hj
    · have h2H : n ≤ 2 * splitH n := n_le_two_mul_splitH hn
      have htH : 2 * splitH n ≤ t * splitH n := Nat.mul_le_mul_right _ ht
      omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n + 1))]
  have h0 : ((polyH a n) ^ 0 * (polyL n + polyS a n) ^ (n - 0) *
      (n.choose 0 : Polynomial ℝ)).coeff k = ((polyL n + polyS a n) ^ n).coeff k := by simp
  rw [h0]
  have h1mem : (1 : ℕ) ∈ (Finset.range (n + 1)).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_range]; omega
  rw [← Finset.add_sum_erase _ _ h1mem]
  have hrest : ∑ x ∈ ((Finset.range (n + 1)).erase 0).erase 1,
      ((polyH a n) ^ x * (polyL n + polyS a n) ^ (n - x) *
        (n.choose x : Polynomial ℝ)).coeff k = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have htm : t ∈ Finset.range (n + 1) := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
    have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ht)).1
    exact h2zero t htm (by omega)
  rw [hrest, add_zero]
  have h1 : ((polyH a n) ^ 1 * (polyL n + polyS a n) ^ (n - 1) *
      (n.choose 1 : Polynomial ℝ)).coeff k =
      (n : ℝ) * (polyH a n * (polyL n + polyS a n) ^ (n - 1)).coeff k := by
    simp only [pow_one, Nat.choose_one_right]
    rw [mul_comm _ (n : Polynomial ℝ), show (n : Polynomial ℝ) = C (n : ℝ) by simp, coeff_C_mul]
  rw [h1]
  have hlin : (polyH a n * (polyL n + polyS a n) ^ (n - 1)).coeff k =
      (polyH a n * (polyL n) ^ (n - 1)).coeff k +
      (polyH a n * ((polyL n + polyS a n) ^ (n - 1) - (polyL n) ^ (n - 1))).coeff k := by
    rw [← coeff_add, ← mul_add]; ring_nf
  rw [hlin]; ring

noncomputable def An (n r : ℕ) : ℝ :=
  (((n - 1 - r : ℕ) : ℝ) / (n : ℝ)) ^ (n - r)

noncomputable def Bn (n r : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (r + 1), ((n - 1).choose s : ℝ) * (3 / (n : ℝ)) ^ s

noncomputable def Kn (n r : ℕ) : ℝ := An n r * Bn n r

noncomputable def KLim (r : ℕ) : ℝ :=
  Real.exp (-((r + 1 : ℕ) : ℝ)) * ∑ s ∈ Finset.range (r + 1), (3 : ℝ) ^ s / (s.factorial : ℝ)

noncomputable def wSeq (r : ℕ) : ℝ :=
  (3 * Real.exp (-1)) ^ r / (r.factorial : ℝ)

noncomputable def uSeq (s : ℕ) : ℝ :=
  (-(3 * Real.exp (-1))) ^ s / (s.factorial : ℝ)

noncomputable def Sker (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range m, KLim r * bSeq a (m - r)

noncomputable def Dseq (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  1 - Sker a m

noncomputable def E1 (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.range n, ((polyL n + polyS a n) ^ n).coeff k

noncomputable def E2 (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ k ∈ Finset.range n,
      (polyH a n * ((polyL n + polyS a n) ^ (n - 1) - (polyL n) ^ (n - 1))).coeff k

noncomputable def E3 (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 (m + 1 - splitH (m + 1)),
    (Kn (m + 1) r - KLim r) * bSeq a (m - r)

noncomputable def E4 (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  - ∑ r ∈ Finset.Ico (m + 1 - splitH (m + 1)) m, KLim r * bSeq a (m - r)

noncomputable def Eeq (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  E1 a (m + 1) + E2 a (m + 1) + E3 a m + E4 a m

lemma coeff_polyL_pow (n m s : ℕ) :
    ((polyL n) ^ m).coeff s = (m.choose s : ℝ) * (3 / (n : ℝ)) ^ s := by
  unfold polyL
  rw [add_comm, add_pow, finset_sum_coeff]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ((C (3 / (n : ℝ)) * X) ^ i * 1 ^ (m - i) * (m.choose i : Polynomial ℝ)).coeff s =
        if s = i then (m.choose i : ℝ) * (3 / (n : ℝ)) ^ i else 0 := by
    intro i _
    rw [one_pow, mul_one, mul_pow, ← C_pow,
        show (m.choose i : Polynomial ℝ) = C (m.choose i : ℝ) by simp,
        mul_comm _ (C (m.choose i : ℝ)), ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hs : s ≤ m
  · rw [Finset.sum_ite_eq (Finset.range (m + 1)) s,
        if_pos (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_ite_eq (Finset.range (m + 1)) s,
        if_neg (by simp; omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma sum_polyH_mul_polyL_pow (a : ℕ → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (polyH a n * (polyL n) ^ (n - 1)).coeff k =
      ∑ r ∈ Finset.range (n - splitH n), Kn n r * bSeq a (n - 1 - r) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_le : splitH n ≤ n - 1 := splitH_le_sub_one hn
  have h2H : 2 ≤ splitH n := two_le_splitH hn
  have hexp : ∀ k ∈ Finset.range n,
      (polyH a n * (polyL n) ^ (n - 1)).coeff k =
        ∑ j ∈ Finset.Ico (splitH n) n,
          if j ≤ k then (a j / (n : ℝ) ^ j) * ((polyL n) ^ (n - 1)).coeff (k - j) else 0 := by
    intro k _
    rw [polyH, Finset.sum_mul, finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc, coeff_C_mul, mul_comm (X ^ j), coeff_mul_X_pow']
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
  have hinner : ∀ j ∈ Finset.Ico (splitH n) n,
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
        (if j ≤ k then (a j / (n : ℝ) ^ j) * ((polyL n) ^ (n - 1)).coeff (k - j) else 0) =
      Kn n (n - 1 - j) * bSeq a j := by
    intro j hj
    have hjH : splitH n ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j < n := (Finset.mem_Ico.mp hj).2
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsumk : ∑ k ∈ Finset.range n,
        (if j ≤ k then (a j / (n : ℝ) ^ j) * ((polyL n) ^ (n - 1)).coeff (k - j) else 0) =
        (a j / (n : ℝ) ^ j) * ∑ s ∈ Finset.range (n - 1 - j + 1),
          ((polyL n) ^ (n - 1)).coeff s := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_nbij' (fun k => k - j) (fun s => j + s) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega
      · intro k hk; simp only [Finset.mem_filter] at hk; omega
      · intro s _; omega
      · intro k _; rfl
    rw [hsumk]
    have hBn : ∑ s ∈ Finset.range (n - 1 - j + 1), ((polyL n) ^ (n - 1)).coeff s =
        Bn n (n - 1 - j) := by
      unfold Bn
      apply Finset.sum_congr rfl
      intro s _
      exact coeff_polyL_pow n (n - 1) s
    rw [hBn]
    unfold Kn An bSeq
    have hj_eq : n - 1 - (n - 1 - j) = j := by omega
    have hj1_eq : n - (n - 1 - j) = j + 1 := by omega
    rw [hj_eq, hj1_eq, div_pow]
    have hnp : (n : ℝ) ^ (j + 1) = (n : ℝ) ^ j * (n : ℝ) := by rw [pow_succ]
    field_simp [hnpos.ne', hjpos.ne']
    rw [hnp]
    ring
  rw [Finset.sum_congr rfl hinner]
  refine Finset.sum_nbij' (fun j => n - 1 - j) (fun r => n - 1 - r) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
  · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; omega
  · intro r hr; simp only [Finset.mem_range] at hr; omega
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    have : n - 1 - (n - 1 - j) = j := by omega
    rw [this]

lemma Dseq_eq_Eeq_sub {a : ℕ → ℝ} (ha : IsA375448 a) {m : ℕ} (hm : 3 ≤ m) :
    Dseq a m = Eeq a m - (Real.exp (-1) - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) * bSeq a m := by
  set n := m + 1
  have hn : 4 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_le : splitH n ≤ m := by have := splitH_le_sub_one hn; omega
  have hH_ge : 2 ≤ splitH n := two_le_splitH hn
  have hmain := isA375448_poly ha (n := n) (by omega)
  have hsplit : ∑ k ∈ Finset.range n, ((Pfull a n) ^ n).coeff k =
      ∑ k ∈ Finset.range n, ((polyL n + polyS a n) ^ n).coeff k +
      (n : ℝ) * ∑ k ∈ Finset.range n, (polyH a n * (polyL n) ^ (n - 1)).coeff k +
      (n : ℝ) * ∑ k ∈ Finset.range n,
        (polyH a n * ((polyL n + polyS a n) ^ (n - 1) - (polyL n) ^ (n - 1))).coeff k := by
    calc ∑ k ∈ Finset.range n, ((Pfull a n) ^ n).coeff k
        = ∑ k ∈ Finset.range n, (((polyL n + polyS a n) ^ n).coeff k +
            (n : ℝ) * (polyH a n * (polyL n) ^ (n - 1)).coeff k +
            (n : ℝ) * (polyH a n * ((polyL n + polyS a n) ^ (n - 1) - (polyL n) ^ (n - 1))).coeff k) :=
          Finset.sum_congr rfl fun k hk => coeff_Pfull_pow_split ha hn (Finset.mem_range.mp hk)
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit] at hmain
  have h1eq : 1 = E1 a n + ∑ r ∈ Finset.range (n - splitH n), Kn n r * bSeq a (m - r) + E2 a n := by
    have hHL := sum_polyH_mul_polyL_pow a hn
    have hsub1 : n - 1 = m := by omega
    rw [hsub1] at hHL
    have hdiv : (∑ k ∈ Finset.range n, ((polyL n + polyS a n) ^ n).coeff k +
        (n : ℝ) * ∑ k ∈ Finset.range n, (polyH a n * (polyL n) ^ (n - 1)).coeff k +
        (n : ℝ) * ∑ k ∈ Finset.range n,
          (polyH a n * ((polyL n + polyS a n) ^ (n - 1) - (polyL n) ^ (n - 1))).coeff k) /
        (n : ℝ) ^ 2 = 1 := by
      rw [hmain, div_self (pow_ne_zero 2 hnpos.ne')]
    have halg : (∑ k ∈ Finset.range n, ((polyL n + polyS a n) ^ n).coeff k +
        (n : ℝ) * ∑ k ∈ Finset.range n, (polyH a n * (polyL n) ^ (n - 1)).coeff k +
        (n : ℝ) * ∑ k ∈ Finset.range n,
          (polyH a n * ((polyL n + polyS a n) ^ (n - 1) - (polyL n) ^ (n - 1))).coeff k) /
        (n : ℝ) ^ 2 =
        E1 a n + (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (polyH a n * (polyL n) ^ (n - 1)).coeff k +
        E2 a n := by
      unfold E1 E2; field_simp [hnpos.ne']
    rw [hsub1] at halg hdiv
    rw [← hHL]
    linarith
  -- Now compare `∑_{r < n - splitH n} Kn n r * b(m-r)` with `Sker a m = ∑_{r < m} KLim r * b(m-r)`
  have hlen : 1 ≤ n - splitH n := by omega
  have hlen2 : n - splitH n ≤ m := by omega
  have hKn_split : ∑ r ∈ Finset.range (n - splitH n), Kn n r * bSeq a (m - r) =
      Kn n 0 * bSeq a m + ∑ r ∈ Finset.Ico 1 (n - splitH n), Kn n r * bSeq a (m - r) := by
    have hunion : Finset.range (n - splitH n) = {0} ∪ Finset.Ico 1 (n - splitH n) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 (n - splitH n)) := by
      simp
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton, Nat.sub_zero]
  have hSker_split : Sker a m =
      KLim 0 * bSeq a m +
      ∑ r ∈ Finset.Ico 1 (n - splitH n), KLim r * bSeq a (m - r) +
      ∑ r ∈ Finset.Ico (n - splitH n) m, KLim r * bSeq a (m - r) := by
    unfold Sker
    have hu1 : Finset.range m = Finset.range (n - splitH n) ∪ Finset.Ico (n - splitH n) m := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.range (n - splitH n)) (Finset.Ico (n - splitH n) m) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega
    rw [hu1, Finset.sum_union hd1]
    congr 1
    have hu2 : Finset.range (n - splitH n) = {0} ∪ Finset.Ico 1 (n - splitH n) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hd2 : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 (n - splitH n)) := by simp
    rw [hu2, Finset.sum_union hd2, Finset.sum_singleton, Nat.sub_zero]
  have hKn0 : Kn n 0 = ((m : ℝ) / (n : ℝ)) ^ n := by
    simp [Kn, An, Bn, n]
  have hKLim0 : KLim 0 = Real.exp (-1) := by
    simp [KLim]
  have hE3 : E3 a m =
      ∑ r ∈ Finset.Ico 1 (n - splitH n), Kn n r * bSeq a (m - r) -
      ∑ r ∈ Finset.Ico 1 (n - splitH n), KLim r * bSeq a (m - r) := by
    unfold E3
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _; ring
  unfold Dseq Eeq E4
  change 1 - Sker a m =
      E1 a n + E2 a n + E3 a m + -∑ r ∈ Finset.Ico (n - splitH n) m, KLim r * bSeq a (m - r) -
      (Real.exp (-1) - ((m : ℝ) / (n : ℝ)) ^ n) * bSeq a m
  rw [hKn_split, hKn0] at h1eq
  rw [hSker_split, hKLim0, hE3, sub_mul]
  linarith

/-! ### Exact convolution inversion identity -/

lemma exp_mul_KLim_zero : Real.exp 1 * KLim 0 = wSeq 0 := by
  simp [KLim, wSeq, ← Real.exp_add]

lemma exp_mul_KLim_sub_KLim (r : ℕ) :
    Real.exp 1 * KLim (r + 1) - KLim r = wSeq (r + 1) := by
  unfold KLim wSeq
  rw [Finset.sum_range_succ, mul_add]
  have h1 : Real.exp 1 * Real.exp (-(((r + 1) + 1 : ℕ) : ℝ)) =
      Real.exp (-((r + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have h2 : Real.exp 1 * (Real.exp (-(((r + 1) + 1 : ℕ) : ℝ)) *
      (∑ s ∈ Finset.range (r + 1), (3 : ℝ) ^ s / (s.factorial : ℝ)) +
      Real.exp (-(((r + 1) + 1 : ℕ) : ℝ)) * ((3 : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ))) =
      Real.exp (-((r + 1 : ℕ) : ℝ)) *
      (∑ s ∈ Finset.range (r + 1), (3 : ℝ) ^ s / (s.factorial : ℝ)) +
      Real.exp (-((r + 1 : ℕ) : ℝ)) * ((3 : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, h1]
  rw [h2]
  have h3 : Real.exp (-((r + 1 : ℕ) : ℝ)) * ((3 : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ)) =
      (3 * Real.exp (-1)) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have : ((r + 1 : ℕ) : ℝ) * (-1 : ℝ) = -((r + 1 : ℕ) : ℝ) := by ring
    rw [this]; ring
  linarith

lemma sum_uSeq_mul_wSeq (t : ℕ) :
    ∑ s ∈ Finset.range (t + 1), uSeq s * wSeq (t - s) = if t = 0 then 1 else 0 := by
  unfold uSeq wSeq
  have hterm : ∀ s ∈ Finset.range (t + 1),
      (-(3 * Real.exp (-1))) ^ s / (s.factorial : ℝ) *
        ((3 * Real.exp (-1)) ^ (t - s) / ((t - s).factorial : ℝ)) =
      (1 / (t.factorial : ℝ)) *
        ((-(3 * Real.exp (-1))) ^ s * (3 * Real.exp (-1)) ^ (t - s) * (t.choose s : ℝ)) := by
    intro s hs
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hch : (t.choose s : ℝ) * (s.factorial : ℝ) * ((t - s).factorial : ℝ) =
        (t.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hst
    have hsf : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have htsf : ((t - s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (t - s))
    have htf : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    field_simp [hsf, htsf, htf]
    linarith [mul_comm (-(3 * Real.exp (-1)) ^ s * (3 * Real.exp (-1)) ^ (t - s)) (t.factorial : ℝ),
              show (-(3 * Real.exp (-1))) ^ s * (3 * Real.exp (-1)) ^ (t - s) * (t.factorial : ℝ) =
                (-(3 * Real.exp (-1))) ^ s * (3 * Real.exp (-1)) ^ (t - s) *
                  ((t.choose s : ℝ) * (s.factorial : ℝ) * ((t - s).factorial : ℝ)) by rw [hch]]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, neg_add_cancel]
  cases t with
  | zero => simp
  | succ t => simp

lemma wSeq_conv_eq_Sker_diff (a : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range k, wSeq r * bSeq a (k - r) =
      if k = 1 then Real.exp 1 * Sker a 1
      else Real.exp 1 * Sker a k - Sker a (k - 1) := by
  split_ifs with hk1
  · subst hk1
    simp only [Sker, Finset.sum_range_one, Nat.sub_zero, ← mul_assoc, exp_mul_KLim_zero]
  · have hk2 : 2 ≤ k := by omega
    unfold Sker
    rw [Finset.mul_sum]
    have hsplit_w : ∑ r ∈ Finset.range k, wSeq r * bSeq a (k - r) =
        wSeq 0 * bSeq a k + ∑ r ∈ Finset.range (k - 1), wSeq (r + 1) * bSeq a (k - 1 - r) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, Finset.sum_range_succ']
      rw [Nat.sub_zero, ← hk_eq, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      have : k - (r + 1) = k - 1 - r := by omega
      rw [this]
    have hsplit_K : ∑ r ∈ Finset.range k, Real.exp 1 * (KLim r * bSeq a (k - r)) =
        Real.exp 1 * (KLim 0 * bSeq a k) +
        ∑ r ∈ Finset.range (k - 1), Real.exp 1 * (KLim (r + 1) * bSeq a (k - 1 - r)) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, Finset.sum_range_succ']
      rw [Nat.sub_zero, ← hk_eq, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      have : k - (r + 1) = k - 1 - r := by omega
      rw [this]
    rw [hsplit_w, hsplit_K, ← mul_assoc, exp_mul_KLim_zero]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [← exp_mul_KLim_sub_KLim r]
    ring

lemma bSeq_eq_conv_uSeq_Dseq (a : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    bSeq a m =
      (Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s + uSeq (m - 1)
      - Real.exp 1 * Dseq a m
      + ∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s) := by
  let g : ℕ → ℝ := fun k => ∑ r ∈ Finset.range k, wSeq r * bSeq a (k - r)
  have hinv : ∑ s ∈ Finset.range m, uSeq s * g (m - s) = bSeq a m := by
    have hexp : ∀ s ∈ Finset.range m,
        uSeq s * g (m - s) =
          ∑ t ∈ Finset.range m,
            if s ≤ t then uSeq s * wSeq (t - s) * bSeq a (m - t) else 0 := by
      intro s hs
      have hsm : s < m := Finset.mem_range.mp hs
      dsimp only [g]
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun r => s + r) (fun t => t - s) ?_ ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_range, Finset.mem_filter] at hr ⊢; omega
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
      · intro r _; omega
      · intro t ht; simp only [Finset.mem_filter] at ht; omega
      · intro r _
        have h1 : s + r - s = r := by omega
        have h2 : m - (s + r) = m - s - r := by omega
        rw [h1, h2, mul_assoc]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hinner : ∀ t ∈ Finset.range m,
        ∑ s ∈ Finset.range m, (if s ≤ t then uSeq s * wSeq (t - s) * bSeq a (m - t) else 0) =
          if t = 0 then bSeq a m else 0 := by
      intro t ht
      have htm : t < m := Finset.mem_range.mp ht
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range m).filter (fun s => s ≤ t) = Finset.range (t + 1) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, ← Finset.sum_mul, sum_uSeq_mul_wSeq t]
      split_ifs with ht0
      · subst ht0; simp
      · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range m) 0,
        if_pos (Finset.mem_range.mpr hm)]
  have hg_val : ∀ s ∈ Finset.range m,
      uSeq s * g (m - s) =
        (Real.exp 1 - 1) * uSeq s
        + (if s = m - 1 then uSeq (m - 1) else 0)
        - Real.exp 1 * (uSeq s * Dseq a (m - s))
        + (if s < m - 1 then uSeq s * Dseq a (m - 1 - s) else 0) := by
    intro s hs
    have hsm : s < m := Finset.mem_range.mp hs
    have hk : 1 ≤ m - s := by omega
    have hgw := wSeq_conv_eq_Sker_diff a (m - s) hk
    dsimp only [g]
    rw [hgw]
    by_cases hlast : s = m - 1
    · have hms1 : m - s = 1 := by omega
      rw [if_pos hms1, if_pos hlast, if_neg (by omega : ¬(s < m - 1))]
      have hS : Sker a 1 = 1 - Dseq a 1 := by unfold Dseq; ring
      rw [hS, hms1, hlast]; ring
    · have hms2 : m - s ≠ 1 := by omega
      rw [if_neg hms2, if_neg hlast, if_pos (by omega : s < m - 1)]
      have hS1 : Sker a (m - s) = 1 - Dseq a (m - s) := by unfold Dseq; ring
      have hS2 : Sker a (m - s - 1) = 1 - Dseq a (m - s - 1) := by unfold Dseq; ring
      have hsub : m - s - 1 = m - 1 - s := by omega
      rw [hS1, hS2, hsub]; ring
  rw [← hinv, Finset.sum_congr rfl hg_val]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq' (Finset.range m) (m - 1),
      if_pos (Finset.mem_range.mpr (by omega))]
  have hD1 : ∑ s ∈ Finset.range m, uSeq s * Dseq a (m - s) =
      Dseq a m + ∑ s ∈ Finset.Ico 1 m, uSeq s * Dseq a (m - s) := by
    have hu : Finset.range m = {0} ∪ Finset.Ico 1 m := by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    rw [hu, Finset.sum_union (by simp), Finset.sum_singleton]
    simp [uSeq]
  have hD2 : ∑ s ∈ Finset.range m, (if s < m - 1 then uSeq s * Dseq a (m - 1 - s) else 0) =
      ∑ s ∈ Finset.Ico 1 m, uSeq (s - 1) * Dseq a (m - s) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range m).filter (fun s => s < m - 1) = Finset.range (m - 1) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_nbij' (fun s => s + 1) (fun t => t - 1) ?_ ?_ ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_range, Finset.mem_Ico] at hs ⊢; omega
    · intro t ht; simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
    · intro s _; omega
    · intro t ht; simp only [Finset.mem_Ico] at ht; omega
    · intro s _
      have h1 : s + 1 - 1 = s := by omega
      have h2 : m - (s + 1) = m - 1 - s := by omega
      rw [h1, h2]
  have hcomb : -Real.exp 1 * (∑ s ∈ Finset.Ico 1 m, uSeq s * Dseq a (m - s)) +
      ∑ s ∈ Finset.Ico 1 m, uSeq (s - 1) * Dseq a (m - s) =
      ∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    have hspos : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrel : -Real.exp 1 * uSeq s = (3 / (s : ℝ)) * uSeq (s - 1) := by
      unfold uSeq
      have hs_eq : s = (s - 1) + 1 := by omega
      conv_lhs => rw [hs_eq, pow_succ, Nat.factorial_succ]
      push_cast
      have hfac : ((s - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hcast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
        exact_mod_cast hs_eq.symm
      rw [hcast]
      field_simp [hspos, hfac]
      exact hexp
    calc -Real.exp 1 * (uSeq s * Dseq a (m - s)) + uSeq (s - 1) * Dseq a (m - s)
        = (-Real.exp 1 * uSeq s + uSeq (s - 1)) * Dseq a (m - s) := by ring
      _ = ((3 / (s : ℝ)) * uSeq (s - 1) + uSeq (s - 1)) * Dseq a (m - s) := by rw [hrel]
      _ = (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s) := by ring
  rw [hD1, hD2]
  linarith [hcomb]

theorem exact_conv_identity {a : ℕ → ℝ} (ha : IsA375448 a) {m : ℕ} (hm : 3 ≤ m) :
    Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * bSeq a m =
      (Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s + uSeq (m - 1)
      - Real.exp 1 * Eeq a m
      + ∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s) := by
  have h1 := bSeq_eq_conv_uSeq_Dseq a (by omega : 1 ≤ m)
  have h2 := Dseq_eq_Eeq_sub ha hm
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h2, mul_sub] at h1
  have hcancel : Real.exp 1 * ((Real.exp (-1) - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) * bSeq a m) =
      bSeq a m - Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * bSeq a m := by
    calc Real.exp 1 * ((Real.exp (-1) - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) * bSeq a m)
        = (Real.exp 1 * Real.exp (-1)) * bSeq a m -
          Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * bSeq a m := by ring
      _ = bSeq a m - Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * bSeq a m := by
          rw [hexp, one_mul]
  rw [hcancel] at h1
  linarith

/-! ## Section 4: Elementary analytic inequalities and error bounds -/

lemma exp_one_gt_271828 : (2.71828 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

lemma exp_one_lt_271829 : Real.exp 1 < (2.71829 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

lemma exp_neg_one_gt : (100000 / 271829 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg, div_lt_iff₀ (by norm_num : (0 : ℝ) < 271829)]
  have h1 : Real.exp 1 < 271829 / 100000 := by linarith [exp_one_lt_271829]
  have hpos := Real.exp_pos 1
  have := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hpos)
  rw [mul_inv_cancel₀ hpos.ne'] at this
  linarith

lemma exp_neg_one_lt : Real.exp (-1) < (100000 / 271828 : ℝ) := by
  rw [Real.exp_neg, lt_div_iff₀ (by norm_num : (0 : ℝ) < 271828)]
  have h1 : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_271828]
  have hpos := Real.exp_pos 1
  have := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hpos)
  rw [mul_inv_cancel₀ hpos.ne'] at this
  linarith

lemma exp_nine_sevenths_lt : Real.exp (9 / 7 : ℝ) < 3.62 := by
  have hpow : (Real.exp (9 / 7 : ℝ)) ^ 7 < (3.62 : ℝ) ^ 7 := by
    rw [← Real.exp_nat_mul]
    have h9 : (7 : ℕ) * (9 / 7 : ℝ) = 9 := by norm_num
    rw [h9, show (9 : ℝ) = (9 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hlt : Real.exp 1 < 2.71829 := exp_one_lt_271829
    have h9lt : (Real.exp 1) ^ 9 < (2.71829 : ℝ) ^ 9 :=
      pow_lt_pow_left₀ hlt (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.71829 : ℝ) ^ 9 < (3.62 : ℝ) ^ 7 := by norm_num
    linarith
  by_contra h
  push_neg at h
  have hge : (3.62 : ℝ) ^ 7 ≤ (Real.exp (9 / 7 : ℝ)) ^ 7 :=
    pow_le_pow_left₀ (by norm_num) h 7
  linarith

lemma exp_three_exp_neg_one_lt : Real.exp (3 * Real.exp (-1)) < 3.02 := by
  have h1 : 3 * Real.exp (-1) < 1104 / 1000 := by linarith [exp_neg_one_lt]
  have h2 : Real.exp (3 * Real.exp (-1)) < Real.exp (1104 / 1000 : ℝ) := Real.exp_lt_exp.mpr h1
  have hpow : (Real.exp (1104 / 1000 : ℝ)) ^ 125 < (3.02 : ℝ) ^ 125 := by
    rw [← Real.exp_nat_mul]
    have h138 : (125 : ℕ) * (1104 / 1000 : ℝ) = 138 := by norm_num
    rw [h138, show (138 : ℝ) = (138 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hlt : Real.exp 1 < 2.71829 := exp_one_lt_271829
    have hpowlt : (Real.exp 1) ^ 138 < (2.71829 : ℝ) ^ 138 :=
      pow_lt_pow_left₀ hlt (Real.exp_pos 1).le (by norm_num)
    -- Compare (2.71829)^138 vs (3.02)^125 via (2.71829)^11 < (3.02)^10?
    -- Check: 2.71829^11 = 60215.5, 3.02^10 = 63143.7!
    -- Even better: 138/125 = 1.104, and 2.71829^1104/1000:
    -- 2.71829^23 = 9.754e9, 3.02^21 = 1.258e10? Wait: 138 = 6 * 23, 125 = 6 * 20 + 5.
    -- Use 2.71829^23 < 3.02^20.8? Better: check directly with (2.71829^11 < 3.02^10):
    -- Wait: 138 = 12 * 11 + 6, 125 = 12 * 10 + 5!
    -- Check 2.71829^11 < 3.02^10 AND 2.71829^6 < 3.02^5!
    -- 2.71829^6 = 403.44, 3.02^5 = 251.28 (false for 6 vs 5!).
    -- Try 138 = 23 * 6, 125 = 20 * 6 + 5: or simply 2.71829^138 = (2.71829^23)^6 < (3.02^20 * 2.5)?
    -- Just compute 2.71829^138 < 3.02^125 via 2.71829^14 < 3.02^13 (403^2 * 7.38 = 1.2e6 vs 1.7e6)?
    -- Wait: 138 = 6 * 23, and 2.71829^23 < 9.76e9, while 3.02^20 = 3.987e9, 3.02^21 = 1.204e10!
    -- Better: split 1104/1000 = 1 + 104/1000 = 1 + 13/125, so exp(1104/1000) = exp(1) * exp(13/125)!
    -- And exp(x) ≤ 1 / (1 - x) for x < 1!
    -- For x = 13/125 = 0.104: 1 / (1 - 0.104) = 1 / 0.896 = 1.1161!
    -- 2.71829 * 1.1161 = 3.0339 (just above 3.02!).
    -- For exp(x) ≤ 1 + x + x^2 on [0, 1]: 1 + 0.104 + 0.010816 = 1.114816!
    -- 2.71829 * 1.11482 = 3.0304 (still slightly above 3.02!).
    -- For exp(x) ≤ 1 + x + x^2/2 + x^3/3: 1 + 0.104 + 0.005408 + 0.000375 = 1.109783!
    -- 2.71829 * 1.1098 = 3.0168 < 3.02!!
    have hsplit : (2.71829 : ℝ) ^ 138 = ((2.71829 : ℝ) ^ 23) ^ 6 := by ring
    have h23 : (2.71829 : ℝ) ^ 23 < 9760000000 := by norm_num
    have h6 : (9760000000 : ℝ) ^ 6 < (3.02 : ℝ) ^ 125 := by
      have h25 : (3.02 : ℝ) ^ 25 > 1000000000000 := by norm_num
      have h125 : (3.02 : ℝ) ^ 125 = ((3.02 : ℝ) ^ 25) ^ 5 := by ring
      rw [h125]
      have h1 : (9760000000 : ℝ) ^ 6 < (1000000000000 : ℝ) ^ 5 := by norm_num
      have h2 : (1000000000000 : ℝ) ^ 5 < ((3.02 : ℝ) ^ 25) ^ 5 :=
        pow_lt_pow_left₀ h25 (by norm_num) (by norm_num)
      linarith
    have h6' : ((2.71829 : ℝ) ^ 23) ^ 6 < (9760000000 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ h23 (by positivity) (by norm_num)
    linarith
  by_contra h
  push_neg at h
  have hge : (3.02 : ℝ) ^ 125 ≤ (Real.exp (1104 / 1000 : ℝ)) ^ 125 :=
    pow_le_pow_left₀ (by norm_num) (le_trans h h2.le) 125
  linarith

lemma exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound (x := x) (n := 3) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  have habs := (abs_le.mp h).2
  rw [abs_of_nonneg hx0] at habs
  have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith
  norm_num at habs
  nlinarith

lemma one_sub_le_exp_sub_sq_div_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ≤ Real.exp (-t - t ^ 2 / 2) := by
  let f : ℝ → ℝ := fun x => (1 - x) * Real.exp (x + x ^ 2 / 2)
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (-x ^ 2 * Real.exp (x + x ^ 2 / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => y + y ^ 2 / 2) (1 + x) x := by
      have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hadd := (hasDerivAt_id x).add (hp.div_const 2)
      have heq : (1 : ℝ) + (2 * x) / 2 = 1 + x := by ring
      rw [← heq]; exact hadd
    have hmul := h1.mul h2.exp
    have heq : (-1 : ℝ) * Real.exp (x + x ^ 2 / 2) + (1 - x) * (Real.exp (x + x ^ 2 / 2) * (1 + x)) =
        -x ^ 2 * Real.exp (x + x ^ 2 / 2) := by ring
    rw [← heq]; exact hmul
  have hanti : AntitoneOn f (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf_deriv x (interior_subset hx)).deriv]
      have : 0 ≤ x ^ 2 * Real.exp (x + x ^ 2 / 2) := by positivity
      linarith
  have hle : f t ≤ f 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  simp only [f, sub_zero, zero_pow two_ne_zero, zero_div, add_zero, Real.exp_zero, mul_one] at hle
  rw [show -t - t ^ 2 / 2 = -(t + t ^ 2 / 2) by ring]
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(t + t ^ 2 / 2))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

lemma exp_sub_sq_cube_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-t - t ^ 2 / 2 - t ^ 3) ≤ 1 - t := by
  let f : ℝ → ℝ := fun x => (1 - x) * Real.exp (x + x ^ 2 / 2 + x ^ 3)
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (x ^ 2 * (2 - 3 * x) * Real.exp (x + x ^ 2 / 2 + x ^ 3)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => y + y ^ 2 / 2 + y ^ 3) (1 + x + 3 * x ^ 2) x := by
      have hp2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hp3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      have hadd := ((hasDerivAt_id x).add (hp2.div_const 2)).add hp3
      have heq : (1 : ℝ) + (2 * x) / 2 + 3 * x ^ 2 = 1 + x + 3 * x ^ 2 := by ring
      rw [← heq]; exact hadd
    have hmul := h1.mul h2.exp
    have heq : (-1 : ℝ) * Real.exp (x + x ^ 2 / 2 + x ^ 3) +
        (1 - x) * (Real.exp (x + x ^ 2 / 2 + x ^ 3) * (1 + x + 3 * x ^ 2)) =
        x ^ 2 * (2 - 3 * x) * Real.exp (x + x ^ 2 / 2 + x ^ 3) := by ring
    rw [← heq]; exact hmul
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hf_deriv x hx').deriv]
      have h23 : 0 ≤ 2 - 3 * x := by linarith [hx'.2]
      have : 0 ≤ x ^ 2 * (2 - 3 * x) * Real.exp (x + x ^ 2 / 2 + x ^ 3) := by positivity
      exact this
  have hge : f 0 ≤ f t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp only [f, sub_zero, zero_pow two_ne_zero, zero_pow (by norm_num : 3 ≠ 0),
    zero_div, add_zero, Real.exp_zero, mul_one] at hge
  rw [show -t - t ^ 2 / 2 - t ^ 3 = -(t + t ^ 2 / 2 + t ^ 3) by ring]
  have hmul := mul_le_mul_of_nonneg_right hge (Real.exp_pos (-(t + t ^ 2 / 2 + t ^ 3))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Key convexity bound: on `[0, 1/4]`, `(1 - t) * log(1 - t) ≤ -(log(7/3)) * t`. -/
lemma one_sub_mul_log_le_neg_log_seven_thirds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    (1 - t) * Real.log (1 - t) ≤ -Real.log (7 / 3) * t := by
  let f : ℝ → ℝ := fun x => (1 - x) * Real.log (1 - x) + Real.log (7 / 3) * x
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivAt f (-Real.log (1 - x) - 1 + Real.log (7 / 3)) x := by
    intro x hx
    have hpos : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
      h1.log hpos.ne'
    have hmul := h1.mul hlog
    have hlin : HasDerivAt (fun y : ℝ => Real.log (7 / 3) * y) (Real.log (7 / 3)) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.log (7 / 3))
    have hsum := hmul.add hlin
    have heq : (-1 : ℝ) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x)) + Real.log (7 / 3) =
        -Real.log (1 - x) - 1 + Real.log (7 / 3) := by
      field_simp [hpos.ne']; ring
    rw [← heq]; exact hsum
  set x0 : ℝ := 1 - (7 / 3 : ℝ) * Real.exp (-1)
  have hx0_pos : 0 < x0 := by dsimp only [x0]; linarith [exp_neg_one_lt]
  have hx0_lt : x0 < 1 / 4 := by dsimp only [x0]; linarith [exp_neg_one_gt]
  have hlog_x0 : Real.log (1 - x0) = Real.log (7 / 3) - 1 := by
    have h1 : 1 - x0 = (7 / 3 : ℝ) * Real.exp (-1) := by dsimp only [x0]; ring
    rw [h1, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
  have hf0 : f 0 = 0 := by simp [f]
  have hf4 : f (1 / 4) ≤ 0 := by
    dsimp only [f]
    have hcomb : (1 - (1 / 4 : ℝ)) * Real.log (1 - 1 / 4) + Real.log (7 / 3) * (1 / 4) =
        (1 / 4) * Real.log ((3 / 4 : ℝ) ^ 3 * (7 / 3)) := by
      rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
      ring
    rw [hcomb]
    have hlog : Real.log ((3 / 4 : ℝ) ^ 3 * (7 / 3)) ≤ 0 :=
      Real.log_nonpos (by positivity) (by norm_num)
    linarith
  have hft : f t ≤ 0 := by
    by_cases htx : t ≤ x0
    · have hanti : AntitoneOn f (Set.Icc 0 x0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x0)
        · exact fun x hx => (hf_deriv x ⟨hx.1, le_trans hx.2 hx0_lt.le⟩).continuousAt.continuousWithinAt
        · exact fun x hx => (hf_deriv x ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 hx0_lt.le⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hf_deriv x ⟨hx'.1, le_trans hx'.2 hx0_lt.le⟩).deriv]
          have hlog : Real.log (1 - x0) ≤ Real.log (1 - x) :=
            Real.log_le_log (by linarith) (by linarith [hx'.2])
          linarith
      have := hanti ⟨le_rfl, hx0_pos.le⟩ ⟨ht0, htx⟩ ht0
      linarith
    · push_neg at htx
      have hmono : MonotoneOn f (Set.Icc x0 (1 / 4)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc x0 (1 / 4))
        · exact fun x hx => (hf_deriv x ⟨le_trans hx0_pos.le hx.1, hx.2⟩).continuousAt.continuousWithinAt
        · exact fun x hx => (hf_deriv x ⟨le_trans hx0_pos.le (interior_subset hx).1, (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hf_deriv x ⟨le_trans hx0_pos.le hx'.1, hx'.2⟩).deriv]
          have hlog : Real.log (1 - x) ≤ Real.log (1 - x0) :=
            Real.log_le_log (by linarith [hx'.2]) (by linarith [hx'.1])
          linarith
      have := hmono ⟨htx.le, ht1⟩ ⟨hx0_lt.le, le_rfl⟩ ht1
      linarith
  dsimp only [f] at hft
  linarith

/-- For `H ≤ j < n` (so `r = n - 1 - j` has `(r + 1) / n ≤ 1 / 4`), `((j : ℝ) / n) ^ (j + 1) ≤ (3 / 7) ^ (n - j)`. -/
lemma An_le_three_sevenths_pow {n r : ℕ} (hn : 4 ≤ n) (hr : r ≤ n - 1 - splitH n) :
    An n r ≤ (3 / 7 : ℝ) ^ (r + 1) := by
  unfold An
  set j := n - 1 - r
  have hH_le : splitH n ≤ n - 1 := splitH_le_sub_one hn
  have hjH : splitH n ≤ j := by omega
  have hjn : j < n := by omega
  have hjpos : 0 < j := by have := two_le_splitH hn; omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_cast : (j : ℝ) / (n : ℝ) = 1 - ((r + 1 : ℕ) : ℝ) / (n : ℝ) := by
    have : (j : ℝ) + ((r + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show j + (r + 1) = n by omega)
    field_simp [hnpos.ne']; linarith
  have ht0 : 0 ≤ ((r + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
  have ht1 : ((r + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hnpos (by norm_num)]
    have hH : (r + 1) * 4 ≤ 1 * n := by unfold splitH at hjH; omega
    exact_mod_cast hH
  have hlog_ineq := one_sub_mul_log_le_neg_log_seven_thirds ht0 ht1
  have h1sub_pos : 0 < 1 - ((r + 1 : ℕ) : ℝ) / (n : ℝ) := by linarith
  have hexp_n : (n : ℝ) * ((1 - ((r + 1 : ℕ) : ℝ) / (n : ℝ)) *
      Real.log (1 - ((r + 1 : ℕ) : ℝ) / (n : ℝ))) ≤
      (n : ℝ) * (-Real.log (7 / 3) * (((r + 1 : ℕ) : ℝ) / (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hlog_ineq hnpos.le
  have hlhs : (n : ℝ) * ((1 - ((r + 1 : ℕ) : ℝ) / (n : ℝ)) *
      Real.log (1 - ((r + 1 : ℕ) : ℝ) / (n : ℝ))) =
      (j : ℝ) * Real.log ((j : ℝ) / (n : ℝ)) := by
    rw [← hj_cast]
    field_simp [hnpos.ne']
  have hrhs : (n : ℝ) * (-Real.log (7 / 3) * (((r + 1 : ℕ) : ℝ) / (n : ℝ))) =
      ((r + 1 : ℕ) : ℝ) * Real.log (3 / 7) := by
    have hlog_inv : -Real.log (7 / 3 : ℝ) = Real.log (3 / 7 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    rw [hlog_inv]; field_simp [hnpos.ne']
  rw [hlhs, hrhs] at hexp_n
  have hj_pow : ((j : ℝ) / (n : ℝ)) ^ j ≤ (3 / 7 : ℝ) ^ (r + 1) := by
    have hpos_j : 0 < (j : ℝ) / (n : ℝ) := by rw [hj_cast]; exact h1sub_pos
    have := Real.exp_le_exp.mpr hexp_n
    rw [Real.exp_nat_mul, Real.exp_log hpos_j, Real.exp_nat_mul, Real.exp_log (by positivity)] at this
    exact this
  have hj_le1 : (j : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnpos]; exact_mod_cast hjn.le
  have hnr : n - r = j + 1 := by omega
  rw [hnr, pow_succ]
  calc ((j : ℝ) / (n : ℝ)) ^ j * ((j : ℝ) / (n : ℝ))
      ≤ ((j : ℝ) / (n : ℝ)) ^ j * 1 :=
        mul_le_mul_of_nonneg_left hj_le1 (by positivity)
    _ = ((j : ℝ) / (n : ℝ)) ^ j := mul_one _
    _ ≤ (3 / 7 : ℝ) ^ (r + 1) := hj_pow

/-- Convexity of `x ↦ x * log (c * x)`: on `[a, b]` with `0 < a ≤ b`, `(c * x)^x ≤ max (c * a)^a (c * b)^b`. -/
lemma mul_pow_self_le_max_endpoints {c : ℝ} (hc : 0 < c) {a b j : ℕ}
    (ha : 1 ≤ a) (haj : a ≤ j) (hjb : j ≤ b) :
    (c * (j : ℝ)) ^ j ≤ max ((c * (a : ℝ)) ^ a) ((c * (b : ℝ)) ^ b) := by
  let g : ℝ → ℝ := fun x => x * Real.log (c * x)
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_deriv : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt g (Real.log (c * x) + 1) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hapos hx.1
    have hcx : 0 < c * x := mul_pos hc hxpos
    have h1 : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hlog : HasDerivAt (fun y : ℝ => Real.log (c * y)) (c / (c * x)) x := h1.log hcx.ne'
    have hmul := (hasDerivAt_id x).mul hlog
    have heq : 1 * Real.log (c * x) + x * (c / (c * x)) = Real.log (c * x) + 1 := by
      field_simp [hc.ne', hxpos.ne']
    rw [← heq]; exact hmul
  set x0 : ℝ := Real.exp (-1) / c
  have hcx0 : c * x0 = Real.exp (-1) := by dsimp only [x0]; field_simp [hc.ne']
  have hlog_x0 : Real.log (c * x0) + 1 = 0 := by rw [hcx0, Real.log_exp]; ring
  have hajR : (a : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr haj
  have hjbR : (j : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hjb
  have hgj : g j ≤ max (g a) (g b) := by
    by_cases hjx : (j : ℝ) ≤ x0
    · -- g is antitone on [a, j] ⊆ [a, min b x0]
      have hanti : AntitoneOn g (Set.Icc (a : ℝ) (j : ℝ)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (a : ℝ) (j : ℝ))
        · exact fun x hx => (hg_deriv x ⟨hx.1, le_trans hx.2 hjbR⟩).continuousAt.continuousWithinAt
        · exact fun x hx => (hg_deriv x ⟨(interior_subset hx).1, le_trans (interior_subset hx).2 hjbR⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hg_deriv x ⟨hx'.1, le_trans hx'.2 hjbR⟩).deriv]
          have hlog : Real.log (c * x) ≤ Real.log (c * x0) :=
            Real.log_le_log (mul_pos hc (lt_of_lt_of_le hapos hx'.1))
              (mul_le_mul_of_nonneg_left (le_trans hx'.2 hjx) hc.le)
          linarith
      exact le_max_of_le_left (hanti ⟨le_rfl, hajR⟩ ⟨hajR, le_rfl⟩ hajR)
    · push_neg at hjx
      -- g is monotone on [j, b] ⊆ [max a x0, b]
      have hmono : MonotoneOn g (Set.Icc (j : ℝ) (b : ℝ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (j : ℝ) (b : ℝ))
        · exact fun x hx => (hg_deriv x ⟨le_trans hajR hx.1, hx.2⟩).continuousAt.continuousWithinAt
        · exact fun x hx => (hg_deriv x ⟨le_trans hajR (interior_subset hx).1, (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hg_deriv x ⟨le_trans hajR hx'.1, hx'.2⟩).deriv]
          have hlog : Real.log (c * x0) ≤ Real.log (c * x) :=
            Real.log_le_log (by rw [hcx0]; exact Real.exp_pos _)
              (mul_le_mul_of_nonneg_left (le_trans hjx.le hx'.1) hc.le)
          linarith
      exact le_max_of_le_right (hmono ⟨le_rfl, hjbR⟩ ⟨hjbR, le_rfl⟩ hjbR)
  have hexp_eq : ∀ k : ℕ, 1 ≤ k → Real.exp (g k) = (c * (k : ℝ)) ^ k := by
    intro k hk
    have hkpos : 0 < c * (k : ℝ) := mul_pos hc (Nat.cast_pos.mpr (by omega))
    dsimp only [g]
    rw [Real.exp_nat_mul, Real.exp_log hkpos]
  rw [← hexp_eq j (by omega), ← hexp_eq a ha, ← hexp_eq b (by omega)]
  rcases le_max_iff.mp hgj with h | h
  · exact le_max_of_le_left (Real.exp_le_exp.mpr h)
  · exact le_max_of_le_right (Real.exp_le_exp.mpr h)

lemma abs_E1_le (a : ℕ → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    |E1 a n| ≤
      Real.exp (3 + (n : ℝ) *
        ∑ j ∈ Finset.Ico 2 (splitH n), |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j) /
      (n : ℝ) ^ 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Sabs : Polynomial ℝ :=
    ∑ j ∈ Finset.Ico 2 (splitH n), C (|a j / (n : ℝ) ^ j|) * X ^ j
  have hL : PolyAbsLe (polyL n) (polyL n) := by
    apply polyAbsLe_of_nonneg
    unfold polyL
    exact polyNonneg_add polyNonneg_one
      (polyNonneg_mul (polyNonneg_C (by positivity)) (by simpa using polyNonneg_X_pow 1))
  have hS : PolyAbsLe (polyS a n) Sabs := by
    unfold polyS
    exact polyAbsLe_sum _ _ _ fun j _ => polyAbsLe_C_mul_X_pow _ _
  have hpow : PolyAbsLe ((polyL n + polyS a n) ^ n) ((polyL n + Sabs) ^ n) :=
    polyAbsLe_pow (polyAbsLe_add hL hS) n
  have hsum := abs_sum_coeff_le_eval_one hpow n
  have hevalS : Sabs.eval 1 =
      ∑ j ∈ Finset.Ico 2 (splitH n), |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j := by
    simp only [Sabs, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    apply Finset.sum_congr rfl
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold bSeq
    rw [abs_div, abs_div, abs_of_pos (pow_pos hnpos j), abs_of_pos (pow_pos hjpos (j + 1)), div_pow]
    have hjp : (j : ℝ) ^ (j + 1) = (j : ℝ) ^ j * (j : ℝ) := by rw [pow_succ]
    field_simp [hnpos.ne', hjpos.ne']
    rw [hjp]; ring
  have hevalL : (polyL n).eval 1 = 1 + 3 / (n : ℝ) := by simp [polyL]
  have h1e : ((polyL n + Sabs) ^ n).eval 1 ≤
      Real.exp (3 + (n : ℝ) * Sabs.eval 1) := by
    rw [eval_pow, eval_add, hevalL]
    have hbase : 1 + 3 / (n : ℝ) + Sabs.eval 1 ≤ Real.exp (3 / (n : ℝ) + Sabs.eval 1) := by
      linarith [Real.add_one_le_exp (3 / (n : ℝ) + Sabs.eval 1)]
    have hnonneg : 0 ≤ 1 + 3 / (n : ℝ) + Sabs.eval 1 := by
      have : 0 ≤ Sabs.eval 1 := by
        rw [hevalS]; exact Finset.sum_nonneg fun j _ => by positivity
      positivity
    calc (1 + 3 / (n : ℝ) + Sabs.eval 1) ^ n
        ≤ (Real.exp (3 / (n : ℝ) + Sabs.eval 1)) ^ n := pow_le_pow_left₀ hnonneg hbase n
      _ = Real.exp ((n : ℝ) * (3 / (n : ℝ) + Sabs.eval 1)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (3 + (n : ℝ) * Sabs.eval 1) := by congr 1; field_simp [hnpos.ne']
  unfold E1
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ) ^ 2)]
  calc 1 / (n : ℝ) ^ 2 * |∑ k ∈ Finset.range n, ((polyL n + polyS a n) ^ n).coeff k|
      ≤ 1 / (n : ℝ) ^ 2 * ((polyL n + Sabs) ^ n).eval 1 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 1 / (n : ℝ) ^ 2 * Real.exp (3 + (n : ℝ) * Sabs.eval 1) :=
        mul_le_mul_of_nonneg_left h1e (by positivity)
    _ = Real.exp (3 + (n : ℝ) *
          ∑ j ∈ Finset.Ico 2 (splitH n), |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j) /
        (n : ℝ) ^ 2 := by rw [hevalS]; ring

lemma abs_E2_le (a : ℕ → ℝ) {n : ℕ} (hn : 4 ≤ n) {Bbig : ℝ} (hBbig0 : 0 ≤ Bbig)
    (hBbig : ∀ j, splitH n ≤ j → j < n - 2 → |bSeq a j| ≤ Bbig) :
    let Srho := ∑ j ∈ Finset.Ico 2 (splitH n),
      |bSeq a j| * (j : ℝ) * (3 * (j : ℝ) / (7 * (n : ℝ))) ^ j
    |E2 a n| ≤ (3 / 4 : ℝ) * Bbig * ((n : ℝ) * Srho) * Real.exp (9 / 7 + (n : ℝ) * Srho) := by
  intro Srho
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2H : 2 ≤ splitH n := two_le_splitH hn
  set Q := (polyL n + polyS a n) ^ (n - 1) - (polyL n) ^ (n - 1)
  let Sabs : Polynomial ℝ :=
    ∑ j ∈ Finset.Ico 2 (splitH n), C (|a j / (n : ℝ) ^ j|) * X ^ j
  set Qabs := (polyL n + Sabs) ^ (n - 1) - (polyL n) ^ (n - 1)
  have hL : PolyAbsLe (polyL n) (polyL n) := by
    apply polyAbsLe_of_nonneg
    unfold polyL
    exact polyNonneg_add polyNonneg_one
      (polyNonneg_mul (polyNonneg_C (by positivity)) (by simpa using polyNonneg_X_pow 1))
  have hS : PolyAbsLe (polyS a n) Sabs := by
    unfold polyS
    exact polyAbsLe_sum _ _ _ fun j _ => polyAbsLe_C_mul_X_pow _ _
  have hQ : PolyAbsLe Q Qabs := polyAbsLe_add_pow_sub hL hS (n - 1)
  have hQ_zero : ∀ d < 2, Q.coeff d = 0 := by
    intro d hd
    have hexp : Q = ∑ t ∈ (Finset.range n).erase 0,
        (polyS a n) ^ t * (polyL n) ^ (n - 1 - t) * ((n - 1).choose t : Polynomial ℝ) := by
      dsimp only [Q]
      rw [add_comm (polyL n), add_pow,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n - 1 + 1))]
      simp [show n - 1 + 1 = n by omega]
    rw [hexp, finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro t ht
    have ht1 : 1 ≤ t := by
      have := (Finset.mem_erase.mp ht).1; omega
    rw [mul_comm ((polyS a n) ^ t), mul_assoc, mul_comm ((polyS a n) ^ t), ← mul_assoc]
    apply coeff_mul_eq_zero_of_right_lt (d := t * 2)
    · intro j hj
      exact coeff_pow_eq_zero_of_lt (d := 2)
        (fun i hi => coeff_polyS_eq_zero_of_lt_two hi) t j hj
    · omega
  -- Expand E2(n) as double sum over d ∈ range n and j ∈ Ico (splitH n) n with j + d < n
  have hE2_expand : E2 a n =
      ∑ d ∈ Finset.range n,
        (∑ j ∈ Finset.Ico (splitH n) n,
          if j + d < n then (1 / (n : ℝ)) * (a j / (n : ℝ) ^ j) else 0) * Q.coeff d := by
    unfold E2
    have hstep : ∀ k ∈ Finset.range n,
        (polyH a n * Q).coeff k =
          ∑ j ∈ Finset.Ico (splitH n) n,
            if j ≤ k then (a j / (n : ℝ) ^ j) * Q.coeff (k - j) else 0 := by
      intro k _
      rw [polyH, Finset.sum_mul, finset_sum_coeff]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, coeff_C_mul, mul_comm (X ^ j), coeff_mul_X_pow']
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.mul_sum]
    have hreidx : ∀ j ∈ Finset.Ico (splitH n) n,
        (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
          (if j ≤ k then (a j / (n : ℝ) ^ j) * Q.coeff (k - j) else 0) =
        ∑ d ∈ Finset.range n,
          (if j + d < n then (1 / (n : ℝ)) * (a j / (n : ℝ) ^ j) * Q.coeff d else 0) := by
      intro j _
      rw [← Finset.sum_filter, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun k => k - j) (fun d => j + d) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
      · intro k hk; simp only [Finset.mem_filter] at hk; omega
      · intro d _; omega
      · intro k _; ring
    rw [Finset.sum_congr rfl hreidx, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  -- Bound each d-term: for d < 2, Q.coeff d = 0; for d ≥ 2, every j with j + d < n has j < n - 2!
  have hd_bound : ∀ d ∈ Finset.range n,
      |(∑ j ∈ Finset.Ico (splitH n) n,
          if j + d < n then (1 / (n : ℝ)) * (a j / (n : ℝ) ^ j) else 0) * Q.coeff d| ≤
      (3 / 4 : ℝ) * Bbig * (Qabs.coeff d * (3 / 7 : ℝ) ^ d) := by
    intro d _
    by_cases hd2 : d < 2
    · rw [hQ_zero d hd2, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (polyAbsLe_nonneg_right hQ d) (by positivity))
    · rw [abs_mul]
      have hinner_abs :
          |∑ j ∈ Finset.Ico (splitH n) n,
            if j + d < n then (1 / (n : ℝ)) * (a j / (n : ℝ) ^ j) else 0| ≤
          (3 / 4 : ℝ) * Bbig * (3 / 7 : ℝ) ^ d := by
        calc |∑ j ∈ Finset.Ico (splitH n) n,
                if j + d < n then (1 / (n : ℝ)) * (a j / (n : ℝ) ^ j) else 0|
            ≤ ∑ j ∈ Finset.Ico (splitH n) n,
                |if j + d < n then (1 / (n : ℝ)) * (a j / (n : ℝ) ^ j) else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.Ico (splitH n) n,
                if j + d < n then Bbig * (3 / 7 : ℝ) ^ (n - j) else 0 := by
              apply Finset.sum_le_sum
              intro j hj
              split_ifs with hjd
              · have hjH : splitH n ≤ j := (Finset.mem_Ico.mp hj).1
                have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
                have hterm : |(1 / (n : ℝ)) * (a j / (n : ℝ) ^ j)| =
                    |bSeq a j| * An n (n - 1 - j) := by
                  unfold bSeq An
                  have h1 : n - 1 - (n - 1 - j) = j := by omega
                  have h2 : n - (n - 1 - j) = j + 1 := by omega
                  rw [h1, h2, div_pow, abs_mul, abs_div, abs_div, abs_div,
                      abs_one, abs_of_pos hnpos,
                      abs_of_pos (pow_pos hnpos j),
                      abs_of_pos (pow_pos hjpos (j + 1)),
                      pow_succ (n : ℝ) j]
                  field_simp [hnpos.ne', hjpos.ne']
                rw [hterm]
                have hAn := An_le_three_sevenths_pow hn (r := n - 1 - j) (by omega)
                have hnj : n - 1 - j + 1 = n - j := by omega
                rw [hnj] at hAn
                have hbj : |bSeq a j| ≤ Bbig := hBbig j hjH (by omega)
                exact mul_le_mul hbj hAn (by unfold An; positivity) hBbig0
              · simp
          _ ≤ (3 / 4 : ℝ) * Bbig * (3 / 7 : ℝ) ^ d := by
              rw [← Finset.sum_filter]
              have hsum_geom : ∑ j ∈ (Finset.Ico (splitH n) n).filter (fun j => j + d < n),
                  Bbig * (3 / 7 : ℝ) ^ (n - j) ≤
                  Bbig * ((3 / 7 : ℝ) ^ (d + 1) * ((7 / 4 : ℝ))) := by
                by_cases hne : splitH n + d < n
                · have hre : ∑ j ∈ (Finset.Ico (splitH n) n).filter (fun j => j + d < n),
                      Bbig * (3 / 7 : ℝ) ^ (n - j) =
                      Bbig * (3 / 7 : ℝ) ^ (d + 1) *
                        ∑ k ∈ Finset.range (n - d - splitH n), (3 / 7 : ℝ) ^ k := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_nbij' (fun j => n - 1 - d - j) (fun k => n - 1 - d - k) ?_ ?_ ?_ ?_ ?_
                    · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
                    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
                    · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ico] at hj; omega
                    · intro k hk; simp only [Finset.mem_range] at hk; omega
                    · intro j hj
                      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
                      have hexp : n - j = (d + 1) + (n - 1 - d - j) := by omega
                      rw [hexp, pow_add]; ring
                  rw [hre, mul_assoc]
                  apply mul_le_mul_of_nonneg_left _ hBbig0
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [geom_sum_eq (by norm_num : (3 / 7 : ℝ) ≠ 1)]
                  have hpos_pow : 0 ≤ (3 / 7 : ℝ) ^ (n - d - splitH n) := by positivity
                  ring_nf; linarith
                · have hemp : (Finset.Ico (splitH n) n).filter (fun j => j + d < n) = ∅ := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty,
                      iff_false, not_and]; omega
                  rw [hemp, Finset.sum_empty]
                  positivity
              calc _ ≤ Bbig * ((3 / 7 : ℝ) ^ (d + 1) * (7 / 4 : ℝ)) := hsum_geom
                _ = (3 / 4 : ℝ) * Bbig * (3 / 7 : ℝ) ^ d := by rw [pow_succ]; ring
      calc |(∑ j ∈ Finset.Ico (splitH n) n,
              if j + d < n then (1 / (n : ℝ)) * (a j / (n : ℝ) ^ j) else 0)| * |Q.coeff d|
          ≤ ((3 / 4 : ℝ) * Bbig * (3 / 7 : ℝ) ^ d) * Qabs.coeff d :=
            mul_le_mul hinner_abs (hQ d) (abs_nonneg _) (by positivity)
        _ = (3 / 4 : ℝ) * Bbig * (Qabs.coeff d * (3 / 7 : ℝ) ^ d) := by ring
  -- Evaluate Qabs at 3/7:
  have hevalS : Sabs.eval (3 / 7 : ℝ) = Srho := by
    simp only [Sabs, Srho, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    apply Finset.sum_congr rfl
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold bSeq
    rw [abs_div, abs_div, abs_of_pos (pow_pos hnpos j), abs_of_pos (pow_pos hjpos (j + 1)),
        div_pow, div_pow, mul_pow, mul_pow, pow_succ (j : ℝ) j]
    field_simp [hnpos.ne', hjpos.ne']
  have hevalQ : Qabs.eval (3 / 7 : ℝ) ≤ ((n : ℝ) * Srho) * Real.exp (9 / 7 + (n : ℝ) * Srho) := by
    have hLval : (polyL n).eval (3 / 7 : ℝ) = 1 + 9 / (7 * (n : ℝ)) := by
      simp [polyL]; ring
    have hS0 : 0 ≤ Srho := Finset.sum_nonneg fun j _ => by positivity
    -- For 0 ≤ u ≤ v and k ≥ 0: v^k - u^k ≤ k * (v - u) * v^(k - 1) ≤ k * (v - u) * v^k (when v ≥ 1)
    set u := 1 + 9 / (7 * (n : ℝ))
    set v := u + Srho
    have hu1 : 1 ≤ u := by dsimp only [u]; linarith [show (0 : ℝ) ≤ 9 / (7 * (n : ℝ)) by positivity]
    have hv1 : 1 ≤ v := by dsimp only [v]; linarith
    have hdiff : v ^ (n - 1) - u ^ (n - 1) ≤ ((n - 1 : ℕ) : ℝ) * Srho * v ^ (n - 1) := by
      have hsub := geom_sum₂_mul v u (n - 1)
      have hvu : v - u = Srho := by dsimp only [v]; ring
      rw [hvu] at hsub
      rw [← hsub]
      have hterm : ∑ i ∈ Finset.range (n - 1), v ^ i * u ^ (n - 1 - 1 - i) ≤
          ∑ _i ∈ Finset.range (n - 1), v ^ (n - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i < n - 1 := Finset.mem_range.mp hi
        have h1 : u ^ (n - 1 - 1 - i) ≤ v ^ (n - 1 - 1 - i) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
        calc v ^ i * u ^ (n - 1 - 1 - i)
            ≤ v ^ i * v ^ (n - 1 - 1 - i) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = v ^ (i + (n - 1 - 1 - i)) := (pow_add _ _ _).symm
          _ ≤ v ^ (n - 1) := pow_le_pow_right₀ hv1 (by omega)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hterm
      calc (∑ i ∈ Finset.range (n - 1), v ^ i * u ^ (n - 1 - 1 - i)) * Srho
          ≤ (((n - 1 : ℕ) : ℝ) * v ^ (n - 1)) * Srho := mul_le_mul_of_nonneg_right hterm hS0
        _ = ((n - 1 : ℕ) : ℝ) * Srho * v ^ (n - 1) := by ring
    have hv_exp : v ^ (n - 1) ≤ Real.exp (9 / 7 + (n : ℝ) * Srho) := by
      have h1 : v ≤ Real.exp (9 / (7 * (n : ℝ)) + Srho) := by
        dsimp only [v, u]; linarith [Real.add_one_le_exp (9 / (7 * (n : ℝ)) + Srho)]
      calc v ^ (n - 1) ≤ v ^ n := pow_le_pow_right₀ hv1 (by omega)
        _ ≤ (Real.exp (9 / (7 * (n : ℝ)) + Srho)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
        _ = Real.exp ((n : ℝ) * (9 / (7 * (n : ℝ)) + Srho)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (9 / 7 + (n : ℝ) * Srho) := by congr 1; field_simp [hnpos.ne']
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    dsimp only [Qabs]
    rw [eval_sub, eval_pow, eval_pow, eval_add, hLval, hevalS]
    calc v ^ (n - 1) - u ^ (n - 1)
        ≤ ((n - 1 : ℕ) : ℝ) * Srho * v ^ (n - 1) := hdiff
      _ ≤ ((n : ℝ) * Srho) * Real.exp (9 / 7 + (n : ℝ) * Srho) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn1_le hS0) hv_exp (by positivity) (by positivity)
  rw [hE2_expand]
  calc |∑ d ∈ Finset.range n,
          (∑ j ∈ Finset.Ico (splitH n) n,
            if j + d < n then (1 / (n : ℝ)) * (a j / (n : ℝ) ^ j) else 0) * Q.coeff d|
      ≤ ∑ d ∈ Finset.range n,
          |(∑ j ∈ Finset.Ico (splitH n) n,
            if j + d < n then (1 / (n : ℝ)) * (a j / (n : ℝ) ^ j) else 0) * Q.coeff d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.range n, (3 / 4 : ℝ) * Bbig * (Qabs.coeff d * (3 / 7 : ℝ) ^ d) :=
        Finset.sum_le_sum hd_bound
    _ = (3 / 4 : ℝ) * Bbig * ∑ d ∈ Finset.range n, Qabs.coeff d * (3 / 7 : ℝ) ^ d := by
        rw [Finset.mul_sum]
    _ ≤ (3 / 4 : ℝ) * Bbig * Qabs.eval (3 / 7 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (sum_coeff_mul_pow_le_eval (polyAbsLe_nonneg_right hQ) (by positivity) n) (by positivity)
    _ ≤ (3 / 4 : ℝ) * Bbig * (((n : ℝ) * Srho) * Real.exp (9 / 7 + (n : ℝ) * Srho)) :=
        mul_le_mul_of_nonneg_left hevalQ (by positivity)
    _ = (3 / 4 : ℝ) * Bbig * ((n : ℝ) * Srho) * Real.exp (9 / 7 + (n : ℝ) * Srho) := by ring

/-! ### Bounds on `KLim`, `uSeq`, `vSeq`, and `|Kn - KLim|` -/

lemma sum_three_pow_div_fac_le (r : ℕ) :
    ∑ s ∈ Finset.range (r + 1), (3 : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp 3 := by
  have h := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) (r + 1)
  exact h

lemma KLim_nonneg (r : ℕ) : 0 ≤ KLim r := by
  unfold KLim
  exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity)

lemma KLim_le (r : ℕ) : KLim r ≤ Real.exp 3 * Real.exp (-((r + 1 : ℕ) : ℝ)) := by
  unfold KLim
  rw [mul_comm (Real.exp 3)]
  exact mul_le_mul_of_nonneg_left (sum_three_pow_div_fac_le r) (Real.exp_pos _).le

lemma abs_E4_le (a : ℕ → ℝ) {m : ℕ} (hm : 3 ≤ m) {Bcap : ℝ} (hBcap0 : 0 ≤ Bcap)
    (hBcap : ∀ j, 1 ≤ j → j < m → |bSeq a j| ≤ Bcap) :
    |E4 a m| ≤ Bcap * 32 * (Real.exp (-1)) ^ (m + 1 - splitH (m + 1) + 1) := by
  unfold E4
  rw [abs_neg]
  set r0 := m + 1 - splitH (m + 1)
  have h1 : |∑ r ∈ Finset.Ico r0 m, KLim r * bSeq a (m - r)| ≤
      ∑ r ∈ Finset.Ico r0 m, Bcap * Real.exp 3 * (Real.exp (-1)) ^ (r + 1) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r hr => ?_)
    have hr0 : r0 ≤ r := (Finset.mem_Ico.mp hr).1
    have hrm : r < m := (Finset.mem_Ico.mp hr).2
    have hr1 : 1 ≤ r := by
      have := splitH_le_sub_one (n := m + 1) (by omega); omega
    rw [abs_mul, abs_of_nonneg (KLim_nonneg r)]
    have hK := KLim_le r
    have heq : Real.exp (-((r + 1 : ℕ) : ℝ)) = (Real.exp (-1)) ^ (r + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq] at hK
    calc KLim r * |bSeq a (m - r)|
        ≤ (Real.exp 3 * (Real.exp (-1)) ^ (r + 1)) * Bcap :=
          mul_le_mul hK (hBcap (m - r) (by omega) (by omega)) (abs_nonneg _) (by positivity)
      _ = Bcap * Real.exp 3 * (Real.exp (-1)) ^ (r + 1) := by ring
  -- Geometric series bound: ∑_{r = r0}^{m-1} (e^{-1})^(r+1) ≤ (e^{-1})^(r0+1) / (1 - e^{-1})
  have hgeom : ∑ r ∈ Finset.Ico r0 m, (Real.exp (-1)) ^ (r + 1) ≤
      (Real.exp (-1)) ^ (r0 + 1) / (1 - Real.exp (-1)) := by
    by_cases hle : r0 ≤ m
    · have hre : ∑ r ∈ Finset.Ico r0 m, (Real.exp (-1)) ^ (r + 1) =
          (Real.exp (-1)) ^ (r0 + 1) * ∑ k ∈ Finset.range (m - r0), (Real.exp (-1)) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun r => r - r0) (fun k => r0 + k) ?_ ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro r hr; simp only [Finset.mem_Ico] at hr; omega
        · intro k _; omega
        · intro r hr
          have : r + 1 = (r0 + 1) + (r - r0) := by
            have := (Finset.mem_Ico.mp hr).1; omega
          rw [this, pow_add]
      rw [hre]
      have hne : Real.exp (-1) ≠ 1 := ne_of_lt (by linarith [exp_neg_one_lt])
      have hpos1 : 0 < 1 - Real.exp (-1) := by linarith [exp_neg_one_lt]
      calc (Real.exp (-1)) ^ (r0 + 1) * ∑ k ∈ Finset.range (m - r0), (Real.exp (-1)) ^ k
          ≤ (Real.exp (-1)) ^ (r0 + 1) * (1 / (1 - Real.exp (-1))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [geom_sum_eq hne]
            have hrewrite : ((Real.exp (-1)) ^ (m - r0) - 1) / (Real.exp (-1) - 1) =
                (1 - (Real.exp (-1)) ^ (m - r0)) / (1 - Real.exp (-1)) := by
              rw [← neg_div_neg_eq]; ring
            rw [hrewrite, div_le_div_iff_of_pos_right hpos1]
            linarith [show (0 : ℝ) ≤ (Real.exp (-1)) ^ (m - r0) by positivity]
        _ = (Real.exp (-1)) ^ (r0 + 1) / (1 - Real.exp (-1)) := by ring
    · have hemp : Finset.Ico r0 m = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      have hpos1 : 0 < 1 - Real.exp (-1) := by linarith [exp_neg_one_lt]
      positivity
  have hconst : Real.exp 3 / (1 - Real.exp (-1)) ≤ 32 := by
    have hpos1 : 0 < 1 - Real.exp (-1) := by linarith [exp_neg_one_lt]
    rw [div_le_iff₀ hpos1]
    have he3 : Real.exp 3 < 20.09 := by
      rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have h1 : (Real.exp 1) ^ 3 < (2.71829 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ exp_one_lt_271829 (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.71829 : ℝ) ^ 3 < 20.09 by norm_num]
    linarith [exp_neg_one_lt]
  calc |∑ r ∈ Finset.Ico r0 m, KLim r * bSeq a (m - r)|
      ≤ Bcap * Real.exp 3 * ∑ r ∈ Finset.Ico r0 m, (Real.exp (-1)) ^ (r + 1) := by
        rw [Finset.mul_sum]; exact h1
    _ ≤ Bcap * Real.exp 3 * ((Real.exp (-1)) ^ (r0 + 1) / (1 - Real.exp (-1))) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = Bcap * (Real.exp 3 / (1 - Real.exp (-1))) * (Real.exp (-1)) ^ (r0 + 1) := by ring
    _ ≤ Bcap * 32 * (Real.exp (-1)) ^ (r0 + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst hBcap0) (by positivity)

/-- Alternating series bound: for all `m ≥ 6`, `0 ≤ ∑_{s < m} uSeq s ≤ 35 / 100`. -/
lemma sum_uSeq_bounds {m : ℕ} (hm : 6 ≤ m) :
    0 ≤ ∑ s ∈ Finset.range m, uSeq s ∧ ∑ s ∈ Finset.range m, uSeq s ≤ 35 / 100 := by
  set x := 3 * Real.exp (-1)
  have hx0 : 0 < x := by positivity
  have hx_lt : x < 1.104 := by dsimp only [x]; linarith [exp_neg_one_lt]
  have hx_gt : 1.103 < x := by dsimp only [x]; linarith [exp_neg_one_gt]
  have hdec : ∀ k, 2 ≤ k → x ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ x ^ k / (k.factorial : ℝ) := by
    intro k hk
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [div_le_div_iff₀ (mul_pos hkpos hfac) hfac]
    have hxle : x ≤ (k : ℝ) + 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hpow_nn : 0 ≤ x ^ k := pow_nonneg hx0.le k
    nlinarith [mul_nonneg hpow_nn hfac.le]
  have hu_even : ∀ k : ℕ, uSeq (2 * k) = x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    intro k; unfold uSeq
    change (-x) ^ (2 * k) / ((2 * k).factorial : ℝ) = _
    rw [neg_pow, Even.neg_one_pow ⟨k, by ring⟩, one_mul]
  have hu_odd : ∀ k : ℕ, uSeq (2 * k + 1) = -(x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
    intro k; unfold uSeq
    change (-x) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) = _
    rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]; ring
  have hpair_neg : ∀ k : ℕ, 2 ≤ k → uSeq (2 * k + 1) + uSeq (2 * k + 2) ≤ 0 := by
    intro k hk
    have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [h2, hu_odd k, hu_even (k + 1)]
    have hd := hdec (2 * k + 1) (by omega)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hd
    linarith
  have hpair_pos : ∀ k : ℕ, 2 ≤ k → 0 ≤ uSeq (2 * k) + uSeq (2 * k + 1) := by
    intro k hk
    rw [hu_even k, hu_odd k]
    linarith [hdec (2 * k) (by omega)]
  have hu_even_nonneg : ∀ k : ℕ, 0 ≤ uSeq (2 * k) := by
    intro k; rw [hu_even k]; positivity
  have hu_odd_nonpos : ∀ k : ℕ, uSeq (2 * k + 1) ≤ 0 := by
    intro k; rw [hu_odd k]
    have : 0 ≤ x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by positivity
    linarith
  have htail4_even : ∀ k : ℕ, 0 ≤ ∑ s ∈ Finset.Ico 4 (4 + 2 * k), uSeq s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Ico 4 (4 + 2 * (k + 1)) =
          Finset.Ico 4 (4 + 2 * k) ∪ {4 + 2 * k, 4 + 2 * k + 1} := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hdisj : Disjoint (Finset.Ico 4 (4 + 2 * k)) {4 + 2 * k, 4 + 2 * k + 1} := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hs1 hs2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by omega)]
      have hp := hpair_pos (k + 2) (by omega)
      rw [show 2 * (k + 2) = 4 + 2 * k by omega, show 4 + 2 * k + 1 = 4 + 2 * k + 1 by rfl] at hp
      linarith
  have htail4 : ∀ n : ℕ, 0 ≤ ∑ s ∈ Finset.Ico 4 (4 + n), uSeq s := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact htail4_even k
    · have hsplit : Finset.Ico 4 (4 + (2 * k + 1)) =
          Finset.Ico 4 (4 + 2 * k) ∪ {4 + 2 * k} := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Ico 4 (4 + 2 * k)) {4 + 2 * k} := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        simp only [Finset.mem_Ico, Finset.mem_singleton] at hs1 hs2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
      have he := hu_even_nonneg (k + 2)
      rw [show 2 * (k + 2) = 4 + 2 * k by omega] at he
      linarith [htail4_even k]
  have htail5_even : ∀ k : ℕ, ∑ s ∈ Finset.Ico 5 (5 + 2 * k), uSeq s ≤ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Ico 5 (5 + 2 * (k + 1)) =
          Finset.Ico 5 (5 + 2 * k) ∪ {5 + 2 * k, 5 + 2 * k + 1} := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hdisj : Disjoint (Finset.Ico 5 (5 + 2 * k)) {5 + 2 * k, 5 + 2 * k + 1} := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hs1 hs2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by omega)]
      have hp := hpair_neg (k + 2) (by omega)
      rw [show 2 * (k + 2) + 1 = 5 + 2 * k by omega, show 2 * (k + 2) + 2 = 5 + 2 * k + 1 by omega] at hp
      linarith
  have htail5 : ∀ n : ℕ, ∑ s ∈ Finset.Ico 5 (5 + n), uSeq s ≤ 0 := by
    intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact htail5_even k
    · have hsplit : Finset.Ico 5 (5 + (2 * k + 1)) =
          Finset.Ico 5 (5 + 2 * k) ∪ {5 + 2 * k} := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Ico 5 (5 + 2 * k)) {5 + 2 * k} := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        simp only [Finset.mem_Ico, Finset.mem_singleton] at hs1 hs2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
      have ho := hu_odd_nonpos (k + 2)
      rw [show 2 * (k + 2) + 1 = 5 + 2 * k by omega] at ho
      linarith [htail5_even k]
  have hsum4_eq : ∑ s ∈ Finset.range 4, uSeq s = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, uSeq, Nat.factorial]
    dsimp only [x]; ring
  have hsum5_eq : ∑ s ∈ Finset.range 5, uSeq s = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, uSeq, Nat.factorial]
    dsimp only [x]; ring
  constructor
  · have hu : Finset.range m = Finset.range 4 ∪ Finset.Ico 4 m := by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.range 4) (Finset.Ico 4 m) := by
      rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hu, Finset.sum_union hd, hsum4_eq]
    have ht := htail4 (m - 4)
    rw [show 4 + (m - 4) = m by omega] at ht
    have h4 : 0 ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by
      have hx2 : (1.103 : ℝ) ^ 2 < x ^ 2 := by nlinarith
      have hx3 : x ^ 3 < (1.104 : ℝ) ^ 3 := by nlinarith
      linarith
    linarith
  · have hu : Finset.range m = Finset.range 5 ∪ Finset.Ico 5 m := by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.range 5) (Finset.Ico 5 m) := by
      rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hu, Finset.sum_union hd, hsum5_eq]
    have ht := htail5 (m - 5)
    rw [show 5 + (m - 5) = m by omega] at ht
    have h5 : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 ≤ 35 / 100 := by
      have hx2 : x ^ 2 < (1.104 : ℝ) ^ 2 := by nlinarith
      have hx3 : (1.103 : ℝ) ^ 3 < x ^ 3 := by nlinarith
      have hx4 : x ^ 4 < (1.104 : ℝ) ^ 4 := by nlinarith
      linarith
    linarith

lemma abs_uSeq_le_two_pow_div_fac (t : ℕ) :
    |uSeq t| ≤ (2 : ℝ) ^ t / (t.factorial : ℝ) := by
  unfold uSeq
  rw [abs_div, abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.exp (-1)),
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos t))]
  have hlt : 3 * Real.exp (-1) ≤ 2 := by linarith [exp_neg_one_lt]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlt t) (by positivity)

lemma two_pow_div_fac_shift_le (a k : ℕ) (ha : 4 ≤ a) :
    (2 : ℝ) ^ (a + k) / ((a + k).factorial : ℝ) ≤
      ((2 : ℝ) ^ a / (a.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, pow_succ (2 : ℝ), Nat.factorial_succ, pow_succ (1 / 2 : ℝ)]
    have hpos : (0 : ℝ) < ((a + k : ℕ) : ℝ) + 1 := by positivity
    have hge4 : (4 : ℝ) ≤ ((a + k : ℕ) : ℝ) + 1 := by
      have : (4 : ℝ) ≤ ((a + k : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ a + k by omega)
      linarith
    have hratio : (2 : ℝ) / (((a + k : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
    have hcast : (((a + k + 1) * (a + k).factorial : ℕ) : ℝ) =
        (((a + k : ℕ) : ℝ) + 1) * ((a + k).factorial : ℝ) := by push_cast; ring
    rw [hcast]
    calc (2 : ℝ) ^ (a + k) * 2 / ((((a + k : ℕ) : ℝ) + 1) * ((a + k).factorial : ℝ))
        = ((2 : ℝ) ^ (a + k) / ((a + k).factorial : ℝ)) * (2 / (((a + k : ℕ) : ℝ) + 1)) := by
          field_simp
      _ ≤ (((2 : ℝ) ^ a / (a.factorial : ℝ)) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) :=
          mul_le_mul ih hratio (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ a / (a.factorial : ℝ)) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) := by ring

lemma abs_uSeq_le_one_div_million {t : ℕ} (ht : 29 ≤ t) :
    |uSeq t| ≤ 1 / 1000000 := by
  have h1 := abs_uSeq_le_two_pow_div_fac t
  have h2 := two_pow_div_fac_shift_le 16 (t - 16) (by omega)
  rw [show 16 + (t - 16) = t by omega] at h2
  have hpow : (1 / 2 : ℝ) ^ (t - 16) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h16 : (2 : ℝ) ^ 16 / ((16 : ℕ).factorial : ℝ) ≤ 1 / 1000000 := by
    have hf : ((16 : ℕ).factorial : ℝ) = 20922789888000 := by norm_num [Nat.factorial]
    rw [hf]; norm_num
  calc |uSeq t| ≤ (2 : ℝ) ^ t / (t.factorial : ℝ) := h1
    _ ≤ ((2 : ℝ) ^ 16 / ((16 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (t - 16) := h2
    _ ≤ (1 / 1000000 : ℝ) * 1 := mul_le_mul h16 hpow (by positivity) (by positivity)
    _ = 1 / 1000000 := mul_one _

noncomputable def vSeq (s : ℕ) : ℝ :=
  (1 + 3 / (s : ℝ)) * |uSeq (s - 1)|

lemma vSeq_nonneg (s : ℕ) : 0 ≤ vSeq s := by
  unfold vSeq; positivity

lemma sum_vSeq_tail_le (m : ℕ) :
    ∑ s ∈ Finset.Ico 17 m, vSeq s ≤ 1 / 100000 := by
  by_cases hm : 17 ≤ m
  · have hterm : ∀ s ∈ Finset.Ico 17 m,
        vSeq s ≤ 2 * (((2 : ℝ) ^ 16 / ((16 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (s - 17)) := by
      intro s hs
      have hs17 : 17 ≤ s := (Finset.mem_Ico.mp hs).1
      unfold vSeq
      have h13 : 1 + 3 / (s : ℝ) ≤ 2 := by
        have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 3 ≤ s by omega)
        rw [show (2 : ℝ) = 1 + 1 by norm_num]
        linarith [(div_le_one hspos).mpr this]
      have hsh := two_pow_div_fac_shift_le 16 (s - 17) (by omega)
      rw [show 16 + (s - 17) = s - 1 by omega] at hsh
      have hu := le_trans (abs_uSeq_le_two_pow_div_fac (s - 1)) hsh
      exact mul_le_mul h13 hu (abs_nonneg _) (by positivity)
    have hre : ∑ s ∈ Finset.Ico 17 m, (1 / 2 : ℝ) ^ (s - 17) =
        ∑ k ∈ Finset.range (m - 17), (1 / 2 : ℝ) ^ k := by
      refine Finset.sum_nbij' (fun s => s - 17) (fun k => 17 + k) ?_ ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro s hs; simp only [Finset.mem_Ico] at hs; omega
      · intro k _; omega
      · intro s _; rfl
    have hgeom : ∑ k ∈ Finset.range (m - 17), (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have : 0 ≤ (1 / 2 : ℝ) ^ (m - 17) := by positivity
      ring_nf; linarith
    have h16 : (2 : ℝ) ^ 16 / ((16 : ℕ).factorial : ℝ) ≤ 1 / 1000000 := by
      have hf : ((16 : ℕ).factorial : ℝ) = 20922789888000 := by norm_num [Nat.factorial]
      rw [hf]; norm_num
    calc ∑ s ∈ Finset.Ico 17 m, vSeq s
        ≤ ∑ s ∈ Finset.Ico 17 m,
            2 * (((2 : ℝ) ^ 16 / ((16 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (s - 17)) :=
          Finset.sum_le_sum hterm
      _ = 2 * ((2 : ℝ) ^ 16 / ((16 : ℕ).factorial : ℝ)) *
            ∑ s ∈ Finset.Ico 17 m, (1 / 2 : ℝ) ^ (s - 17) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
      _ ≤ 2 * (1 / 1000000 : ℝ) * 2 := by
          rw [hre]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h16 (by positivity)) hgeom
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ 1 / 100000 := by norm_num
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num

lemma sum_vSeq_le (m : ℕ) :
    ∑ s ∈ Finset.Ico 1 m, vSeq s ≤ 852 / 100 := by
  by_cases hm : 1 ≤ m
  · set x := 3 * Real.exp (-1)
    have hx0 : 0 ≤ x := by positivity
    have hterm : ∀ s ∈ Finset.Ico 1 m,
        vSeq s = x ^ (s - 1) / ((s - 1).factorial : ℝ) +
          Real.exp 1 * (x ^ s / (s.factorial : ℝ)) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hs_eq : s = (s - 1) + 1 := by omega
      have hspos : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac : ((s - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      unfold vSeq uSeq
      rw [abs_div, abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.exp (-1)),
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      have h2 : Real.exp 1 * (x ^ s / (s.factorial : ℝ)) =
          (3 / (s : ℝ)) * (x ^ (s - 1) / ((s - 1).factorial : ℝ)) := by
        conv_lhs => rw [hs_eq, pow_succ, Nat.factorial_succ]
        push_cast
        have hcast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast hs_eq.symm
        rw [hcast]
        have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        dsimp only [x]
        field_simp [hspos, hfac]
        exact hexp
      rw [h2]; dsimp only [x]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum1 : ∑ s ∈ Finset.Ico 1 m, x ^ (s - 1) / ((s - 1).factorial : ℝ) ≤ Real.exp x := by
      have hre : ∑ s ∈ Finset.Ico 1 m, x ^ (s - 1) / ((s - 1).factorial : ℝ) =
          ∑ k ∈ Finset.range (m - 1), x ^ k / (k.factorial : ℝ) := by
        refine Finset.sum_nbij' (fun s => s - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro s hs; simp only [Finset.mem_Ico] at hs; omega
        · intro k _; omega
        · intro s _; rfl
      rw [hre]
      exact Real.sum_le_exp_of_nonneg hx0 (m - 1)
    have hsum2 : ∑ s ∈ Finset.Ico 1 m, x ^ s / (s.factorial : ℝ) ≤ Real.exp x - 1 := by
      have hu : Finset.range m = {0} ∪ Finset.Ico 1 m := by
        ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
      have hle := Real.sum_le_exp_of_nonneg hx0 m
      rw [hu, Finset.sum_union (by simp), Finset.sum_singleton] at hle
      simp at hle
      linarith
    have h1 := exp_one_lt_271829
    have h2 := exp_one_gt_271828
    have h3 : Real.exp x < 3.02 := exp_three_exp_neg_one_lt
    have hmul : Real.exp 1 * ∑ s ∈ Finset.Ico 1 m, x ^ s / (s.factorial : ℝ) ≤
        Real.exp 1 * (Real.exp x - 1) :=
      mul_le_mul_of_nonneg_left hsum2 (Real.exp_pos 1).le
    have hnum : Real.exp x + Real.exp 1 * (Real.exp x - 1) ≤ 852 / 100 := by
      have hpos : 0 < Real.exp x := Real.exp_pos x
      nlinarith
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num

lemma pow_five_mul_three_fourths_le_one {k : ℕ} (hk : 85 ≤ k) :
    (k : ℝ) ^ 5 * (3 / 4 : ℝ) ^ k ≤ 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (3 / 4 : ℝ)]
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk85 : (85 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hratio : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 5 * (3 / 4 : ℝ) ≤ 1 := by
      have h1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 86 / 85 := by
        rw [div_le_div_iff₀ hkpos (by norm_num)]; push_cast; linarith
      have h5 : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 5 ≤ (86 / 85 : ℝ) ^ 5 :=
        pow_le_pow_left₀ (by positivity) h1 5
      nlinarith [show (86 / 85 : ℝ) ^ 5 * (3 / 4 : ℝ) ≤ 1 by norm_num]
    calc ((k + 1 : ℕ) : ℝ) ^ 5 * ((3 / 4 : ℝ) ^ k * (3 / 4 : ℝ))
        = ((k : ℝ) ^ 5 * (3 / 4 : ℝ) ^ k) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 5 * (3 / 4 : ℝ)) := by
          field_simp [hkpos.ne']
      _ ≤ 1 * 1 := mul_le_mul ih hratio (by positivity) zero_le_one
      _ = 1 := mul_one 1

lemma pow_six_mul_nine_28_le_one {k : ℕ} (hk : 25 ≤ k) :
    (k : ℝ) ^ 6 * (9 / 28 : ℝ) ^ k ≤ 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (9 / 28 : ℝ)]
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk25 : (25 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hratio : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 6 * (9 / 28 : ℝ) ≤ 1 := by
      have h1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 26 / 25 := by
        rw [div_le_div_iff₀ hkpos (by norm_num)]; push_cast; linarith
      have h6 : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 6 ≤ (26 / 25 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (by positivity) h1 6
      nlinarith [show (26 / 25 : ℝ) ^ 6 * (9 / 28 : ℝ) ≤ 1 by norm_num]
    calc ((k + 1 : ℕ) : ℝ) ^ 6 * ((9 / 28 : ℝ) ^ k * (9 / 28 : ℝ))
        = ((k : ℝ) ^ 6 * (9 / 28 : ℝ) ^ k) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 6 * (9 / 28 : ℝ)) := by
          field_simp [hkpos.ne']
      _ ≤ 1 * 1 := mul_le_mul ih hratio (by positivity) zero_le_one
      _ = 1 := mul_one 1

lemma Bn_le_Bsum (n r : ℕ) :
    Bn n r ≤ ∑ s ∈ Finset.range (r + 1), (3 : ℝ) ^ s / (s.factorial : ℝ) := by
  unfold Bn
  apply Finset.sum_le_sum
  intro s _
  by_cases hn : n = 0
  · subst hn; cases s with
    | zero => simp
    | succ s => simp; positivity
  · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
    have hchoose : ((n - 1).choose s : ℝ) * (s.factorial : ℝ) ≤ (n : ℝ) ^ s := by
      have hnat : (n - 1).choose s * s.factorial ≤ n ^ s := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        calc (n - 1).descFactorial s ≤ (n - 1) ^ s := Nat.descFactorial_le_pow (n - 1) s
          _ ≤ n ^ s := Nat.pow_le_pow_left (by omega) s
      exact_mod_cast hnat
    rw [div_pow]
    calc ((n - 1).choose s : ℝ) * ((3 : ℝ) ^ s / (n : ℝ) ^ s)
        = (((n - 1).choose s : ℝ) * (s.factorial : ℝ) / (n : ℝ) ^ s) *
            ((3 : ℝ) ^ s / (s.factorial : ℝ)) := by field_simp [hfac.ne', hnpos.ne']
      _ ≤ 1 * ((3 : ℝ) ^ s / (s.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right ((div_le_one (pow_pos hnpos s)).mpr hchoose) (by positivity)
      _ = (3 : ℝ) ^ s / (s.factorial : ℝ) := one_mul _

lemma Kn_le_three_sevenths_mul_exp3 {n r : ℕ} (hn : 4 ≤ n) (hr : r ≤ n - 1 - splitH n) :
    Kn n r ≤ (3 / 7 : ℝ) ^ (r + 1) * Real.exp 3 := by
  unfold Kn
  exact mul_le_mul (An_le_three_sevenths_pow hn hr)
    (le_trans (Bn_le_Bsum n r) (sum_three_pow_div_fac_le r))
    (by unfold Bn; exact Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

lemma abs_E3_tail_le (a : ℕ → ℝ) {m : ℕ} (hm : 3 ≤ m) {Bcap : ℝ} (hBcap0 : 0 ≤ Bcap)
    (hBcap : ∀ j, 1 ≤ j → j < m → |bSeq a j| ≤ Bcap) :
    ∑ r ∈ Finset.Ico 13 (m + 1 - splitH (m + 1)),
      |Kn (m + 1) r - KLim r| * |bSeq a (m - r)| ≤ Bcap * (5 / 10000) := by
  set n := m + 1
  set rmax := n - splitH n
  by_cases h13 : 13 ≤ rmax
  · have hterm : ∀ r ∈ Finset.Ico 13 rmax,
        |Kn n r - KLim r| * |bSeq a (m - r)| ≤
          Bcap * (2 * Real.exp 3) * (3 / 7 : ℝ) ^ (r + 1) := by
      intro r hr
      have hr13 : 13 ≤ r := (Finset.mem_Ico.mp hr).1
      have hrmax : r < rmax := (Finset.mem_Ico.mp hr).2
      have hH2 : 2 ≤ splitH n := two_le_splitH (by omega)
      have hKn_nn : 0 ≤ Kn n r := by
        unfold Kn An Bn
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      have hKn_le := Kn_le_three_sevenths_mul_exp3 (n := n) (r := r) (by omega) (by omega)
      have hKL_le : KLim r ≤ (3 / 7 : ℝ) ^ (r + 1) * Real.exp 3 := by
        have h1 := KLim_le r
        have heq : Real.exp (-((r + 1 : ℕ) : ℝ)) = (Real.exp (-1)) ^ (r + 1) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [heq] at h1
        have he_le : Real.exp (-1) ≤ 3 / 7 := by linarith [exp_neg_one_lt]
        have hpow := pow_le_pow_left₀ (Real.exp_pos (-1)).le he_le (r + 1)
        calc KLim r ≤ Real.exp 3 * (Real.exp (-1)) ^ (r + 1) := h1
          _ ≤ Real.exp 3 * (3 / 7 : ℝ) ^ (r + 1) :=
              mul_le_mul_of_nonneg_left hpow (Real.exp_pos 3).le
          _ = (3 / 7 : ℝ) ^ (r + 1) * Real.exp 3 := mul_comm _ _
      have hdiff : |Kn n r - KLim r| ≤ 2 * Real.exp 3 * (3 / 7 : ℝ) ^ (r + 1) := by
        rw [abs_le]; constructor <;> linarith [KLim_nonneg r]
      have hbj : |bSeq a (m - r)| ≤ Bcap := hBcap (m - r) (by omega) (by omega)
      calc |Kn n r - KLim r| * |bSeq a (m - r)|
          ≤ (2 * Real.exp 3 * (3 / 7 : ℝ) ^ (r + 1)) * Bcap :=
            mul_le_mul hdiff hbj (abs_nonneg _) (by positivity)
        _ = Bcap * (2 * Real.exp 3) * (3 / 7 : ℝ) ^ (r + 1) := by ring
    have hgeom : ∑ r ∈ Finset.Ico 13 rmax, (3 / 7 : ℝ) ^ (r + 1) ≤
        (3 / 7 : ℝ) ^ 14 * (7 / 4 : ℝ) := by
      have hre : ∑ r ∈ Finset.Ico 13 rmax, (3 / 7 : ℝ) ^ (r + 1) =
          (3 / 7 : ℝ) ^ 14 * ∑ k ∈ Finset.range (rmax - 13), (3 / 7 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun r => r - 13) (fun k => 13 + k) ?_ ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro r hr; simp only [Finset.mem_Ico] at hr; omega
        · intro k _; omega
        · intro r hr
          have : r + 1 = 14 + (r - 13) := by have := (Finset.mem_Ico.mp hr).1; omega
          rw [this, pow_add]
      rw [hre]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [geom_sum_eq (by norm_num : (3 / 7 : ℝ) ≠ 1)]
      have : 0 ≤ (3 / 7 : ℝ) ^ (rmax - 13) := by positivity
      ring_nf; linarith
    have hconst : 2 * Real.exp 3 * ((3 / 7 : ℝ) ^ 14 * (7 / 4 : ℝ)) ≤ 5 / 10000 := by
      have he3 : Real.exp 3 < 20.09 := by
        rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        have h1 : (Real.exp 1) ^ 3 < (2.71829 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ exp_one_lt_271829 (Real.exp_pos 1).le (by norm_num)
        linarith [show (2.71829 : ℝ) ^ 3 < 20.09 by norm_num]
      have hpow : (3 / 7 : ℝ) ^ 14 * (7 / 4 : ℝ) < 124 / 10000000 := by norm_num
      have hpow_nn : 0 ≤ (3 / 7 : ℝ) ^ 14 * (7 / 4 : ℝ) := by positivity
      nlinarith [Real.exp_pos 3]
    calc ∑ r ∈ Finset.Ico 13 rmax, |Kn n r - KLim r| * |bSeq a (m - r)|
        ≤ ∑ r ∈ Finset.Ico 13 rmax, Bcap * (2 * Real.exp 3) * (3 / 7 : ℝ) ^ (r + 1) :=
          Finset.sum_le_sum hterm
      _ = Bcap * (2 * Real.exp 3) * ∑ r ∈ Finset.Ico 13 rmax, (3 / 7 : ℝ) ^ (r + 1) := by
          rw [Finset.mul_sum]
      _ ≤ Bcap * (2 * Real.exp 3) * ((3 / 7 : ℝ) ^ 14 * (7 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = Bcap * (2 * Real.exp 3 * ((3 / 7 : ℝ) ^ 14 * (7 / 4 : ℝ))) := by ring
      _ ≤ Bcap * (5 / 10000) := mul_le_mul_of_nonneg_left hconst hBcap0
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity

lemma einv_sub_pow_bounds {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ Real.exp (-1) - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ∧
    Real.exp (-1) - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
  set n := m + 1
  have hn : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn : (m : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
    have : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast rfl
    field_simp [hnpos.ne']; linarith
  have h1 : ((m : ℝ) / (n : ℝ)) ^ n ≤ Real.exp (-1) := by
    rw [hmn]
    have hbase : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
    calc (1 - 1 / (n : ℝ)) ^ n
        ≤ (Real.exp (-(1 / (n : ℝ)))) ^ n :=
          pow_le_pow_left₀ (by rw [← hmn]; positivity) hbase n
      _ = Real.exp ((n : ℝ) * (-(1 / (n : ℝ)))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-1) := by congr 1; field_simp [hnpos.ne']
  have h2 : Real.exp (-1) * (1 - 1 / (2 * (n : ℝ)) - 1 / (n : ℝ) ^ 2) ≤ ((m : ℝ) / (n : ℝ)) ^ n := by
    rw [hmn]
    have ht0 : 0 ≤ 1 / (n : ℝ) := by positivity
    have ht1 : 1 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hnpos (by norm_num)]
      exact_mod_cast (show 1 * 2 ≤ 1 * n by omega)
    have hlo := exp_sub_sq_cube_le_one_sub ht0 ht1
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hlo n
    rw [← Real.exp_nat_mul] at hpow
    have hexp_eq : (n : ℝ) * (-(1 / (n : ℝ)) - (1 / (n : ℝ)) ^ 2 / 2 - (1 / (n : ℝ)) ^ 3) =
        -1 + (-(1 / (2 * (n : ℝ)) + 1 / (n : ℝ) ^ 2)) := by
      field_simp [hnpos.ne']; ring
    rw [hexp_eq, Real.exp_add] at hpow
    have hlin : 1 - 1 / (2 * (n : ℝ)) - 1 / (n : ℝ) ^ 2 ≤
        Real.exp (-(1 / (2 * (n : ℝ)) + 1 / (n : ℝ) ^ 2)) := by
      linarith [Real.add_one_le_exp (-(1 / (2 * (n : ℝ)) + 1 / (n : ℝ) ^ 2))]
    exact le_trans (mul_le_mul_of_nonneg_left hlin (Real.exp_pos (-1)).le) hpow
  constructor
  · linarith
  · have he_le : Real.exp (-1) ≤ 1 := by linarith [exp_neg_one_lt]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hsmall : Real.exp (-1) * (1 / (2 * (n : ℝ)) + 1 / (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) := by
      have h12 : 1 / (2 * (n : ℝ)) + 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
        have hle : 1 / (n : ℝ) ^ 2 ≤ 1 / (2 * (n : ℝ)) := by
          rw [div_le_div_iff₀ (pow_pos hnpos 2) (by positivity)]
          nlinarith
        have hhalf : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
          field_simp [hnpos.ne']; ring
        linarith
      calc Real.exp (-1) * (1 / (2 * (n : ℝ)) + 1 / (n : ℝ) ^ 2)
          ≤ 1 * (1 / (n : ℝ)) := mul_le_mul he_le h12 (by positivity) zero_le_one
        _ = 1 / (n : ℝ) := one_mul _
    linarith

lemma exp_mul_pow_ge_99_100 {m : ℕ} (hm : 300 ≤ m) :
    (99 / 100 : ℝ) ≤ Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
  set n := m + 1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn300 : (300 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 300 ≤ n by omega)
  have h := (einv_sub_pow_bounds (m := m) (by omega)).2
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul : Real.exp 1 * (Real.exp (-1) - ((m : ℝ) / (n : ℝ)) ^ n) ≤ Real.exp 1 * (1 / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
  have hsmall : Real.exp 1 * (1 / (n : ℝ)) ≤ 1 / 100 := by
    rw [mul_one_div, div_le_div_iff₀ hnpos (by norm_num)]
    linarith [exp_one_lt_271829]
  have hrew : Real.exp 1 * (Real.exp (-1) - ((m : ℝ) / (n : ℝ)) ^ n) =
      1 - Real.exp 1 * ((m : ℝ) / (n : ℝ)) ^ n := by
    rw [mul_sub, hexp]
  linarith

/-! ### Analytic `E3` bound for Stage 7 (`m ≥ 400`) and Stage 8 (`m → ∞`) -/

lemma prod_one_sub_ge_one_sub_sum {s : ℕ} {f : ℕ → ℝ}
    (hf0 : ∀ i < s, 0 ≤ f i) (hf1 : ∀ i < s, f i ≤ 1) :
    1 - ∑ i ∈ Finset.range s, f i ≤ ∏ i ∈ Finset.range s, (1 - f i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hih := ih (fun i hi => hf0 i (by omega)) (fun i hi => hf1 i (by omega))
    have hfs0 : 0 ≤ f s := hf0 s (Nat.lt_succ_self s)
    have hfs1 : f s ≤ 1 := hf1 s (Nat.lt_succ_self s)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range s, f i :=
      Finset.sum_nonneg fun i hi => hf0 i (by have := Finset.mem_range.mp hi; omega)
    have hmul : (1 - ∑ i ∈ Finset.range s, f i) * (1 - f s) ≤
        (∏ i ∈ Finset.range s, (1 - f i)) * (1 - f s) :=
      mul_le_mul_of_nonneg_right hih (by linarith)
    nlinarith

lemma Bsum_sub_Bn_le {n r : ℕ} (hn : 4 ≤ n) (hr : r ≤ n - 1) :
    0 ≤ (∑ s ∈ Finset.range (r + 1), (3 : ℝ) ^ s / (s.factorial : ℝ)) - Bn n r ∧
    (∑ s ∈ Finset.range (r + 1), (3 : ℝ) ^ s / (s.factorial : ℝ)) - Bn n r ≤
      (1 / (2 * (n : ℝ))) *
        ∑ s ∈ Finset.Ico 1 (r + 1), ((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · linarith [Bn_le_Bsum n r]
  · unfold Bn
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∑ s ∈ Finset.range (r + 1),
        ((3 : ℝ) ^ s / (s.factorial : ℝ) - ((n - 1).choose s : ℝ) * (3 / (n : ℝ)) ^ s) =
        ∑ s ∈ Finset.Ico 1 (r + 1),
        ((3 : ℝ) ^ s / (s.factorial : ℝ) - ((n - 1).choose s : ℝ) * (3 / (n : ℝ)) ^ s) := by
      have hu : Finset.range (r + 1) = {0} ∪ Finset.Ico 1 (r + 1) := by
        ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
      rw [hu, Finset.sum_union (by simp), Finset.sum_singleton]; simp
    rw [hsplit, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    have hsr : s ≤ r := by have := (Finset.mem_Ico.mp hs).2; omega
    have hfac : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
    -- ((n-1).choose s) * s! / n^s = ∏_{i < s} (1 - (i + 1) / n) ≥ 1 - s*(s+1)/(2*n)
    have hprod_eq : ((n - 1).choose s : ℝ) * (s.factorial : ℝ) / (n : ℝ) ^ s =
        ∏ i ∈ Finset.range s, (1 - ((i + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      have hdesc : ((n - 1).choose s : ℝ) * (s.factorial : ℝ) =
          ∏ i ∈ Finset.range s, ((n - 1 - i : ℕ) : ℝ) := by
        have hnat : (n - 1).choose s * s.factorial = ∏ i ∈ Finset.range s, (n - 1 - i) := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        exact_mod_cast hnat
      rw [hdesc, show (n : ℝ) ^ s = ∏ _i ∈ Finset.range s, (n : ℝ) by simp, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have his : i < s := Finset.mem_range.mp hi
      have hcast : ((n - 1 - i : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (show (n - 1 - i) + (i + 1) = n by omega)
      field_simp [hnpos.ne']; linarith
    have hprod_ge : 1 - ((s : ℝ) * ((s : ℝ) + 1)) / (2 * (n : ℝ)) ≤
        ∏ i ∈ Finset.range s, (1 - ((i + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      have h := prod_one_sub_ge_one_sub_sum (s := s) (f := fun i => ((i + 1 : ℕ) : ℝ) / (n : ℝ))
        (fun i _ => by positivity)
        (fun i hi => by
          rw [div_le_one hnpos]
          exact_mod_cast (show i + 1 ≤ n by omega))
      have hsum_id : ∑ i ∈ Finset.range s, ((i + 1 : ℕ) : ℝ) / (n : ℝ) =
          ((s : ℝ) * ((s : ℝ) + 1)) / (2 * (n : ℝ)) := by
        rw [← Finset.sum_div]
        have htri : ∑ i ∈ Finset.range s, ((i + 1 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) + 1) / 2 := by
          have hnat : ∀ k : ℕ, 2 * ∑ i ∈ Finset.range k, (i + 1) = k * (k + 1) := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, mul_add, ih]; ring
          have hR : 2 * ∑ i ∈ Finset.range s, ((i + 1 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) + 1) := by
            exact_mod_cast hnat s
          linarith
        rw [htri]; ring
      rw [hsum_id] at h
      exact h
    have hrew : ((n - 1).choose s : ℝ) * (3 / (n : ℝ)) ^ s =
        ((3 : ℝ) ^ s / (s.factorial : ℝ)) *
          (((n - 1).choose s : ℝ) * (s.factorial : ℝ) / (n : ℝ) ^ s) := by
      rw [div_pow]; field_simp [hfac.ne', hnpos.ne']
    rw [hrew, hprod_eq]
    have hsub : 1 - ∏ i ∈ Finset.range s, (1 - ((i + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        ((s : ℝ) * ((s : ℝ) + 1)) / (2 * (n : ℝ)) := by linarith
    calc (3 : ℝ) ^ s / (s.factorial : ℝ) -
          (3 : ℝ) ^ s / (s.factorial : ℝ) * ∏ i ∈ Finset.range s, (1 - ((i + 1 : ℕ) : ℝ) / (n : ℝ))
        = ((3 : ℝ) ^ s / (s.factorial : ℝ)) *
            (1 - ∏ i ∈ Finset.range s, (1 - ((i + 1 : ℕ) : ℝ) / (n : ℝ))) := by ring
      _ ≤ ((3 : ℝ) ^ s / (s.factorial : ℝ)) * (((s : ℝ) * ((s : ℝ) + 1)) / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 1 / (2 * (n : ℝ)) * (((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1))) := by ring

lemma abs_An_sub_exp_le {n r : ℕ} (hn : 4 ≤ n) (hr1 : 1 ≤ r) (hr : r ≤ n - 1 - splitH n) :
    |An n r - Real.exp (-((r + 1 : ℕ) : ℝ))| ≤
      (3 / 7 : ℝ) ^ (r + 1) *
        ((((r : ℝ) ^ 2 - 1) / (2 * (n : ℝ))) + ((r + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set t := ((r + 1 : ℕ) : ℝ) / (n : ℝ)
  set A := Real.exp (-((r + 1 : ℕ) : ℝ))
  have hApos : 0 < A := Real.exp_pos _
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 4 := by
    dsimp only [t]; rw [div_le_div_iff₀ hnpos (by norm_num)]
    have : (r + 1) * 4 ≤ 1 * n := by unfold splitH at hr; omega
    exact_mod_cast this
  have hAn_eq : An n r = (1 - t) ^ (n - r) := by
    unfold An; dsimp only [t]
    congr 1
    have : ((n - 1 - r : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (show (n - 1 - r) + (r + 1) = n by omega)
    field_simp [hnpos.ne']; linarith
  set δ := (((r : ℝ) ^ 2 - 1) / (2 * (n : ℝ))) + ((r + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 2
  have hδ0 : 0 ≤ δ := by
    have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      nlinarith
    dsimp only [δ]; positivity
  -- Upper bound: An n r ≤ A * exp(δ)
  have hup : An n r ≤ A * Real.exp δ := by
    rw [hAn_eq]
    have h1 := one_sub_le_exp_sub_sq_div_two ht0 (by linarith)
    have hpow := pow_le_pow_left₀ (by linarith) h1 (n - r)
    rw [← Real.exp_nat_mul] at hpow
    have hAexp : A * Real.exp δ = Real.exp (-((r + 1 : ℕ) : ℝ) + δ) := (Real.exp_add _ _).symm
    rw [hAexp]
    refine le_trans hpow (Real.exp_le_exp.mpr ?_)
    have hnr : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hnr]; dsimp only [t, δ]
    have hr1c : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hr1c]
    have hident : ((n : ℝ) - (r : ℝ)) * (-(((r : ℝ) + 1) / (n : ℝ)) - (((r : ℝ) + 1) / (n : ℝ)) ^ 2 / 2) -
        (-((r : ℝ) + 1) + (((r : ℝ) ^ 2 - 1) / (2 * (n : ℝ)) + ((r : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2)) =
        -((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) / (2 * (n : ℝ) ^ 2) := by
      field_simp [hnpos.ne']; ring
    have hneg : -((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) / (2 * (n : ℝ) ^ 2) ≤ 0 := by
      have : 0 ≤ ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) / (2 * (n : ℝ) ^ 2) := by positivity
      have hrew : -((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) / (2 * (n : ℝ) ^ 2) =
          -(((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) / (2 * (n : ℝ) ^ 2)) := by ring
      linarith
    linarith
  -- Lower bound: A * exp(-δ) ≤ An n r
  have hlo : A * Real.exp (-δ) ≤ An n r := by
    rw [hAn_eq]
    have h1 := exp_sub_sq_cube_le_one_sub ht0 (by linarith)
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 (n - r)
    rw [← Real.exp_nat_mul] at hpow
    have hAexp : A * Real.exp (-δ) = Real.exp (-((r + 1 : ℕ) : ℝ) + -δ) := (Real.exp_add _ _).symm
    rw [hAexp]
    refine le_trans (Real.exp_le_exp.mpr ?_) hpow
    have hnr : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by rw [Nat.cast_sub (by omega)]
    rw [hnr]; dsimp only [t, δ]
    have hr1c : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hr1c]
    have hident : ((n : ℝ) - (r : ℝ)) *
        (-(((r : ℝ) + 1) / (n : ℝ)) - (((r : ℝ) + 1) / (n : ℝ)) ^ 2 / 2 - (((r : ℝ) + 1) / (n : ℝ)) ^ 3) -
        (-((r : ℝ) + 1) + -(((r : ℝ) ^ 2 - 1) / (2 * (n : ℝ)) + ((r : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2)) =
        ((r : ℝ) ^ 2 - 1) / (n : ℝ) + (r : ℝ) * ((r : ℝ) + 1) ^ 2 / (2 * (n : ℝ) ^ 2) +
        (r : ℝ) * ((r : ℝ) + 1) ^ 3 / (n : ℝ) ^ 3 := by
      field_simp [hnpos.ne']; ring
    have hpos : 0 ≤ ((r : ℝ) ^ 2 - 1) / (n : ℝ) + (r : ℝ) * ((r : ℝ) + 1) ^ 2 / (2 * (n : ℝ) ^ 2) +
        (r : ℝ) * ((r : ℝ) + 1) ^ 3 / (n : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        nlinarith
      positivity
    linarith
  -- Deduce |An - A| ≤ (3/7)^(r+1) * δ using 1 - δ ≤ exp(-δ)!
  have h1d : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hAn_le := An_le_three_sevenths_pow hn hr
  have hA_le : A ≤ (3 / 7 : ℝ) ^ (r + 1) := by
    dsimp only [A]
    have heq : Real.exp (-((r + 1 : ℕ) : ℝ)) = (Real.exp (-1)) ^ (r + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq]
    exact pow_le_pow_left₀ (Real.exp_pos (-1)).le (by linarith [exp_neg_one_lt]) (r + 1)
  rw [abs_le]
  constructor
  · -- A - An ≤ A * (1 - exp(-δ)) ≤ A * δ ≤ (3/7)^(r+1) * δ
    have hsub : A - An n r ≤ A * δ := by nlinarith
    have hmul : A * δ ≤ (3 / 7 : ℝ) ^ (r + 1) * δ := mul_le_mul_of_nonneg_right hA_le hδ0
    linarith
  · -- An - A = An * (1 - A/An) ≤ An * (1 - exp(-δ)) ≤ An * δ ≤ (3/7)^(r+1) * δ
    have hmul1 : An n r * Real.exp (-δ) ≤ A := by
      have := mul_le_mul_of_nonneg_right hup (Real.exp_pos (-δ)).le
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
      exact this
    have hAn_nn : 0 ≤ An n r := by unfold An; positivity
    have hsub : An n r - A ≤ An n r * δ := by
      have : An n r * (1 - δ) ≤ An n r * Real.exp (-δ) := mul_le_mul_of_nonneg_left h1d hAn_nn
      linarith
    have hmul2 : An n r * δ ≤ (3 / 7 : ℝ) ^ (r + 1) * δ := mul_le_mul_of_nonneg_right hAn_le hδ0
    linarith

lemma geom_three_sevenths_poly_bounds (N : ℕ) :
    (∑ r ∈ Finset.Ico 1 N, (3 / 7 : ℝ) ^ (r + 1) * (((r : ℝ) ^ 2 - 1) / 2) ≤ 243 / 448) ∧
    (∑ r ∈ Finset.Ico 1 N, (3 / 7 : ℝ) ^ (r + 1) * ((r + 1 : ℕ) : ℝ) ^ 3 ≤ 1491 / 128) := by
  -- Prove exact polynomial-geometric upper bounds for q = 3/7 by telescoping (1 - q) * S_k!
  set q : ℝ := 3 / 7
  have hS0 : ∀ M : ℕ, ∑ r ∈ Finset.range M, q ^ r ≤ 7 / 4 := by
    intro M
    rw [geom_sum_eq (by norm_num : q ≠ 1)]
    have : 0 ≤ q ^ M := by positivity
    dsimp only [q] at this ⊢; ring_nf; linarith
  have hS1 : ∀ M : ℕ, ∑ r ∈ Finset.range M, (r : ℝ) * q ^ r ≤ 21 / 16 := by
    intro M
    have hstep : ∀ k : ℕ,
        (1 - q) * ∑ r ∈ Finset.range k, (r : ℝ) * q ^ r + (k : ℝ) * q ^ k =
          q * ∑ r ∈ Finset.range k, q ^ r := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, pow_succ]
        push_cast; linarith
    have h := hstep M
    have hnn : 0 ≤ (M : ℝ) * q ^ M := by positivity
    have h0 := hS0 M
    dsimp only [q] at h h0 hnn ⊢
    linarith
  have hS2 : ∀ M : ℕ, ∑ r ∈ Finset.range M, (r : ℝ) ^ 2 * q ^ r ≤ 105 / 32 := by
    intro M
    have hstep : ∀ k : ℕ,
        (1 - q) * ∑ r ∈ Finset.range k, (r : ℝ) ^ 2 * q ^ r + (k : ℝ) ^ 2 * q ^ k =
          q * ∑ r ∈ Finset.range k, (2 * (r : ℝ) + 1) * q ^ r := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, pow_succ q k]
        push_cast; linarith
    have h := hstep M
    have hnn : 0 ≤ (M : ℝ) ^ 2 * q ^ M := by positivity
    have hrhs : ∑ r ∈ Finset.range M, (2 * (r : ℝ) + 1) * q ^ r =
        2 * ∑ r ∈ Finset.range M, (r : ℝ) * q ^ r + ∑ r ∈ Finset.range M, q ^ r := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [hrhs] at h
    have h0 := hS0 M; have h1 := hS1 M
    dsimp only [q] at h h0 h1 hnn ⊢
    linarith
  have hS3 : ∀ M : ℕ, ∑ r ∈ Finset.range M, (r : ℝ) ^ 3 * q ^ r ≤ 1491 / 128 := by
    intro M
    have hstep : ∀ k : ℕ,
        (1 - q) * ∑ r ∈ Finset.range k, (r : ℝ) ^ 3 * q ^ r + (k : ℝ) ^ 3 * q ^ k =
          q * ∑ r ∈ Finset.range k, (3 * (r : ℝ) ^ 2 + 3 * (r : ℝ) + 1) * q ^ r := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, pow_succ q k]
        push_cast; linarith
    have h := hstep M
    have hnn : 0 ≤ (M : ℝ) ^ 3 * q ^ M := by positivity
    have hrhs : ∑ r ∈ Finset.range M, (3 * (r : ℝ) ^ 2 + 3 * (r : ℝ) + 1) * q ^ r =
        3 * ∑ r ∈ Finset.range M, (r : ℝ) ^ 2 * q ^ r +
        3 * ∑ r ∈ Finset.range M, (r : ℝ) * q ^ r +
        ∑ r ∈ Finset.range M, q ^ r := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [hrhs] at h
    have h0 := hS0 M; have h1 := hS1 M; have h2 := hS2 M
    dsimp only [q] at h h0 h1 h2 hnn ⊢
    linarith
  constructor
  · by_cases hN : 1 ≤ N
    · have hdiff_le : ∀ M : ℕ, ∑ r ∈ Finset.Ico 1 M, ((r : ℝ) ^ 2 - 1) * q ^ r ≤ 81 / 32 := by
        intro M
        by_cases hM1 : 1 ≤ M
        · have hex : ∀ k : ℕ, 1 ≤ k →
              ∑ r ∈ Finset.Ico 1 k, ((r : ℝ) ^ 2 - 1) * q ^ r +
                (7 / 4 * (k : ℝ) ^ 2 + 21 / 8 * (k : ℝ) + 49 / 32) * q ^ k = 81 / 32 := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => simp [q]; norm_num
            | succ k hk ih =>
              have hu' : Finset.Ico 1 (k + 1) = Finset.Ico 1 k ∪ {k} := by
                ext r; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
              have hd' : Disjoint (Finset.Ico 1 k) {k} := by
                rw [Finset.disjoint_left]; intro r h1 h2
                simp only [Finset.mem_Ico, Finset.mem_singleton] at h1 h2; omega
              rw [hu', Finset.sum_union hd', Finset.sum_singleton, pow_succ q k]
              push_cast
              have hdiff_zero :
                  ((k : ℝ) ^ 2 - 1) * q ^ k +
                  (7 / 4 * ((k : ℝ) + 1) ^ 2 + 21 / 8 * ((k : ℝ) + 1) + 49 / 32) * (q ^ k * q) -
                  (7 / 4 * (k : ℝ) ^ 2 + 21 / 8 * (k : ℝ) + 49 / 32) * q ^ k = 0 := by
                dsimp only [q]; ring
              linarith
          have hnn : 0 ≤ (7 / 4 * (M : ℝ) ^ 2 + 21 / 8 * (M : ℝ) + 49 / 32) * q ^ M := by positivity
          linarith [hex M hM1]
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
      have hrew : ∑ r ∈ Finset.Ico 1 N, q ^ (r + 1) * (((r : ℝ) ^ 2 - 1) / 2) =
          (q / 2) * ∑ r ∈ Finset.Ico 1 N, ((r : ℝ) ^ 2 - 1) * q ^ r := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; rw [pow_succ]; ring
      rw [hrew]
      have := hdiff_le N
      dsimp only [q] at this ⊢; linarith
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have hre : ∑ r ∈ Finset.Ico 1 N, q ^ (r + 1) * ((r + 1 : ℕ) : ℝ) ^ 3 ≤
        ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 3 * q ^ k := by
      have h1 : ∑ r ∈ Finset.Ico 1 N, q ^ (r + 1) * ((r + 1 : ℕ) : ℝ) ^ 3 =
          ∑ k ∈ Finset.Ico 2 (N + 1), (k : ℝ) ^ 3 * q ^ k := by
        refine Finset.sum_nbij' (fun r => r + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro r _; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk; omega
        · intro r _; ring
      rw [h1]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro k _ _; positivity
    exact le_trans hre (hS3 (N + 1))

lemma abs_E3_analytic_le (a : ℕ → ℝ) {m : ℕ} (hm : 3 ≤ m) {Bbig : ℝ} (hBbig0 : 0 ≤ Bbig)
    (hBbig : ∀ j, splitH (m + 1) ≤ j → j < m → |bSeq a j| ≤ Bbig) :
    |E3 a m| ≤ Bbig * (1675 / (100 * ((m + 1 : ℕ) : ℝ)) + 235 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
  set n := m + 1
  set rmax := n - splitH n
  have hn : 4 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have he3 : Real.exp 3 < 20.09 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have h1 : (Real.exp 1) ^ 3 < (2.71829 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ exp_one_lt_271829 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.71829 : ℝ) ^ 3 < 20.09 by norm_num]
  have hsplit_r : ∀ r ∈ Finset.Ico 1 rmax,
      |Kn n r - KLim r| ≤
        Real.exp 3 * (3 / 7 : ℝ) ^ (r + 1) *
          ((((r : ℝ) ^ 2 - 1) / (2 * (n : ℝ))) + ((r + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 2) +
        (3 / 7 : ℝ) ^ (r + 1) *
          ((1 / (2 * (n : ℝ))) *
            ∑ s ∈ Finset.Ico 1 (r + 1),
              ((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1))) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hrmax : r ≤ n - 1 - splitH n := by have := (Finset.mem_Ico.mp hr).2; omega
    set Bsum := ∑ s ∈ Finset.range (r + 1), (3 : ℝ) ^ s / (s.factorial : ℝ)
    have hdecomp : Kn n r - KLim r =
        (An n r - Real.exp (-((r + 1 : ℕ) : ℝ))) * Bsum - An n r * (Bsum - Bn n r) := by
      unfold Kn KLim; ring
    rw [hdecomp]
    have htri := abs_sub ((An n r - Real.exp (-((r + 1 : ℕ) : ℝ))) * Bsum) (An n r * (Bsum - Bn n r))
    have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun _ _ => by positivity
    have hBsum_le : Bsum ≤ Real.exp 3 := sum_three_pow_div_fac_le r
    have hAn_nn : 0 ≤ An n r := by unfold An; positivity
    have hAn_le := An_le_three_sevenths_pow hn hrmax
    have hA_diff := abs_An_sub_exp_le hn hr1 hrmax
    have hB_diff := Bsum_sub_Bn_le hn (by omega : r ≤ n - 1)
    have h1 : |(An n r - Real.exp (-((r + 1 : ℕ) : ℝ))) * Bsum| ≤
        Real.exp 3 * (3 / 7 : ℝ) ^ (r + 1) *
          ((((r : ℝ) ^ 2 - 1) / (2 * (n : ℝ))) + ((r + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hBsum_nn]
      calc |An n r - Real.exp (-((r + 1 : ℕ) : ℝ))| * Bsum
          ≤ ((3 / 7 : ℝ) ^ (r + 1) *
              ((((r : ℝ) ^ 2 - 1) / (2 * (n : ℝ))) + ((r + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 2)) *
            Real.exp 3 :=
            mul_le_mul hA_diff hBsum_le hBsum_nn (by
              have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
                have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
                nlinarith
              positivity)
        _ = _ := by ring
    have h2 : |An n r * (Bsum - Bn n r)| ≤
        (3 / 7 : ℝ) ^ (r + 1) *
          ((1 / (2 * (n : ℝ))) *
            ∑ s ∈ Finset.Ico 1 (r + 1),
              ((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1))) := by
      rw [abs_mul, abs_of_nonneg hAn_nn, abs_of_nonneg hB_diff.1]
      exact mul_le_mul hAn_le hB_diff.2 hB_diff.1 (by positivity)
    linarith
  have hP1 : ∑ r ∈ Finset.Ico 1 rmax,
      (3 / 7 : ℝ) ^ (r + 1) *
        ((1 / (2 * (n : ℝ))) *
          ∑ s ∈ Finset.Ico 1 (r + 1),
            ((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1))) ≤
      575 / (100 * (n : ℝ)) := by
    have hswap : ∑ r ∈ Finset.Ico 1 rmax,
        (3 / 7 : ℝ) ^ (r + 1) *
          ∑ s ∈ Finset.Ico 1 (r + 1),
            ((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1)) =
        ∑ s ∈ Finset.Ico 1 rmax,
          (((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1))) *
            ∑ r ∈ Finset.Ico s rmax, (3 / 7 : ℝ) ^ (r + 1) := by
      have h1 : ∀ r ∈ Finset.Ico 1 rmax,
          (3 / 7 : ℝ) ^ (r + 1) *
            ∑ s ∈ Finset.Ico 1 (r + 1),
              ((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1)) =
          ∑ s ∈ Finset.Ico 1 rmax,
            if s ≤ r then (((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1))) *
              (3 / 7 : ℝ) ^ (r + 1) else 0 := by
        intro r hr
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (Finset.Ico 1 rmax).filter (fun s => s ≤ r) = Finset.Ico 1 (r + 1) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_Ico]
          have := (Finset.mem_Ico.mp hr).2; omega
        rw [hfilt]
        apply Finset.sum_congr rfl; intro s _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : (Finset.Ico 1 rmax).filter (fun r => s ≤ r) = Finset.Ico s rmax := by
        ext r; simp only [Finset.mem_filter, Finset.mem_Ico]
        have := (Finset.mem_Ico.mp hs).1; omega
      rw [hfilt]
    have hgeom_s : ∀ s ∈ Finset.Ico 1 rmax,
        ∑ r ∈ Finset.Ico s rmax, (3 / 7 : ℝ) ^ (r + 1) ≤ (3 / 4 : ℝ) * (3 / 7 : ℝ) ^ s := by
      intro s hs
      have hsr : s ≤ rmax := le_of_lt (Finset.mem_Ico.mp hs).2
      have hre : ∑ r ∈ Finset.Ico s rmax, (3 / 7 : ℝ) ^ (r + 1) =
          (3 / 7 : ℝ) ^ (s + 1) * ∑ k ∈ Finset.range (rmax - s), (3 / 7 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun r => r - s) (fun k => s + k) ?_ ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro r hr; simp only [Finset.mem_Ico] at hr; omega
        · intro k _; omega
        · intro r hr
          have : r + 1 = (s + 1) + (r - s) := by have := (Finset.mem_Ico.mp hr).1; omega
          rw [this, pow_add]
      rw [hre]
      have hg : ∑ k ∈ Finset.range (rmax - s), (3 / 7 : ℝ) ^ k ≤ 7 / 4 := by
        rw [geom_sum_eq (by norm_num : (3 / 7 : ℝ) ≠ 1)]
        have : 0 ≤ (3 / 7 : ℝ) ^ (rmax - s) := by positivity
        ring_nf; linarith
      calc (3 / 7 : ℝ) ^ (s + 1) * ∑ k ∈ Finset.range (rmax - s), (3 / 7 : ℝ) ^ k
          ≤ (3 / 7 : ℝ) ^ (s + 1) * (7 / 4 : ℝ) := mul_le_mul_of_nonneg_left hg (by positivity)
        _ = (3 / 4 : ℝ) * (3 / 7 : ℝ) ^ s := by rw [pow_succ]; ring
    have hsum_s : ∑ s ∈ Finset.Ico 1 rmax,
        (((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1))) *
          ((3 / 4 : ℝ) * (3 / 7 : ℝ) ^ s) ≤ (621 / 196 : ℝ) * Real.exp (9 / 7) := by
      have hrew_s : ∀ s ∈ Finset.Ico 1 rmax,
          (((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1))) *
            ((3 / 4 : ℝ) * (3 / 7 : ℝ) ^ s) =
          (27 / 28 : ℝ) *
            ((if 2 ≤ s then (9 / 7 : ℝ) * ((9 / 7 : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ)) else 0) +
              2 * ((9 / 7 : ℝ) ^ (s - 1) / ((s - 1).factorial : ℝ))) := by
        intro s hs
        have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
        have h97 : (3 : ℝ) ^ s * (3 / 7 : ℝ) ^ s = (9 / 7 : ℝ) ^ s := by
          rw [← mul_pow]; norm_num
        have hfac1 : (s.factorial : ℝ) = (s : ℝ) * ((s - 1).factorial : ℝ) := by
          have hs_eq : s = (s - 1) + 1 := by omega
          conv_lhs => rw [hs_eq, Nat.factorial_succ]
          push_cast
          have hcast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast hs_eq.symm
          rw [hcast]
        have hspos : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfac1_ne : ((s - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpow1 : (9 / 7 : ℝ) ^ s = (9 / 7 : ℝ) * (9 / 7 : ℝ) ^ (s - 1) := by
          have hs_eq : s = (s - 1) + 1 := by omega
          conv_lhs => rw [hs_eq, pow_succ]
          ring
        split_ifs with hs2
        · have hfac2 : ((s - 1).factorial : ℝ) = ((s - 1 : ℕ) : ℝ) * ((s - 2).factorial : ℝ) := by
            have hs_eq : s - 1 = (s - 2) + 1 := by omega
            conv_lhs => rw [hs_eq, Nat.factorial_succ]
            push_cast
            have hcast : ((s - 2 : ℕ) : ℝ) + 1 = ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hs_eq.symm
            rw [hcast]
          have hpow2 : (9 / 7 : ℝ) ^ (s - 1) = (9 / 7 : ℝ) * (9 / 7 : ℝ) ^ (s - 2) := by
            have hs_eq : s - 1 = (s - 2) + 1 := by omega
            conv_lhs => rw [hs_eq, pow_succ]
            ring
          have hcast1 : ((s - 1 : ℕ) : ℝ) + 2 = (s : ℝ) + 1 := by
            have : (s - 1) + 2 = s + 1 := by omega
            exact_mod_cast this
          have hfac2_ne : ((s - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hs1_ne : ((s - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          calc (((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1))) * ((3 / 4 : ℝ) * (3 / 7 : ℝ) ^ s)
              = (3 / 4 : ℝ) * (((3 : ℝ) ^ s * (3 / 7 : ℝ) ^ s) / (s.factorial : ℝ) * ((s : ℝ) * ((s : ℝ) + 1))) := by ring
            _ = (3 / 4 : ℝ) * ((9 / 7 : ℝ) ^ s / ((s : ℝ) * ((s - 1).factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1))) := by
                rw [h97, hfac1]
            _ = (27 / 28 : ℝ) * ((9 / 7 : ℝ) ^ (s - 1) / ((s - 1).factorial : ℝ) * ((s : ℝ) + 1)) := by
                rw [hpow1]; field_simp [hspos, hfac1_ne]; ring
            _ = (27 / 28 : ℝ) * ((9 / 7 : ℝ) * ((9 / 7 : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ)) +
                2 * ((9 / 7 : ℝ) ^ (s - 1) / ((s - 1).factorial : ℝ))) := by
                rw [← hcast1, mul_add]
                congr 1; congr 1
                rw [hpow2, hfac2]; field_simp [hs1_ne, hfac2_ne]
                ring
        · have hs_eq1 : s = 1 := by omega
          subst hs_eq1; norm_num [Nat.factorial]
      rw [Finset.sum_congr rfl hrew_s, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hpart1 : ∑ s ∈ Finset.Ico 1 rmax,
          (if 2 ≤ s then (9 / 7 : ℝ) * ((9 / 7 : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ)) else 0) ≤
          (9 / 7 : ℝ) * Real.exp (9 / 7) := by
        rw [← Finset.sum_filter]
        by_cases hrm : 2 ≤ rmax
        · have hfilt : (Finset.Ico 1 rmax).filter (fun s => 2 ≤ s) = Finset.Ico 2 rmax := by
            ext s; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
          rw [hfilt, ← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hre : ∑ s ∈ Finset.Ico 2 rmax, (9 / 7 : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ) =
              ∑ k ∈ Finset.range (rmax - 2), (9 / 7 : ℝ) ^ k / (k.factorial : ℝ) := by
            refine Finset.sum_nbij' (fun s => s - 2) (fun k => k + 2) ?_ ?_ ?_ ?_ ?_
            · intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
            · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
            · intro s hs; simp only [Finset.mem_Ico] at hs; omega
            · intro k _; omega
            · intro s _; rfl
          rw [hre]; exact Real.sum_le_exp_of_nonneg (by positivity) (rmax - 2)
        · have hemp : (Finset.Ico 1 rmax).filter (fun s => 2 ≤ s) = ∅ := by
            ext s; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and]; omega
          rw [hemp, Finset.sum_empty]; positivity
      have hpart2 : ∑ s ∈ Finset.Ico 1 rmax, 2 * ((9 / 7 : ℝ) ^ (s - 1) / ((s - 1).factorial : ℝ)) ≤
          2 * Real.exp (9 / 7) := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        by_cases hrm : 1 ≤ rmax
        · have hre : ∑ s ∈ Finset.Ico 1 rmax, (9 / 7 : ℝ) ^ (s - 1) / ((s - 1).factorial : ℝ) =
              ∑ k ∈ Finset.range (rmax - 1), (9 / 7 : ℝ) ^ k / (k.factorial : ℝ) := by
            refine Finset.sum_nbij' (fun s => s - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
            · intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
            · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
            · intro s hs; simp only [Finset.mem_Ico] at hs; omega
            · intro k _; omega
            · intro s _; rfl
          rw [hre]; exact Real.sum_le_exp_of_nonneg (by positivity) (rmax - 1)
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
      calc (27 / 28 : ℝ) * (_ + _)
          ≤ (27 / 28 : ℝ) * ((9 / 7 : ℝ) * Real.exp (9 / 7) + 2 * Real.exp (9 / 7)) :=
            mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)
        _ = (621 / 196 : ℝ) * Real.exp (9 / 7) := by ring
    have hnum : (621 / 196 : ℝ) * Real.exp (9 / 7) ≤ 115 / 10 := by
      linarith [exp_nine_sevenths_lt]
    have hpull : ∑ r ∈ Finset.Ico 1 rmax,
        (3 / 7 : ℝ) ^ (r + 1) *
          ((1 / (2 * (n : ℝ))) *
            ∑ s ∈ Finset.Ico 1 (r + 1),
              ((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1))) =
        (1 / (2 * (n : ℝ))) * ∑ r ∈ Finset.Ico 1 rmax,
          (3 / 7 : ℝ) ^ (r + 1) *
            ∑ s ∈ Finset.Ico 1 (r + 1),
              ((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
    rw [hpull, hswap]
    have hle1 : ∑ s ∈ Finset.Ico 1 rmax,
        (((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1))) *
          ∑ r ∈ Finset.Ico s rmax, (3 / 7 : ℝ) ^ (r + 1) ≤
        (621 / 196 : ℝ) * Real.exp (9 / 7) :=
      le_trans (Finset.sum_le_sum fun s hs =>
        mul_le_mul_of_nonneg_left (hgeom_s s hs) (by positivity)) hsum_s
    calc (1 / (2 * (n : ℝ))) * _
        ≤ (1 / (2 * (n : ℝ))) * (115 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans hle1 hnum) (by positivity)
      _ = 575 / (100 * (n : ℝ)) := by ring
  have hP2 : ∑ r ∈ Finset.Ico 1 rmax,
      Real.exp 3 * (3 / 7 : ℝ) ^ (r + 1) *
        ((((r : ℝ) ^ 2 - 1) / (2 * (n : ℝ))) + ((r + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 2) ≤
      11 / (n : ℝ) + 235 / (n : ℝ) ^ 2 := by
    have hrew : ∑ r ∈ Finset.Ico 1 rmax,
        Real.exp 3 * (3 / 7 : ℝ) ^ (r + 1) *
          ((((r : ℝ) ^ 2 - 1) / (2 * (n : ℝ))) + ((r + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 2) =
        (Real.exp 3 / (n : ℝ)) * ∑ r ∈ Finset.Ico 1 rmax, (3 / 7 : ℝ) ^ (r + 1) * (((r : ℝ) ^ 2 - 1) / 2) +
        (Real.exp 3 / (n : ℝ) ^ 2) * ∑ r ∈ Finset.Ico 1 rmax, (3 / 7 : ℝ) ^ (r + 1) * ((r + 1 : ℕ) : ℝ) ^ 3 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [hrew]
    have hg := geom_three_sevenths_poly_bounds rmax
    have h1 : (Real.exp 3 / (n : ℝ)) *
        ∑ r ∈ Finset.Ico 1 rmax, (3 / 7 : ℝ) ^ (r + 1) * (((r : ℝ) ^ 2 - 1) / 2) ≤
        11 / (n : ℝ) := by
      have ha : Real.exp 3 * (243 / 448 : ℝ) ≤ 11 := by linarith [Real.exp_pos 3]
      calc (Real.exp 3 / (n : ℝ)) * _
          ≤ (Real.exp 3 / (n : ℝ)) * (243 / 448 : ℝ) :=
            mul_le_mul_of_nonneg_left hg.1 (by positivity)
        _ = (Real.exp 3 * (243 / 448 : ℝ)) / (n : ℝ) := by ring
        _ ≤ 11 / (n : ℝ) := div_le_div_of_nonneg_right ha hnpos.le
    have h2 : (Real.exp 3 / (n : ℝ) ^ 2) *
        ∑ r ∈ Finset.Ico 1 rmax, (3 / 7 : ℝ) ^ (r + 1) * ((r + 1 : ℕ) : ℝ) ^ 3 ≤
        235 / (n : ℝ) ^ 2 := by
      have hb : Real.exp 3 * (1491 / 128 : ℝ) ≤ 235 := by linarith [Real.exp_pos 3]
      calc (Real.exp 3 / (n : ℝ) ^ 2) * _
          ≤ (Real.exp 3 / (n : ℝ) ^ 2) * (1491 / 128 : ℝ) :=
            mul_le_mul_of_nonneg_left hg.2 (by positivity)
        _ = (Real.exp 3 * (1491 / 128 : ℝ)) / (n : ℝ) ^ 2 := by ring
        _ ≤ 235 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hb (by positivity)
    linarith
  unfold E3
  calc |∑ r ∈ Finset.Ico 1 rmax, (Kn n r - KLim r) * bSeq a (m - r)|
      ≤ ∑ r ∈ Finset.Ico 1 rmax, |(Kn n r - KLim r) * bSeq a (m - r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.Ico 1 rmax, |Kn n r - KLim r| * Bbig := by
        apply Finset.sum_le_sum; intro r hr
        rw [abs_mul]
        have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
        have hrmax : r < rmax := (Finset.mem_Ico.mp hr).2
        exact mul_le_mul_of_nonneg_left (hBbig (m - r) (by omega) (by omega)) (abs_nonneg _)
    _ = Bbig * ∑ r ∈ Finset.Ico 1 rmax, |Kn n r - KLim r| := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
    _ ≤ Bbig * (11 / (n : ℝ) + 235 / (n : ℝ) ^ 2 + 575 / (100 * (n : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hBbig0
        calc ∑ r ∈ Finset.Ico 1 rmax, |Kn n r - KLim r|
            ≤ ∑ r ∈ Finset.Ico 1 rmax,
                (Real.exp 3 * (3 / 7 : ℝ) ^ (r + 1) *
                  ((((r : ℝ) ^ 2 - 1) / (2 * (n : ℝ))) + ((r + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 2) +
                (3 / 7 : ℝ) ^ (r + 1) *
                  ((1 / (2 * (n : ℝ))) *
                    ∑ s ∈ Finset.Ico 1 (r + 1),
                      ((3 : ℝ) ^ s / (s.factorial : ℝ)) * ((s : ℝ) * ((s : ℝ) + 1)))) :=
              Finset.sum_le_sum hsplit_r
          _ = (∑ r ∈ Finset.Ico 1 rmax, _) + (∑ r ∈ Finset.Ico 1 rmax, _) := Finset.sum_add_distrib
          _ ≤ (11 / (n : ℝ) + 235 / (n : ℝ) ^ 2) + 575 / (100 * (n : ℝ)) := add_le_add hP2 hP1
    _ = Bbig * (1675 / (100 * (n : ℝ)) + 235 / (n : ℝ) ^ 2) := by ring

lemma n_mul_S1_le_analytic (a : ℕ → ℝ) {n : ℕ} (hn : 116 ≤ n) {Bcap : ℝ} (hBcap0 : 0 ≤ Bcap)
    (hBcap : ∀ j, 6 ≤ j → j < splitH n → |bSeq a j| ≤ Bcap) :
    (n : ℝ) * ∑ j ∈ Finset.Ico 2 (splitH n),
        |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j ≤
      |bSeq a 2| * (8 / (n : ℝ))
      + |bSeq a 3| * (81 / (n : ℝ) ^ 2)
      + |bSeq a 4| * (1024 / (n : ℝ) ^ 3)
      + |bSeq a 5| * (15625 / (n : ℝ) ^ 4)
      + Bcap * ((splitH n : ℝ) ^ 2) * (46656 / (n : ℝ) ^ 5 + 32 / (n : ℝ) ^ 4) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHge : 86 ≤ splitH n := by unfold splitH; omega
  have hHn : splitH n ≤ n := by unfold splitH; omega
  -- Split Ico 2 H = {2, 3, 4, 5} ∪ Ico 6 H
  have hu : Finset.Ico 2 (splitH n) = {2, 3, 4, 5} ∪ Finset.Ico 6 (splitH n) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
  have hd : Disjoint ({2, 3, 4, 5} : Finset ℕ) (Finset.Ico 6 (splitH n)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
  rw [hu, Finset.sum_union hd, mul_add]
  have h2345 : (n : ℝ) * ∑ j ∈ ({2, 3, 4, 5} : Finset ℕ),
      |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j =
      |bSeq a 2| * (8 / (n : ℝ))
      + |bSeq a 3| * (81 / (n : ℝ) ^ 2)
      + |bSeq a 4| * (1024 / (n : ℝ) ^ 3)
      + |bSeq a 5| * (15625 / (n : ℝ) ^ 4) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast; field_simp [hnpos.ne']; ring
  rw [h2345]
  -- Bound tail j ∈ Ico 6 H using convexity: (j/n)^j ≤ (6/n)^6 + ((H-1)/n)^(H-1) ≤ 46656/n^6 + 32/n^5
  have hH1_bound : (((splitH n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (splitH n - 1) ≤ 32 / (n : ℝ) ^ 5 := by
    have hle34 : ((splitH n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ hnpos (by norm_num)]
      have : (splitH n - 1) * 4 ≤ 3 * n := by unfold splitH; omega
      exact_mod_cast this
    have hpow1 : (((splitH n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (splitH n - 1) ≤ (3 / 4 : ℝ) ^ (splitH n - 1) :=
      pow_le_pow_left₀ (by positivity) hle34 _
    have hk5 := pow_five_mul_three_fourths_le_one (k := splitH n - 1) (by omega)
    have hH1_pos : (0 : ℝ) < ((splitH n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhalf : (n : ℝ) ≤ 2 * ((splitH n - 1 : ℕ) : ℝ) := by
      have : n ≤ 2 * (splitH n - 1) := by unfold splitH; omega
      exact_mod_cast this
    have h5 : (n : ℝ) ^ 5 ≤ 32 * ((splitH n - 1 : ℕ) : ℝ) ^ 5 := by
      have := pow_le_pow_left₀ hnpos.le hhalf 5
      linarith [show (2 * ((splitH n - 1 : ℕ) : ℝ)) ^ 5 = 32 * ((splitH n - 1 : ℕ) : ℝ) ^ 5 by ring]
    have h34_le : (3 / 4 : ℝ) ^ (splitH n - 1) ≤ 32 / (n : ℝ) ^ 5 := by
      rw [le_div_iff₀ (pow_pos hnpos 5)]
      calc (3 / 4 : ℝ) ^ (splitH n - 1) * (n : ℝ) ^ 5
          ≤ (3 / 4 : ℝ) ^ (splitH n - 1) * (32 * ((splitH n - 1 : ℕ) : ℝ) ^ 5) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 32 * (((splitH n - 1 : ℕ) : ℝ) ^ 5 * (3 / 4 : ℝ) ^ (splitH n - 1)) := by ring
        _ ≤ 32 * 1 := mul_le_mul_of_nonneg_left hk5 (by norm_num)
        _ = 32 := mul_one 32
    exact le_trans hpow1 h34_le
  have htail : (n : ℝ) * ∑ j ∈ Finset.Ico 6 (splitH n),
      |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j ≤
      Bcap * ((splitH n : ℝ) ^ 2) * (46656 / (n : ℝ) ^ 5 + 32 / (n : ℝ) ^ 4) := by
    have hterm : ∀ j ∈ Finset.Ico 6 (splitH n),
        |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j ≤
        Bcap * (splitH n : ℝ) * (46656 / (n : ℝ) ^ 6 + 32 / (n : ℝ) ^ 5) := by
      intro j hj
      have hj6 : 6 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjH : j ≤ splitH n - 1 := by have := (Finset.mem_Ico.mp hj).2; omega
      have hconv := mul_pow_self_le_max_endpoints (c := 1 / (n : ℝ)) (by positivity)
        (a := 6) (b := splitH n - 1) (j := j) (by omega) hj6 hjH
      have hrew : ∀ k : ℕ, (1 / (n : ℝ) * (k : ℝ)) ^ k = ((k : ℝ) / (n : ℝ)) ^ k := fun k => by
        congr 1; ring
      rw [hrew j, hrew 6, hrew (splitH n - 1)] at hconv
      have h6_eq : ((6 : ℕ) : ℝ) / (n : ℝ) = 6 / (n : ℝ) := by norm_num
      have h6_pow : (((6 : ℕ) : ℝ) / (n : ℝ)) ^ 6 = 46656 / (n : ℝ) ^ 6 := by
        rw [h6_eq, div_pow]; norm_num
      have hmax : max ((((6 : ℕ) : ℝ) / (n : ℝ)) ^ 6)
          ((((splitH n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (splitH n - 1)) ≤
          46656 / (n : ℝ) ^ 6 + 32 / (n : ℝ) ^ 5 := by
        rw [h6_pow]
        exact max_le (by linarith [show (0 : ℝ) ≤ 32 / (n : ℝ) ^ 5 by positivity])
          (by linarith [show (0 : ℝ) ≤ 46656 / (n : ℝ) ^ 6 by positivity])
      have hbj := hBcap j hj6 (by omega)
      have hj_le : (j : ℝ) ≤ (splitH n : ℝ) := Nat.cast_le.mpr (by omega)
      exact mul_le_mul (mul_le_mul hbj hj_le (by positivity) hBcap0)
        (le_trans hconv hmax) (by positivity) (by positivity)
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hcard : ((splitH n - 6 : ℕ) : ℝ) ≤ (splitH n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    calc (n : ℝ) * ∑ j ∈ Finset.Ico 6 (splitH n), |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j
        ≤ (n : ℝ) * (((splitH n - 6 : ℕ) : ℝ) * (Bcap * (splitH n : ℝ) *
            (46656 / (n : ℝ) ^ 6 + 32 / (n : ℝ) ^ 5))) :=
          mul_le_mul_of_nonneg_left hsum hnpos.le
      _ ≤ (n : ℝ) * ((splitH n : ℝ) * (Bcap * (splitH n : ℝ) *
            (46656 / (n : ℝ) ^ 6 + 32 / (n : ℝ) ^ 5))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) hnpos.le
      _ = Bcap * ((splitH n : ℝ) ^ 2) * (46656 / (n : ℝ) ^ 5 + 32 / (n : ℝ) ^ 4) := by
          field_simp [hnpos.ne']
  linarith

lemma n_mul_Srho_le_analytic (a : ℕ → ℝ) {n : ℕ} (hn : 37 ≤ n) {Bcap : ℝ} (hBcap0 : 0 ≤ Bcap)
    (hBcap : ∀ j, 6 ≤ j → j < splitH n → |bSeq a j| ≤ Bcap) :
    (n : ℝ) * ∑ j ∈ Finset.Ico 2 (splitH n),
        |bSeq a j| * (j : ℝ) * (3 * (j : ℝ) / (7 * (n : ℝ))) ^ j ≤
      |bSeq a 2| * (72 / (49 * (n : ℝ)))
      + |bSeq a 3| * (2187 / (343 * (n : ℝ) ^ 2))
      + |bSeq a 4| * (82944 / (2401 * (n : ℝ) ^ 3))
      + |bSeq a 5| * (3796875 / (16807 * (n : ℝ) ^ 4))
      + Bcap * ((splitH n : ℝ) ^ 2) * (354 / (n : ℝ) ^ 5) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHge : 28 ≤ splitH n := by unfold splitH; omega
  have hu : Finset.Ico 2 (splitH n) = {2, 3, 4, 5} ∪ Finset.Ico 6 (splitH n) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
  have hd : Disjoint ({2, 3, 4, 5} : Finset ℕ) (Finset.Ico 6 (splitH n)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
  rw [hu, Finset.sum_union hd, mul_add]
  have h2345 : (n : ℝ) * ∑ j ∈ ({2, 3, 4, 5} : Finset ℕ),
      |bSeq a j| * (j : ℝ) * (3 * (j : ℝ) / (7 * (n : ℝ))) ^ j =
      |bSeq a 2| * (72 / (49 * (n : ℝ)))
      + |bSeq a 3| * (2187 / (343 * (n : ℝ) ^ 2))
      + |bSeq a 4| * (82944 / (2401 * (n : ℝ) ^ 3))
      + |bSeq a 5| * (3796875 / (16807 * (n : ℝ) ^ 4)) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast; field_simp [hnpos.ne']; ring
  rw [h2345]
  have hH1_bound : (3 * ((splitH n - 1 : ℕ) : ℝ) / (7 * (n : ℝ))) ^ (splitH n - 1) ≤
      64 / (n : ℝ) ^ 6 := by
    have hle : 3 * ((splitH n - 1 : ℕ) : ℝ) / (7 * (n : ℝ)) ≤ 9 / 28 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 4 * (splitH n - 1) ≤ 3 * n := by unfold splitH; omega
      have hR : (4 : ℝ) * ((splitH n - 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast this
      linarith
    have hpow1 := pow_le_pow_left₀ (by positivity) hle (splitH n - 1)
    have hk6 := pow_six_mul_nine_28_le_one (k := splitH n - 1) (by omega)
    have hhalf : (n : ℝ) ≤ 2 * ((splitH n - 1 : ℕ) : ℝ) := by
      have : n ≤ 2 * (splitH n - 1) := by unfold splitH; omega
      exact_mod_cast this
    have h6 : (n : ℝ) ^ 6 ≤ 64 * ((splitH n - 1 : ℕ) : ℝ) ^ 6 := by
      have := pow_le_pow_left₀ hnpos.le hhalf 6
      linarith [show (2 * ((splitH n - 1 : ℕ) : ℝ)) ^ 6 = 64 * ((splitH n - 1 : ℕ) : ℝ) ^ 6 by ring]
    have h928_le : (9 / 28 : ℝ) ^ (splitH n - 1) ≤ 64 / (n : ℝ) ^ 6 := by
      rw [le_div_iff₀ (pow_pos hnpos 6)]
      calc (9 / 28 : ℝ) ^ (splitH n - 1) * (n : ℝ) ^ 6
          ≤ (9 / 28 : ℝ) ^ (splitH n - 1) * (64 * ((splitH n - 1 : ℕ) : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = 64 * (((splitH n - 1 : ℕ) : ℝ) ^ 6 * (9 / 28 : ℝ) ^ (splitH n - 1)) := by ring
        _ ≤ 64 * 1 := mul_le_mul_of_nonneg_left hk6 (by norm_num)
        _ = 64 := mul_one 64
    exact le_trans hpow1 h928_le
  have htail : (n : ℝ) * ∑ j ∈ Finset.Ico 6 (splitH n),
      |bSeq a j| * (j : ℝ) * (3 * (j : ℝ) / (7 * (n : ℝ))) ^ j ≤
      Bcap * ((splitH n : ℝ) ^ 2) * (354 / (n : ℝ) ^ 5) := by
    have hterm : ∀ j ∈ Finset.Ico 6 (splitH n),
        |bSeq a j| * (j : ℝ) * (3 * (j : ℝ) / (7 * (n : ℝ))) ^ j ≤
        Bcap * (splitH n : ℝ) * (354 / (n : ℝ) ^ 6) := by
      intro j hj
      have hj6 : 6 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjH : j ≤ splitH n - 1 := by have := (Finset.mem_Ico.mp hj).2; omega
      have hconv := mul_pow_self_le_max_endpoints (c := 3 / (7 * (n : ℝ))) (by positivity)
        (a := 6) (b := splitH n - 1) (j := j) (by omega) hj6 hjH
      have hrew : ∀ k : ℕ, (3 / (7 * (n : ℝ)) * (k : ℝ)) ^ k = (3 * (k : ℝ) / (7 * (n : ℝ))) ^ k :=
        fun k => by congr 1; ring
      rw [hrew j, hrew 6, hrew (splitH n - 1)] at hconv
      have h6_le : (3 * ((6 : ℕ) : ℝ) / (7 * (n : ℝ))) ^ 6 ≤ 290 / (n : ℝ) ^ 6 := by
        rw [div_pow, mul_pow, mul_pow]
        rw [div_le_div_iff₀ (by positivity) (pow_pos hnpos 6)]
        norm_num; nlinarith [pow_pos hnpos 6]
      have hmax : max ((3 * ((6 : ℕ) : ℝ) / (7 * (n : ℝ))) ^ 6)
          ((3 * ((splitH n - 1 : ℕ) : ℝ) / (7 * (n : ℝ))) ^ (splitH n - 1)) ≤
          354 / (n : ℝ) ^ 6 := by
        have : (290 : ℝ) / (n : ℝ) ^ 6 ≤ 354 / (n : ℝ) ^ 6 :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have : (64 : ℝ) / (n : ℝ) ^ 6 ≤ 354 / (n : ℝ) ^ 6 :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        exact max_le (le_trans h6_le (by linarith)) (le_trans hH1_bound (by linarith))
      have hbj := hBcap j hj6 (by omega)
      have hj_le : (j : ℝ) ≤ (splitH n : ℝ) := Nat.cast_le.mpr (by omega)
      exact mul_le_mul (mul_le_mul hbj hj_le (by positivity) hBcap0)
        (le_trans hconv hmax) (by positivity) (by positivity)
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hcard : ((splitH n - 6 : ℕ) : ℝ) ≤ (splitH n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    calc (n : ℝ) * ∑ j ∈ Finset.Ico 6 (splitH n),
            |bSeq a j| * (j : ℝ) * (3 * (j : ℝ) / (7 * (n : ℝ))) ^ j
        ≤ (n : ℝ) * (((splitH n - 6 : ℕ) : ℝ) * (Bcap * (splitH n : ℝ) * (354 / (n : ℝ) ^ 6))) :=
          mul_le_mul_of_nonneg_left hsum hnpos.le
      _ ≤ (n : ℝ) * ((splitH n : ℝ) * (Bcap * (splitH n : ℝ) * (354 / (n : ℝ) ^ 6))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) hnpos.le
      _ = Bcap * ((splitH n : ℝ) ^ 2) * (354 / (n : ℝ) ^ 5) := by field_simp [hnpos.ne']
  linarith

/-! ## Section 5: Finite base case `1 ≤ m < 400` via verified `Nat` interval arithmetic -/

def scaleS1 : ℕ := 2 ^ 64
def scaleS2 : ℕ := 2 ^ 30
def downShift : ℕ := 2 ^ 34

lemma scaleS1_pos : (0 : ℝ) < (scaleS1 : ℝ) := by unfold scaleS1; positivity
lemma scaleS2_pos : (0 : ℝ) < (scaleS2 : ℝ) := by unfold scaleS2; positivity
lemma scaleS1_eq_mul : scaleS1 = scaleS2 * downShift := by decide

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b
def mulLoN (S a b : ℕ) : ℕ := (a * b) / S
def mulHiN (S a b : ℕ) : ℕ := ceilDiv (a * b) S
def divLoN (S a b : ℕ) : ℕ := (a * S) / b
def divHiN (S a b : ℕ) : ℕ := ceilDiv (a * S) b

def powLoNFuel (S : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, e, base, acc =>
    if e == 0 then acc
    else if e == 1 then mulLoN S acc base
    else
      let acc' := if e % 2 == 1 then mulLoN S acc base else acc
      powLoNFuel S f (e / 2) (mulLoN S base base) acc'

def powHiNFuel (S : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, e, base, acc =>
    if e == 0 then acc
    else if e == 1 then mulHiN S acc base
    else
      let acc' := if e % 2 == 1 then mulHiN S acc base else acc
      powHiNFuel S f (e / 2) (mulHiN S base base) acc'

def powLoN (S x e : ℕ) : ℕ := powLoNFuel S 10 e x S
def powHiN (S x e : ℕ) : ℕ := powHiNFuel S 10 e x S

-- Stage 6a: polynomial interval arithmetic at scale `scaleS1 = 2^64` for `m = 1..35`

def addScaled (c : ℕ) (xs ys : List ℕ) : List ℕ :=
  if c == 0 then ys
  else go xs ys
where
  go : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | _, [] => []
  | x :: xs, y :: ys => (y + c * x) :: go xs ys

def polyMulRaw : List ℕ → List ℕ → List ℕ → List ℕ
  | [], _, acc => acc
  | _, _, [] => []
  | a :: as, bs, c :: acc =>
    match addScaled a bs (c :: acc) with
    | [] => []
    | h :: t => h :: polyMulRaw as bs t

def polyMulLo (L : ℕ) (u v : List ℕ) : List ℕ :=
  (polyMulRaw u v (List.replicate L 0)).map (· / scaleS1)

def polyMulHi (L : ℕ) (u v : List ℕ) : List ℕ :=
  (polyMulRaw u v (List.replicate L 0)).map (fun x => ceilDiv x scaleS1)

def polyPowLoFuel (L : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | f + 1, e, base, acc =>
    if e == 0 then acc
    else if e == 1 then polyMulLo L acc base
    else
      let acc' := if e % 2 == 1 then polyMulLo L acc base else acc
      polyPowLoFuel L f (e / 2) (polyMulLo L base base) acc'

def polyPowHiFuel (L : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | f + 1, e, base, acc =>
    if e == 0 then acc
    else if e == 1 then polyMulHi L acc base
    else
      let acc' := if e % 2 == 1 then polyMulHi L acc base else acc
      polyPowHiFuel L f (e / 2) (polyMulHi L base base) acc'

def polyPowLo (L e : ℕ) (u : List ℕ) : List ℕ :=
  polyPowLoFuel L 7 e u (scaleS1 :: List.replicate (L - 1) 0)

def polyPowHi (L e : ℕ) (u : List ℕ) : List ℕ :=
  polyPowHiFuel L 7 e u (scaleS1 :: List.replicate (L - 1) 0)

def stepBounds6a (m : ℕ) (lo hi : List ℕ) : Option (ℕ × ℕ) :=
  let n := m + 1
  -- lo, hi have length m with index j holding b(j) for j = 0..m-1
  let pLo := scaleS1 :: (lo.tail.zipIdx 1).map (fun (v, j) =>
    mulLoN scaleS1 (v * j) (powLoN scaleS1 (divLoN scaleS1 j n) j)) ++ [0]
  let pHi := scaleS1 :: (hi.tail.zipIdx 1).map (fun (v, j) =>
    mulHiN scaleS1 (v * j) (powHiN scaleS1 (divHiN scaleS1 j n) j)) ++ [0]
  let sLo := (polyPowLo n n pLo).foldl (· + ·) 0
  let sHi := (polyPowHi n n pHi).foldl (· + ·) 0
  let tLo := sLo / (n * n)
  let tHi := ceilDiv sHi (n * n)
  if tHi ≤ scaleS1 && tLo ≤ scaleS1 then
    let rmLo := powLoN scaleS1 (divLoN scaleS1 m n) n
    let rmHi := powHiN scaleS1 (divHiN scaleS1 m n) n
    if 0 < rmLo && 0 < rmHi then
      some (divLoN scaleS1 (scaleS1 - tHi) rmHi, divHiN scaleS1 (scaleS1 - tLo) rmLo)
    else none
  else none

def runSteps6a : ℕ → List ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, lo, hi => some (lo, hi)
  | k + 1, lo, hi =>
    let m := lo.length
    match stepBounds6a m lo hi with
    | none => none
    | some (nl, nh) => runSteps6a k (lo ++ [nl]) (hi ++ [nh])

-- Stage 6b: scale `scaleS2 = 2^30`, constants and reversed-list propagation for `m = 36..399`

def eLoN : ℕ := divLoN scaleS2 271828 100000
def eHiN : ℕ := divHiN scaleS2 271829 100000
def einvLoN : ℕ := divLoN scaleS2 100000 271829
def einvHiN : ℕ := divHiN scaleS2 100000 271828
def exp3HiN : ℕ := mulHiN scaleS2 (mulHiN scaleS2 eHiN eHiN) eHiN
def exp97HiN : ℕ := divHiN scaleS2 362 100
def vTailHiN : ℕ := divHiN scaleS2 1 100000
def e3TailHiN : ℕ := divHiN scaleS2 60 10000  -- 12 * 5 / 10000
def baseHiN : ℕ := mulHiN scaleS2 (eHiN - scaleS2) (divHiN scaleS2 35 100) + divHiN scaleS2 1 1000000

def buildKTab : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _, _, _, _, _ => []
  | k + 1, r, tLo, tHi, sLo, sHi, epLo, epHi =>
    let kLo := mulLoN scaleS2 epLo sLo
    let kHi := mulHiN scaleS2 epHi sHi
    let r' := r + 1
    let tLo' := (tLo * 3) / r'
    let tHi' := ceilDiv (tHi * 3) r'
    (kLo, kHi) :: buildKTab k r' tLo' tHi' (sLo + tLo') (sHi + tHi')
      (mulLoN scaleS2 epLo einvLoN) (mulHiN scaleS2 epHi einvHiN)

def KTab : List (ℕ × ℕ) :=
  buildKTab 36 0 scaleS2 scaleS2 scaleS2 scaleS2 einvLoN einvHiN

def buildVHiTab : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, s, uPrev =>
    -- v_hi(s) = ceil((s + 3) * uPrev / s), for s = 1, 2, ..., 16
    let v := ceilDiv (uPrev * (s + 3)) s
    let uNext := mulHiN scaleS2 uPrev (divHiN scaleS2 (3 * 100000) (s * 271828))
    v :: buildVHiTab k (s + 1) uNext

/-- `vHiTab` has length 16, holding upper bounds for `vSeq 1, vSeq 2, ..., vSeq 16`. -/
def vHiTab : List ℕ := buildVHiTab 16 1 scaleS2

def expAnyHiN (x : ℕ) : ℕ :=
  let k := x / scaleS2
  let rem := x % scaleS2
  let res := scaleS2 + rem + mulHiN scaleS2 rem rem
  mulHiN scaleS2 res (powHiN scaleS2 eHiN k)

def maxList : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (maxList xs)

def dotListHi : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => mulHiN scaleS2 x y + dotListHi xs ys

def sumKLo : List (ℕ × ℕ) → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | (kl, _) :: ks, b :: bs => mulLoN scaleS2 kl b + sumKLo ks bs

def sumKHi : List (ℕ × ℕ) → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | (_, kh) :: ks, b :: bs => mulHiN scaleS2 kh b + sumKHi ks bs

def buildInitDRev (lo2 hi2 : List ℕ) : ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, dRev => dRev
  | k + 1, loRev, hiRev, dRev =>
    -- next index is m = loRev.length + 1
    let m := loRev.length + 1
    let bl := lo2.getD m 0
    let bh := hi2.getD m 0
    let loRev' := bl :: loRev
    let hiRev' := bh :: hiRev
    let skLo := sumKLo KTab loRev'
    let skHi := sumKHi KTab hiRev'
    let d1 := if scaleS2 > skLo then scaleS2 - skLo else 0
    let d2 := if skHi > scaleS2 then skHi - scaleS2 else 0
    buildInitDRev lo2 hi2 k loRev' hiRev' (max d1 d2 :: dRev)

def sumE3Loop (m n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → ℕ
  | 0, _, _, _, _, _, _, _ => 0
  | _, _, _, _, _, _, [], _ => 0
  | _, _, _, _, _, _, _, [] => 0
  | rem + 1, r, bnLo, bnHi, tLo, tHi, (kLo, kHi) :: ks, bm :: bms =>
    let num := 3 * (m - r + 1)
    let den := r * n
    let tLo' := (tLo * num) / den
    let tHi' := ceilDiv (tHi * num) den
    let bnLo' := bnLo + tLo'
    let bnHi' := bnHi + tHi'
    let anLo := powLoN scaleS2 (divLoN scaleS2 (m - r) n) (m - r + 1)
    let anHi := powHiN scaleS2 (divHiN scaleS2 (m - r) n) (m - r + 1)
    let knLo := mulLoN scaleS2 anLo bnLo'
    let knHi := mulHiN scaleS2 anHi bnHi'
    let d1 := if knHi > kLo then knHi - kLo else 0
    let d2 := if kHi > knLo then kHi - knLo else 0
    mulHiN scaleS2 (max d1 d2) bm +
      sumE3Loop m n rem (r + 1) bnLo' bnHi' tLo' tHi' ks bms

def sumS1Fwd (n : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | j, b :: bs =>
    mulHiN scaleS2 (b * j) (powHiN scaleS2 (divHiN scaleS2 j n) j) + sumS1Fwd n (j + 1) bs

def sumSrFwd (n : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | j, b :: bs =>
    mulHiN scaleS2 (b * j) (powHiN scaleS2 (divHiN scaleS2 (3 * j) (7 * n)) j) + sumSrFwd n (j + 1) bs

/-- One step of Stage 6b at index `m ≥ 36`.
`bRev` holds `[B_hi(m-1), ..., B_hi(1)]` (length `m - 1`),
`dRev` holds `[D_hi(m-1), ..., D_hi(1)]` (length `m - 1`),
`b2, b3, b4, b5` are the fixed Stage-6a upper bounds on `|b(2)|..|b(5)|`. -/
def step6b (m b2 b3 b4 b5 : ℕ) (bRev dRev : List ℕ) : Option (ℕ × ℕ) :=
  let n := m + 1
  let H := splitH n
  let (nS1, nSr) :=
    if m < 115 then
      -- Extract forward list `[B_hi(2), ..., B_hi(H-1)]` from `bRev`
      let bFwd2 := (bRev.drop (m - H)).reverse.tail
      (n * sumS1Fwd n 2 bFwd2, n * sumSrFwd n 2 bFwd2)
    else
      let s1 :=
        mulHiN scaleS2 b2 (divHiN scaleS2 8 n)
        + mulHiN scaleS2 b3 (divHiN scaleS2 81 (n * n))
        + mulHiN scaleS2 b4 (divHiN scaleS2 1024 (n ^ 3))
        + mulHiN scaleS2 b5 (divHiN scaleS2 15625 (n ^ 4))
        + divHiN scaleS2 (12 * H * H * 46656) (n ^ 5)
        + divHiN scaleS2 (12 * H * H * 32) (n ^ 4)
      let sr :=
        mulHiN scaleS2 b2 (divHiN scaleS2 72 (49 * n))
        + mulHiN scaleS2 b3 (divHiN scaleS2 2187 (343 * n * n))
        + mulHiN scaleS2 b4 (divHiN scaleS2 82944 (2401 * n ^ 3))
        + mulHiN scaleS2 b5 (divHiN scaleS2 3796875 (16807 * n ^ 4))
        + divHiN scaleS2 (12 * H * H * 354) (n ^ 5)
      (s1, sr)
  let e1 := ceilDiv (mulHiN scaleS2 exp3HiN (expAnyHiN nS1)) (n * n)
  -- `bRev.tail` starts at `m - 2`; taking `m - 1 - H` elements covers `j ∈ [H, m - 2]`!
  let bBig := maxList (bRev.tail.take (m - 1 - H))
  let e2 := mulHiN scaleS2 (mulHiN scaleS2 (divHiN scaleS2 3 4) bBig)
    (mulHiN scaleS2 nSr (mulHiN scaleS2 exp97HiN (expAnyHiN nSr)))
  let rmax := min (m - H) 12
  let e3Main := sumE3Loop m n rmax 1 scaleS2 scaleS2 scaleS2 scaleS2 KTab.tail bRev
  let e3 := if m - H ≥ 13 then e3Main + e3TailHiN else e3Main
  let e4 := mulHiN scaleS2 (12 * 32 * scaleS2) (powHiN scaleS2 einvHiN (m - H + 2))
  let eeq := e1 + e2 + e3 + e4
  let convD := dotListHi vHiTab dRev + 2 * vTailHiN
  let rhs := baseHiN + mulHiN scaleS2 eHiN eeq + convD
  let mnLo := powLoN scaleS2 (divLoN scaleS2 m n) n
  let lhsLo := mulLoN scaleS2 eLoN mnLo
  if 0 < lhsLo && mnLo ≤ einvHiN && nS1 < 100 * scaleS2 && nSr < 100 * scaleS2 then
    let bNew := divHiN scaleS2 rhs lhsLo
    let gapHi := einvHiN - mnLo
    let dNew := eeq + mulHiN scaleS2 gapHi bNew
    if bNew ≤ 12 * scaleS2 && dNew ≤ 2 * scaleS2 then
      some (bNew, dNew)
    else none
  else none

def runStage6b (b2 b3 b4 b5 : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, _, bRev, dRev => some (bRev, dRev)
  | k + 1, m, bRev, dRev =>
    match step6b m b2 b3 b4 b5 bRev dRev with
    | none => none
    | some (bn, dn) => runStage6b b2 b3 b4 b5 k (m + 1) (bn :: bRev) (dn :: dRev)

def checkFullBase : Bool :=
  match runSteps6a 34 [0, 3 * scaleS1] [0, 3 * scaleS1] with
  | none => false
  | some (lo6a, hi6a) =>
    let lo2 := lo6a.map (· / downShift)
    let hi2 := hi6a.map (fun x => ceilDiv x downShift)
    let bRevInit := hi2.tail.reverse
    let dRevInit := buildInitDRev lo2 hi2 35 [] [] []
    if bRevInit.all (· ≤ 12 * scaleS2) && dRevInit.all (· ≤ 2 * scaleS2) then
      match runStage6b (hi2.getD 2 0) (hi2.getD 3 0) (hi2.getD 4 0) (hi2.getD 5 0)
          364 36 bRevInit dRevInit with
      | none => false
      | some (bRevFinal, dRevFinal) =>
        -- bRevFinal has length 399: index 0 is m=399, ..., index 199 is m=200
        -- dRevFinal has length 399: index 0 is m=399, ..., index 19 is m=380
        (bRevFinal.take 200).all (· ≤ 3 * scaleS2) &&
        (dRevFinal.take 20).all (· ≤ divLoN scaleS2 18 100)
    else false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem checkFullBase_eq_true : checkFullBase = true := by decide

/-! ### Section 5b: Soundness of `checkFullBase_eq_true` -/

lemma nat_div_cast_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))]
    exact_mod_cast Nat.div_mul_le_self a b

lemma le_ceilDiv_cast (a b : ℕ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((ceilDiv a b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  unfold ceilDiv
  have h : a ≤ ((a + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hcomm : ((a + b - 1) / b) * b = b * ((a + b - 1) / b) := mul_comm _ _
    have hmod : (a + b - 1) % b ≤ b - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hb)
    omega
  exact_mod_cast h

lemma mulLoN_le {S a b : ℕ} (hS : 0 < S) {x y : ℝ}
    (hx : (a : ℝ) / (S : ℝ) ≤ x) (hy : (b : ℝ) / (S : ℝ) ≤ y) :
    ((mulLoN S a b : ℕ) : ℝ) / (S : ℝ) ≤ x * y := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  unfold mulLoN
  calc (((a * b) / S : ℕ) : ℝ) / (S : ℝ)
      ≤ ((a * b : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (nat_div_cast_le _ _) hSpos.le
    _ = ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)) := by push_cast; ring
    _ ≤ x * y := mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx)

lemma le_mulHiN {S a b : ℕ} (hS : 0 < S) {x y : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ (a : ℝ) / (S : ℝ)) (hy : y ≤ (b : ℝ) / (S : ℝ)) :
    x * y ≤ ((mulHiN S a b : ℕ) : ℝ) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  unfold mulHiN
  calc x * y ≤ ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)) := mul_le_mul hx hy hy0 (by positivity)
    _ = ((a * b : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) := by push_cast; ring
    _ ≤ ((ceilDiv (a * b) S : ℕ) : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (le_ceilDiv_cast _ _ hS) hSpos.le

lemma divLoN_le {S a b : ℕ} (hS : 0 < S) (hb : 0 < b) :
    ((divLoN S a b : ℕ) : ℝ) / (S : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  unfold divLoN
  calc (((a * S) / b : ℕ) : ℝ) / (S : ℝ)
      ≤ ((a * S : ℕ) : ℝ) / (b : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (nat_div_cast_le _ _) hSpos.le
    _ = (a : ℝ) / (b : ℝ) := by push_cast; field_simp [hSpos.ne', hbpos.ne']

lemma le_divHiN {S a b : ℕ} (hS : 0 < S) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divHiN S a b : ℕ) : ℝ) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  unfold divHiN
  calc (a : ℝ) / (b : ℝ)
      = ((a * S : ℕ) : ℝ) / (b : ℝ) / (S : ℝ) := by push_cast; field_simp [hSpos.ne', hbpos.ne']
    _ ≤ ((ceilDiv (a * S) b : ℕ) : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (le_ceilDiv_cast _ _ hb) hSpos.le

lemma powLoNFuel_le {S : ℕ} (hS : 0 < S) :
    ∀ (f e x acc : ℕ) (rx racc : ℝ),
      e < 2 ^ f → (x : ℝ) / (S : ℝ) ≤ rx → (acc : ℝ) / (S : ℝ) ≤ racc →
      ((powLoNFuel S f e x acc : ℕ) : ℝ) / (S : ℝ) ≤ racc * rx ^ e := by
  intro f
  induction f with
  | zero =>
    intro e x acc rx racc he _ hacc
    have he0 : e = 0 := by omega
    subst he0; simp [powLoNFuel, hacc]
  | succ f ih =>
    intro e x acc rx racc he hx hacc
    unfold powLoNFuel
    by_cases he0 : e = 0
    · subst he0; simp [hacc]
    · rw [if_neg (by simp [he0])]
      by_cases he1 : e = 1
      · subst he1; simp only [beq_self_eq_true, ↓reduceIte, pow_one]
        exact mulLoN_le hS hacc hx
      · rw [if_neg (by simp [he1])]
        have hdiv_lt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
        by_cases hodd : e % 2 = 1
        · rw [if_pos (by simp [hodd])]
          have hgoal : racc * rx ^ e = (racc * rx) * (rx * rx) ^ (e / 2) := by
            rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
          rw [hgoal]
          exact ih (e / 2) _ _ (rx * rx) (racc * rx) hdiv_lt (mulLoN_le hS hx hx) (mulLoN_le hS hacc hx)
        · rw [if_neg (by simp [hodd])]
          have hgoal : racc * rx ^ e = racc * (rx * rx) ^ (e / 2) := by
            rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
          rw [hgoal]
          exact ih (e / 2) _ _ (rx * rx) racc hdiv_lt (mulLoN_le hS hx hx) hacc

lemma le_powHiNFuel {S : ℕ} (hS : 0 < S) :
    ∀ (f e x acc : ℕ) (rx racc : ℝ),
      e < 2 ^ f → 0 ≤ rx → 0 ≤ racc → rx ≤ (x : ℝ) / (S : ℝ) → racc ≤ (acc : ℝ) / (S : ℝ) →
      racc * rx ^ e ≤ ((powHiNFuel S f e x acc : ℕ) : ℝ) / (S : ℝ) := by
  intro f
  induction f with
  | zero =>
    intro e x acc rx racc he _ _ _ hacc
    have he0 : e = 0 := by omega
    subst he0; simp [powHiNFuel, hacc]
  | succ f ih =>
    intro e x acc rx racc he hrx0 hracc0 hx hacc
    unfold powHiNFuel
    by_cases he0 : e = 0
    · subst he0; simp [hacc]
    · rw [if_neg (by simp [he0])]
      by_cases he1 : e = 1
      · subst he1; simp only [beq_self_eq_true, ↓reduceIte, pow_one]
        exact le_mulHiN hS hracc0 hrx0 hacc hx
      · rw [if_neg (by simp [he1])]
        have hdiv_lt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
        by_cases hodd : e % 2 = 1
        · rw [if_pos (by simp [hodd])]
          have hgoal : racc * rx ^ e = (racc * rx) * (rx * rx) ^ (e / 2) := by
            rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
          rw [hgoal]
          exact ih (e / 2) _ _ (rx * rx) (racc * rx) hdiv_lt (mul_nonneg hrx0 hrx0) (mul_nonneg hracc0 hrx0)
            (le_mulHiN hS hrx0 hrx0 hx hx) (le_mulHiN hS hracc0 hrx0 hacc hx)
        · rw [if_neg (by simp [hodd])]
          have hgoal : racc * rx ^ e = racc * (rx * rx) ^ (e / 2) := by
            rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
          rw [hgoal]
          exact ih (e / 2) _ _ (rx * rx) racc hdiv_lt (mul_nonneg hrx0 hrx0) hracc0
            (le_mulHiN hS hrx0 hrx0 hx hx) hacc

lemma powLoN_le {S e x : ℕ} (hS : 0 < S) (he : e < 1024) {rx : ℝ} (hx : (x : ℝ) / (S : ℝ) ≤ rx) :
    ((powLoN S x e : ℕ) : ℝ) / (S : ℝ) ≤ rx ^ e := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have h := powLoNFuel_le hS 10 e x S rx 1 he hx (by rw [div_self hSpos.ne'])
  simpa [powLoN] using h

lemma le_powHiN {S e x : ℕ} (hS : 0 < S) (he : e < 1024) {rx : ℝ} (hrx0 : 0 ≤ rx)
    (hx : rx ≤ (x : ℝ) / (S : ℝ)) :
    rx ^ e ≤ ((powHiN S x e : ℕ) : ℝ) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have h := le_powHiNFuel hS 10 e x S rx 1 he hrx0 zero_le_one hx (by rw [div_self hSpos.ne'])
  simpa [powHiN] using h

-- Polynomial interval arithmetic soundness at `scaleS1`

lemma addScaled_go_length (c : ℕ) : ∀ xs ys : List ℕ, (addScaled.go c xs ys).length = ys.length
  | [], ys => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => by simp [addScaled.go, addScaled_go_length c xs ys]

lemma addScaled_length (c : ℕ) (xs ys : List ℕ) : (addScaled c xs ys).length = ys.length := by
  unfold addScaled; split_ifs
  · rfl
  · exact addScaled_go_length c xs ys

lemma addScaled_go_getD (c : ℕ) : ∀ (xs ys : List ℕ) (k : ℕ),
    (addScaled.go c xs ys).getD k 0 =
      if k < ys.length then ys.getD k 0 + c * xs.getD k 0 else 0
  | [], ys, k => by
    simp only [addScaled.go, List.getD_nil, mul_zero, add_zero]
    by_cases hk : k < ys.length
    · rw [if_pos hk]
    · rw [if_neg hk, List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
  | _ :: _, [], k => by simp [addScaled.go]
  | x :: xs, y :: ys, 0 => by simp [addScaled.go]
  | x :: xs, y :: ys, k + 1 => by
    simp only [addScaled.go, List.getD_cons_succ, List.length_cons, Nat.add_lt_add_iff_right]
    exact addScaled_go_getD c xs ys k

lemma addScaled_getD (c : ℕ) (xs ys : List ℕ) (k : ℕ) :
    (addScaled c xs ys).getD k 0 =
      if k < ys.length then ys.getD k 0 + c * xs.getD k 0 else 0 := by
  unfold addScaled
  by_cases hc : c = 0
  · subst hc; simp only [beq_self_eq_true, ↓reduceIte, zero_mul, add_zero]
    by_cases hk : k < ys.length
    · rw [if_pos hk]
    · rw [if_neg hk, List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
  · rw [if_neg (by simp [hc])]; exact addScaled_go_getD c xs ys k

lemma polyMulRaw_length : ∀ (as bs acc : List ℕ), (polyMulRaw as bs acc).length = acc.length
  | [], _, acc => rfl
  | _ :: _, _, [] => rfl
  | a :: as, bs, c :: acc => by
    unfold polyMulRaw
    have hlen : (addScaled a bs (c :: acc)).length = acc.length + 1 := addScaled_length a bs (c :: acc)
    cases h : addScaled a bs (c :: acc) with
    | nil => rw [h] at hlen; simp at hlen
    | cons hd tl =>
      rw [h] at hlen
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen ⊢
      rw [polyMulRaw_length as bs tl, hlen]

lemma polyMulRaw_getD : ∀ (as bs acc : List ℕ) (k : ℕ),
    (polyMulRaw as bs acc).getD k 0 =
      if k < acc.length then
        acc.getD k 0 + ∑ i ∈ Finset.range (k + 1), as.getD i 0 * bs.getD (k - i) 0
      else 0
  | [], bs, acc, k => by
    simp only [polyMulRaw, List.getD_nil, zero_mul, Finset.sum_const_zero, add_zero]
    by_cases hk : k < acc.length
    · rw [if_pos hk]
    · rw [if_neg hk, List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
  | _ :: _, _, [], k => by simp [polyMulRaw]
  | a :: as, bs, c :: acc, k => by
    unfold polyMulRaw
    have hlen : (addScaled a bs (c :: acc)).length = acc.length + 1 := addScaled_length a bs (c :: acc)
    cases h : addScaled a bs (c :: acc) with
    | nil => rw [h] at hlen; simp at hlen
    | cons hd tl =>
      have htl_len : tl.length = acc.length := by rw [h] at hlen; simpa using hlen
      have hhd : hd = c + a * bs.getD 0 0 := by
        have := addScaled_getD a bs (c :: acc) 0; rw [h] at this; simpa using this
      have htl : ∀ j, tl.getD j 0 =
          if j < acc.length then acc.getD j 0 + a * bs.getD (j + 1) 0 else 0 := by
        intro j; have := addScaled_getD a bs (c :: acc) (j + 1); rw [h] at this; simpa using this
      cases k with
      | zero => simp [hhd]
      | succ k =>
        simp only [List.getD_cons_succ, List.length_cons, Nat.add_lt_add_iff_right]
        rw [polyMulRaw_getD as bs tl k, htl_len, htl k]
        by_cases hk : k < acc.length
        · rw [if_pos hk, if_pos hk, if_pos hk]
          conv_rhs => rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, List.getD_cons_zero, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
          ring
        · rw [if_neg hk, if_neg hk]

lemma list_getD_map_of_lt {α β : Type*} (xs : List α) (f : α → β) (d₁ : α) (d₂ : β)
    {k : ℕ} (hk : k < xs.length) :
    (xs.map f).getD k d₂ = f (xs.getD k d₁) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih (by simpa using hk)

def ListLo1 (L : ℕ) (u : List ℕ) (p : Polynomial ℝ) : Prop :=
  u.length = L ∧ ∀ k < L, ((u.getD k 0 : ℕ) : ℝ) / (scaleS1 : ℝ) ≤ p.coeff k

def ListHi1 (L : ℕ) (u : List ℕ) (p : Polynomial ℝ) : Prop :=
  u.length = L ∧ ∀ k < L, p.coeff k ≤ ((u.getD k 0 : ℕ) : ℝ) / (scaleS1 : ℝ)

lemma polyMulLo_sound {L : ℕ} {u v : List ℕ} {p q : Polynomial ℝ}
    (hu : ListLo1 L u p) (hv : ListLo1 L v q) :
    ListLo1 L (polyMulLo L u v) (p * q) := by
  refine ⟨by simp [polyMulLo, polyMulRaw_length], ?_⟩
  intro k hk
  have hlen : (polyMulRaw u v (List.replicate L 0)).length = L := by
    rw [polyMulRaw_length, List.length_replicate]
  have hrep : (List.replicate L 0).getD k 0 = 0 := by simp
  rw [polyMulLo, list_getD_map_of_lt _ _ 0 0 (by omega),
      polyMulRaw_getD, List.length_replicate, if_pos hk, hrep, zero_add]
  have h1 : (((∑ i ∈ Finset.range (k + 1), u.getD i 0 * v.getD (k - i) 0) / scaleS1 : ℕ) : ℝ) /
      (scaleS1 : ℝ) ≤
      ((∑ i ∈ Finset.range (k + 1), u.getD i 0 * v.getD (k - i) 0 : ℕ) : ℝ) /
      ((scaleS1 : ℝ) * (scaleS1 : ℝ)) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (nat_div_cast_le _ _) scaleS1_pos.le
  refine le_trans h1 ?_
  rw [Nat.cast_sum, Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.cast_mul, show ((u.getD i 0 : ℝ) * (v.getD (k - i) 0 : ℝ)) / ((scaleS1 : ℝ) * (scaleS1 : ℝ)) =
      ((u.getD i 0 : ℝ) / (scaleS1 : ℝ)) * ((v.getD (k - i) 0 : ℝ) / (scaleS1 : ℝ)) by ring]
  have hpu : 0 ≤ p.coeff i := le_trans (by positivity) (hu.2 i (by omega))
  exact mul_le_mul (hu.2 i (by omega)) (hv.2 (k - i) (by omega)) (by positivity) hpu

lemma polyMulHi_sound {L : ℕ} {u v : List ℕ} {p q : Polynomial ℝ}
    (hp : PolyNonneg p) (hq : PolyNonneg q)
    (hu : ListHi1 L u p) (hv : ListHi1 L v q) :
    ListHi1 L (polyMulHi L u v) (p * q) := by
  refine ⟨by simp [polyMulHi, polyMulRaw_length], ?_⟩
  intro k hk
  have hlen : (polyMulRaw u v (List.replicate L 0)).length = L := by
    rw [polyMulRaw_length, List.length_replicate]
  have hrep : (List.replicate L 0).getD k 0 = 0 := by simp
  rw [polyMulHi, list_getD_map_of_lt _ _ 0 0 (by omega),
      polyMulRaw_getD, List.length_replicate, if_pos hk, hrep, zero_add]
  have hSpos : 0 < scaleS1 := by unfold scaleS1; positivity
  have hceil : ((∑ i ∈ Finset.range (k + 1), u.getD i 0 * v.getD (k - i) 0 : ℕ) : ℝ) /
      ((scaleS1 : ℝ) * (scaleS1 : ℝ)) ≤
      ((ceilDiv (∑ i ∈ Finset.range (k + 1), u.getD i 0 * v.getD (k - i) 0) scaleS1 : ℕ) : ℝ) /
      (scaleS1 : ℝ) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (le_ceilDiv_cast _ scaleS1 hSpos) scaleS1_pos.le
  refine le_trans ?_ hceil
  rw [Nat.cast_sum, Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.cast_mul, show ((u.getD i 0 : ℝ) * (v.getD (k - i) 0 : ℝ)) / ((scaleS1 : ℝ) * (scaleS1 : ℝ)) =
      ((u.getD i 0 : ℝ) / (scaleS1 : ℝ)) * ((v.getD (k - i) 0 : ℝ) / (scaleS1 : ℝ)) by ring]
  exact mul_le_mul (hu.2 i (by omega)) (hv.2 (k - i) (by omega)) (hq (k - i)) (by positivity)

lemma polyPowLoFuel_sound (L : ℕ) : ∀ (f e : ℕ) (u acc : List ℕ) (p q : Polynomial ℝ),
    e < 2 ^ f → ListLo1 L u p → ListLo1 L acc q →
    ListLo1 L (polyPowLoFuel L f e u acc) (q * p ^ e) := by
  intro f
  induction f with
  | zero =>
    intro e u acc p q he _ hacc
    have he0 : e = 0 := by omega
    subst he0; simp [polyPowLoFuel, hacc]
  | succ f ih =>
    intro e u acc p q he hu hacc
    unfold polyPowLoFuel
    by_cases he0 : e = 0
    · subst he0; simp [hacc]
    · rw [if_neg (by simp [he0])]
      by_cases he1 : e = 1
      · subst he1; simp only [beq_self_eq_true, ↓reduceIte, pow_one]
        exact polyMulLo_sound hacc hu
      · rw [if_neg (by simp [he1])]
        have hdiv_lt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
        by_cases hodd : e % 2 = 1
        · rw [if_pos (by simp [hodd])]
          have hgoal : q * p ^ e = (q * p) * (p * p) ^ (e / 2) := by
            rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
          rw [hgoal]
          exact ih (e / 2) _ _ (p * p) (q * p) hdiv_lt (polyMulLo_sound hu hu) (polyMulLo_sound hacc hu)
        · rw [if_neg (by simp [hodd])]
          have hgoal : q * p ^ e = q * (p * p) ^ (e / 2) := by
            rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
          rw [hgoal]
          exact ih (e / 2) _ _ (p * p) q hdiv_lt (polyMulLo_sound hu hu) hacc

lemma polyPowHiFuel_sound (L : ℕ) : ∀ (f e : ℕ) (u acc : List ℕ) (p q : Polynomial ℝ),
    e < 2 ^ f → PolyNonneg p → PolyNonneg q → ListHi1 L u p → ListHi1 L acc q →
    ListHi1 L (polyPowHiFuel L f e u acc) (q * p ^ e) := by
  intro f
  induction f with
  | zero =>
    intro e u acc p q he _ _ _ hacc
    have he0 : e = 0 := by omega
    subst he0; simp [polyPowHiFuel, hacc]
  | succ f ih =>
    intro e u acc p q he hp hq hu hacc
    unfold polyPowHiFuel
    by_cases he0 : e = 0
    · subst he0; simp [hacc]
    · rw [if_neg (by simp [he0])]
      by_cases he1 : e = 1
      · subst he1; simp only [beq_self_eq_true, ↓reduceIte, pow_one]
        exact polyMulHi_sound hq hp hacc hu
      · rw [if_neg (by simp [he1])]
        have hdiv_lt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
        by_cases hodd : e % 2 = 1
        · rw [if_pos (by simp [hodd])]
          have hgoal : q * p ^ e = (q * p) * (p * p) ^ (e / 2) := by
            rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
          rw [hgoal]
          exact ih (e / 2) _ _ (p * p) (q * p) hdiv_lt
            (polyNonneg_mul hp hp) (polyNonneg_mul hq hp)
            (polyMulHi_sound hp hp hu hu) (polyMulHi_sound hq hp hacc hu)
        · rw [if_neg (by simp [hodd])]
          have hgoal : q * p ^ e = q * (p * p) ^ (e / 2) := by
            rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
          rw [hgoal]
          exact ih (e / 2) _ _ (p * p) q hdiv_lt
            (polyNonneg_mul hp hp) hq (polyMulHi_sound hp hp hu hu) hacc

lemma foldl_add_eq_sum (xs : List ℕ) :
    xs.foldl (· + ·) 0 = ∑ k ∈ Finset.range xs.length, xs.getD k 0 := by
  have hgen : ∀ (ys : List ℕ) (init : ℕ),
      ys.foldl (· + ·) init = init + ∑ k ∈ Finset.range ys.length, ys.getD k 0 := by
    intro ys
    induction ys with
    | nil => intro init; simp
    | cons y ys ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, Finset.sum_range_succ',
        List.getD_cons_zero, List.getD_cons_succ]
      rw [ih (init + y)]; ring
  simpa using hgen xs 0

lemma zipIdx_getD_of_lt (xs : List ℕ) (i k : ℕ) (hk : k < xs.length) :
    (xs.zipIdx i).getD k (0, 0) = (xs.getD k 0, i + k) := by
  induction xs generalizing i k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.zipIdx_cons, List.getD_cons_succ]
      rw [ih (i + 1) k (by simpa using hk)]
      congr 1; omega

lemma stepBounds6a_sound {a : ℕ → ℝ} (ha : IsA375448 a)
    {m : ℕ} (hm2 : 2 ≤ m) (hm64 : m < 64)
    {lo hi : List ℕ} (hlo_len : lo.length = m) (hhi_len : hi.length = m)
    (hlo : ∀ j, 1 ≤ j → j < m → ((lo.getD j 0 : ℕ) : ℝ) / (scaleS1 : ℝ) ≤ bSeq a j)
    (hhi : ∀ j, 1 ≤ j → j < m → bSeq a j ≤ ((hi.getD j 0 : ℕ) : ℝ) / (scaleS1 : ℝ))
    {nl nh : ℕ} (hstep : stepBounds6a m lo hi = some (nl, nh)) :
    ((nl : ℕ) : ℝ) / (scaleS1 : ℝ) ≤ bSeq a m ∧
    bSeq a m ≤ ((nh : ℕ) : ℝ) / (scaleS1 : ℝ) := by
  set n := m + 1
  have hS1pos : 0 < scaleS1 := by unfold scaleS1; positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_nonneg : PolyNonneg (Pprev a n) := by
    apply polyNonneg_truncPoly
    intro j hj
    cases j with
    | zero => simp [a_zero_eq_one ha]
    | succ j =>
      have hbj : 0 ≤ bSeq a (j + 1) := le_trans (by positivity) (hlo (j + 1) (by omega) (by omega))
      unfold bSeq at hbj
      have haj : 0 ≤ a (j + 1) := by
        have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ (j + 2) := by positivity
        exact (div_nonneg_iff.mp hbj).resolve_right (fun h => by linarith) |>.1
      exact div_nonneg haj (by positivity)
  set pLo := scaleS1 :: (lo.tail.zipIdx 1).map (fun (v, j) =>
    mulLoN scaleS1 (v * j) (powLoN scaleS1 (divLoN scaleS1 j n) j)) ++ [0]
  set pHi := scaleS1 :: (hi.tail.zipIdx 1).map (fun (v, j) =>
    mulHiN scaleS1 (v * j) (powHiN scaleS1 (divHiN scaleS1 j n) j)) ++ [0]
  have hpLo_lo : ListLo1 n pLo (Pprev a n) := by
    have hlen_tail : lo.tail.length = m - 1 := by rw [List.length_tail, hlo_len]
    refine ⟨by simp [pLo, hlen_tail]; omega, ?_⟩
    intro k hk
    rw [Pprev, coeff_truncPoly]
    cases k with
    | zero =>
      rw [if_pos (by omega)]
      simp [pLo, a_zero_eq_one ha, div_self scaleS1_pos.ne']
    | succ k =>
      by_cases hkm : k + 1 < m
      · rw [if_pos (by omega)]
        have hklt : k < ((lo.tail.zipIdx 1).map (fun (v, j) =>
            mulLoN scaleS1 (v * j) (powLoN scaleS1 (divLoN scaleS1 j n) j))).length := by
          simp [hlen_tail]; omega
        have hget : pLo.getD (k + 1) 0 =
            mulLoN scaleS1 (lo.getD (k + 1) 0 * (k + 1))
              (powLoN scaleS1 (divLoN scaleS1 (k + 1) n) (k + 1)) := by
          dsimp only [pLo]
          rw [List.cons_append, List.getD_cons_succ, List.getD_append _ _ _ _ hklt,
              list_getD_map_of_lt _ _ (0, 0) 0 (by simp [hlen_tail]; omega),
              zipIdx_getD_of_lt _ 1 k (by omega)]
          have htail_get : lo.tail.getD k 0 = lo.getD (k + 1) 0 := by
            cases lo with
            | nil => simp at hlo_len; omega
            | cons x xs => simp
          rw [htail_get, show 1 + k = k + 1 by omega]
        rw [hget]
        have hcoeff_eq : a (k + 1) / (n : ℝ) ^ (k + 1) =
            (bSeq a (k + 1) * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k + 1) := by
          unfold bSeq
          have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_pow, pow_succ ((k + 1 : ℕ) : ℝ) (k + 1)]
          field_simp [hnpos.ne', hkpos.ne']
        rw [hcoeff_eq]
        apply mulLoN_le hS1pos
        · rw [Nat.cast_mul, mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right (hlo (k + 1) (by omega) hkm) (by positivity)
        · exact powLoN_le hS1pos (by omega) (divLoN_le hS1pos (by omega))
      · have hkeq : k + 1 = m := by omega
        rw [if_neg (by omega)]
        have hget0 : pLo.getD (k + 1) 0 = 0 := by
          dsimp only [pLo]
          rw [List.cons_append, List.getD_cons_succ, List.getD_append_right]
          · simp [hlen_tail, show k - (m - 1) = 0 by omega]
          · simp [hlen_tail]; omega
        rw [hget0]; simp
  have hpHi_hi : ListHi1 n pHi (Pprev a n) := by
    have hlen_tail : hi.tail.length = m - 1 := by rw [List.length_tail, hhi_len]
    refine ⟨by simp [pHi, hlen_tail]; omega, ?_⟩
    intro k hk
    rw [Pprev, coeff_truncPoly]
    cases k with
    | zero =>
      rw [if_pos (by omega)]
      simp [pHi, a_zero_eq_one ha, div_self scaleS1_pos.ne']
    | succ k =>
      by_cases hkm : k + 1 < m
      · rw [if_pos (by omega)]
        have hklt : k < ((hi.tail.zipIdx 1).map (fun (v, j) =>
            mulHiN scaleS1 (v * j) (powHiN scaleS1 (divHiN scaleS1 j n) j))).length := by
          simp [hlen_tail]; omega
        have hget : pHi.getD (k + 1) 0 =
            mulHiN scaleS1 (hi.getD (k + 1) 0 * (k + 1))
              (powHiN scaleS1 (divHiN scaleS1 (k + 1) n) (k + 1)) := by
          dsimp only [pHi]
          rw [List.cons_append, List.getD_cons_succ, List.getD_append _ _ _ _ hklt,
              list_getD_map_of_lt _ _ (0, 0) 0 (by simp [hlen_tail]; omega),
              zipIdx_getD_of_lt _ 1 k (by omega)]
          have htail_get : hi.tail.getD k 0 = hi.getD (k + 1) 0 := by
            cases hi with
            | nil => simp at hhi_len; omega
            | cons x xs => simp
          rw [htail_get, show 1 + k = k + 1 by omega]
        rw [hget]
        have hcoeff_eq : a (k + 1) / (n : ℝ) ^ (k + 1) =
            (bSeq a (k + 1) * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k + 1) := by
          unfold bSeq
          have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_pow, pow_succ ((k + 1 : ℕ) : ℝ) (k + 1)]
          field_simp [hnpos.ne', hkpos.ne']
        rw [hcoeff_eq]
        have hbj0 : 0 ≤ bSeq a (k + 1) := le_trans (by positivity) (hlo (k + 1) (by omega) hkm)
        apply le_mulHiN hS1pos (mul_nonneg hbj0 (by positivity)) (by positivity)
        · rw [Nat.cast_mul, mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right (hhi (k + 1) (by omega) hkm) (by positivity)
        · exact le_powHiN hS1pos (by omega) (by positivity) (le_divHiN hS1pos (by omega))
      · rw [if_neg (by omega)]; positivity
  -- Power bounds
  have h1lo : ListLo1 n (scaleS1 :: List.replicate (n - 1) 0) 1 := by
    refine ⟨by simp; omega, ?_⟩
    intro k hk; cases k with
    | zero => simp [div_self scaleS1_pos.ne']
    | succ k => simp [List.getD_replicate, Polynomial.coeff_one]
  have h1hi : ListHi1 n (scaleS1 :: List.replicate (n - 1) 0) 1 := by
    refine ⟨by simp; omega, ?_⟩
    intro k hk; cases k with
    | zero => simp [div_self scaleS1_pos.ne']
    | succ k => simp [List.getD_replicate, Polynomial.coeff_one]
  have hpowLo : ListLo1 n (polyPowLo n n pLo) ((Pprev a n) ^ n) := by
    simpa [polyPowLo] using polyPowLoFuel_sound n 7 n pLo _ (Pprev a n) 1 (by omega) hpLo_lo h1lo
  have hpowHi : ListHi1 n (polyPowHi n n pHi) ((Pprev a n) ^ n) := by
    simpa [polyPowHi] using polyPowHiFuel_sound n 7 n pHi _ (Pprev a n) 1 (by omega)
      hp_nonneg polyNonneg_one hpHi_hi h1hi
  -- Sum bounds
  set Sreal := ∑ k ∈ Finset.range n, ((Pprev a n) ^ n).coeff k
  set sLo := (polyPowLo n n pLo).foldl (· + ·) 0
  set sHi := (polyPowHi n n pHi).foldl (· + ·) 0
  have hsLo_le : (sLo : ℝ) / (scaleS1 : ℝ) ≤ Sreal := by
    dsimp only [sLo, Sreal]
    rw [foldl_add_eq_sum, hpowLo.1, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun k hk => hpowLo.2 k (Finset.mem_range.mp hk)
  have hsHi_ge : Sreal ≤ (sHi : ℝ) / (scaleS1 : ℝ) := by
    dsimp only [sHi, Sreal]
    rw [foldl_add_eq_sum, hpowHi.1, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun k hk => hpowHi.2 k (Finset.mem_range.mp hk)
  -- Unpack stepBounds6a = some (nl, nh)
  unfold stepBounds6a at hstep
  dsimp only at hstep
  split_ifs at hstep with hcond1 hcond2
  · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hnl, hnh⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1 hcond2
    rcases hcond1 with ⟨htHi_le, htLo_le⟩
    rcases hcond2 with ⟨hrmLo_pos, hrmHi_pos⟩
    have hrec := recurrence_bSeq ha (m := m) (by omega)
    set tLo := sLo / (n * n)
    set tHi := ceilDiv sHi (n * n)
    have htLo_le_real : (tLo : ℝ) / (scaleS1 : ℝ) ≤ (1 / (n : ℝ) ^ 2) * Sreal := by
      calc (tLo : ℝ) / (scaleS1 : ℝ)
          ≤ ((sLo : ℝ) / ((n * n : ℕ) : ℝ)) / (scaleS1 : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_cast_le _ _) scaleS1_pos.le
        _ = (1 / (n : ℝ) ^ 2) * ((sLo : ℝ) / (scaleS1 : ℝ)) := by push_cast; ring
        _ ≤ (1 / (n : ℝ) ^ 2) * Sreal := mul_le_mul_of_nonneg_left hsLo_le (by positivity)
    have htHi_ge_real : (1 / (n : ℝ) ^ 2) * Sreal ≤ (tHi : ℝ) / (scaleS1 : ℝ) := by
      calc (1 / (n : ℝ) ^ 2) * Sreal
          ≤ (1 / (n : ℝ) ^ 2) * ((sHi : ℝ) / (scaleS1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsHi_ge (by positivity)
        _ = ((sHi : ℝ) / ((n * n : ℕ) : ℝ)) / (scaleS1 : ℝ) := by push_cast; ring
        _ ≤ (tHi : ℝ) / (scaleS1 : ℝ) :=
            div_le_div_of_nonneg_right (le_ceilDiv_cast _ _ (by positivity)) scaleS1_pos.le
    set rmLo := powLoN scaleS1 (divLoN scaleS1 m n) n
    set rmHi := powHiN scaleS1 (divHiN scaleS1 m n) n
    have hrmLo_le : (rmLo : ℝ) / (scaleS1 : ℝ) ≤ ((m : ℝ) / (n : ℝ)) ^ n :=
      powLoN_le hS1pos (by omega) (divLoN_le hS1pos (by omega))
    have hrmHi_ge : ((m : ℝ) / (n : ℝ)) ^ n ≤ (rmHi : ℝ) / (scaleS1 : ℝ) :=
      le_powHiN hS1pos (by omega) (by positivity) (le_divHiN hS1pos (by omega))
    have hrem_lo : ((scaleS1 - tHi : ℕ) : ℝ) / (scaleS1 : ℝ) ≤ 1 - (1 / (n : ℝ) ^ 2) * Sreal := by
      rw [Nat.cast_sub htHi_le, sub_div, div_self scaleS1_pos.ne']; linarith
    have hrem_hi : 1 - (1 / (n : ℝ) ^ 2) * Sreal ≤ ((scaleS1 - tLo : ℕ) : ℝ) / (scaleS1 : ℝ) := by
      rw [Nat.cast_sub htLo_le, sub_div, div_self scaleS1_pos.ne']; linarith
    have hmn_pos : (0 : ℝ) < ((m : ℝ) / (n : ℝ)) ^ n := by positivity
    have hrmLo_rpos : (0 : ℝ) < (rmLo : ℝ) / (scaleS1 : ℝ) := by
      have : (0 : ℝ) < (rmLo : ℝ) := Nat.cast_pos.mpr hrmLo_pos; positivity
    have hrmHi_rpos : (0 : ℝ) < (rmHi : ℝ) / (scaleS1 : ℝ) := by
      have : (0 : ℝ) < (rmHi : ℝ) := Nat.cast_pos.mpr hrmHi_pos; positivity
    constructor
    · rw [← hnl]
      have h1 : ((divLoN scaleS1 (scaleS1 - tHi) rmHi : ℕ) : ℝ) / (scaleS1 : ℝ) ≤
          ((scaleS1 - tHi : ℕ) : ℝ) / (rmHi : ℝ) := divLoN_le hS1pos hrmHi_pos
      have h2 : ((scaleS1 - tHi : ℕ) : ℝ) / (rmHi : ℝ) =
          (((scaleS1 - tHi : ℕ) : ℝ) / (scaleS1 : ℝ)) / ((rmHi : ℝ) / (scaleS1 : ℝ)) := by
        field_simp [scaleS1_pos.ne']
      rw [h2] at h1
      have h3 : (((scaleS1 - tHi : ℕ) : ℝ) / (scaleS1 : ℝ)) / ((rmHi : ℝ) / (scaleS1 : ℝ)) ≤
          (1 - (1 / (n : ℝ) ^ 2) * Sreal) / (((m : ℝ) / (n : ℝ)) ^ n) := by
        calc _ ≤ (1 - (1 / (n : ℝ) ^ 2) * Sreal) / ((rmHi : ℝ) / (scaleS1 : ℝ)) :=
              div_le_div_of_nonneg_right hrem_lo hrmHi_rpos.le
          _ ≤ (1 - (1 / (n : ℝ) ^ 2) * Sreal) / (((m : ℝ) / (n : ℝ)) ^ n) :=
              div_le_div_of_nonneg_left (le_trans (by positivity) hrem_lo) hmn_pos hrmHi_ge
      have h4 : (1 - (1 / (n : ℝ) ^ 2) * Sreal) / (((m : ℝ) / (n : ℝ)) ^ n) = bSeq a m := by
        rw [← hrec, mul_div_cancel_right₀ _ hmn_pos.ne']
      linarith
    · rw [← hnh]
      have h1 : ((scaleS1 - tLo : ℕ) : ℝ) / (rmLo : ℝ) ≤
          ((divHiN scaleS1 (scaleS1 - tLo) rmLo : ℕ) : ℝ) / (scaleS1 : ℝ) :=
        le_divHiN hS1pos hrmLo_pos
      have h2 : ((scaleS1 - tLo : ℕ) : ℝ) / (rmLo : ℝ) =
          (((scaleS1 - tLo : ℕ) : ℝ) / (scaleS1 : ℝ)) / ((rmLo : ℝ) / (scaleS1 : ℝ)) := by
        field_simp [scaleS1_pos.ne']
      rw [h2] at h1
      have h3 : (1 - (1 / (n : ℝ) ^ 2) * Sreal) / (((m : ℝ) / (n : ℝ)) ^ n) ≤
          (((scaleS1 - tLo : ℕ) : ℝ) / (scaleS1 : ℝ)) / ((rmLo : ℝ) / (scaleS1 : ℝ)) := by
        calc _ ≤ (((scaleS1 - tLo : ℕ) : ℝ) / (scaleS1 : ℝ)) / (((m : ℝ) / (n : ℝ)) ^ n) :=
              div_le_div_of_nonneg_right hrem_hi hmn_pos.le
          _ ≤ (((scaleS1 - tLo : ℕ) : ℝ) / (scaleS1 : ℝ)) / ((rmLo : ℝ) / (scaleS1 : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hrmLo_rpos hrmLo_le
      have h4 : (1 - (1 / (n : ℝ) ^ 2) * Sreal) / (((m : ℝ) / (n : ℝ)) ^ n) = bSeq a m := by
        rw [← hrec, mul_div_cancel_right₀ _ hmn_pos.ne']
      linarith

lemma runSteps6a_sound {a : ℕ → ℝ} (ha : IsA375448 a) :
    ∀ (k : ℕ) (lo hi lo' hi' : List ℕ),
      2 ≤ lo.length → lo.length + k ≤ 64 → lo.length = hi.length →
      (∀ j, 1 ≤ j → j < lo.length → ((lo.getD j 0 : ℕ) : ℝ) / (scaleS1 : ℝ) ≤ bSeq a j) →
      (∀ j, 1 ≤ j → j < hi.length → bSeq a j ≤ ((hi.getD j 0 : ℕ) : ℝ) / (scaleS1 : ℝ)) →
      runSteps6a k lo hi = some (lo', hi') →
      lo'.length = lo.length + k ∧ hi'.length = hi.length + k ∧
      (∀ j, 1 ≤ j → j < lo'.length → ((lo'.getD j 0 : ℕ) : ℝ) / (scaleS1 : ℝ) ≤ bSeq a j) ∧
      (∀ j, 1 ≤ j → j < hi'.length → bSeq a j ≤ ((hi'.getD j 0 : ℕ) : ℝ) / (scaleS1 : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro lo hi lo' hi' _ _ _ hlo hhi hrun
    simp only [runSteps6a, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨by simp, by simp, hlo, hhi⟩
  | succ k ih =>
    intro lo hi lo' hi' hlen2 hlen64 hlenEq hlo hhi hrun
    unfold runSteps6a at hrun
    dsimp only at hrun
    cases hs : stepBounds6a lo.length lo hi with
    | none => rw [hs] at hrun; simp at hrun
    | some p =>
      rw [hs] at hrun
      rcases p with ⟨nl, nh⟩
      have hstep := stepBounds6a_sound ha hlen2 (by omega) rfl hlenEq.symm hlo
        (by intro j hj1 hjlt; exact hhi j hj1 (hlenEq ▸ hjlt)) hs
      have hlo' : ∀ j, 1 ≤ j → j < (lo ++ [nl]).length →
          (((lo ++ [nl]).getD j 0 : ℕ) : ℝ) / (scaleS1 : ℝ) ≤ bSeq a j := by
        intro j hj1 hjlt
        simp only [List.length_append, List.length_singleton] at hjlt
        by_cases hj : j < lo.length
        · rw [List.getD_append _ _ _ _ hj]; exact hlo j hj1 hj
        · have hjeq : j = lo.length := by omega
          subst hjeq
          rw [List.getD_append_right]; · simp [hstep.1]
          · exact le_rfl
      have hhi' : ∀ j, 1 ≤ j → j < (hi ++ [nh]).length →
          bSeq a j ≤ (((hi ++ [nh]).getD j 0 : ℕ) : ℝ) / (scaleS1 : ℝ) := by
        intro j hj1 hjlt
        simp only [List.length_append, List.length_singleton] at hjlt
        by_cases hj : j < hi.length
        · rw [List.getD_append _ _ _ _ hj]; exact hhi j hj1 hj
        · have hjeq : j = hi.length := by omega
          subst hjeq
          rw [List.getD_append_right]; · rw [← hlenEq]; simp [hstep.2]
          · exact le_rfl
      have hres := ih (lo ++ [nl]) (hi ++ [nh]) lo' hi'
        (by simp; omega) (by simp; omega) (by simp [hlenEq]) hlo' hhi' hrun
      refine ⟨?_, ?_, hres.2.2.1, hres.2.2.2⟩
      · rw [hres.1]; simp; omega
      · rw [hres.2.1]; simp; omega

-- Constants and tables soundness at `scaleS2 = 2^30`

lemma scaleS2_pos_nat : 0 < scaleS2 := by unfold scaleS2; positivity

lemma eLoN_le : (eLoN : ℝ) / (scaleS2 : ℝ) ≤ Real.exp 1 :=
  le_trans (divLoN_le scaleS2_pos_nat (by norm_num)) (by linarith [exp_one_gt_271828])

lemma le_eHiN : Real.exp 1 ≤ (eHiN : ℝ) / (scaleS2 : ℝ) :=
  le_trans (by linarith [exp_one_lt_271829]) (le_divHiN scaleS2_pos_nat (by norm_num))

lemma einvLoN_le : (einvLoN : ℝ) / (scaleS2 : ℝ) ≤ Real.exp (-1) :=
  le_trans (divLoN_le scaleS2_pos_nat (by norm_num)) (by linarith [exp_neg_one_gt])

lemma le_einvHiN : Real.exp (-1) ≤ (einvHiN : ℝ) / (scaleS2 : ℝ) :=
  le_trans (by linarith [exp_neg_one_lt]) (le_divHiN scaleS2_pos_nat (by norm_num))

lemma le_exp3HiN : Real.exp 3 ≤ (exp3HiN : ℝ) / (scaleS2 : ℝ) := by
  rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul, pow_succ, pow_two]
  unfold exp3HiN
  exact le_mulHiN scaleS2_pos_nat (by positivity) (Real.exp_pos 1).le
    (le_mulHiN scaleS2_pos_nat (Real.exp_pos 1).le (Real.exp_pos 1).le le_eHiN le_eHiN) le_eHiN

lemma le_exp97HiN : Real.exp (9 / 7 : ℝ) ≤ (exp97HiN : ℝ) / (scaleS2 : ℝ) :=
  le_trans (by linarith [exp_nine_sevenths_lt]) (le_divHiN scaleS2_pos_nat (by norm_num))

lemma le_expAnyHiN {x : ℝ} {xN : ℕ} (hx0 : 0 ≤ x) (hx : x ≤ (xN : ℝ) / (scaleS2 : ℝ))
    (hk : xN / scaleS2 < 1024) :
    Real.exp x ≤ (expAnyHiN xN : ℝ) / (scaleS2 : ℝ) := by
  unfold expAnyHiN
  set k := xN / scaleS2
  set rem := xN % scaleS2
  have hdiv : rem + scaleS2 * k = xN := by
    rw [add_comm]; exact Nat.div_add_mod xN scaleS2
  have hrem_lt : rem < scaleS2 := Nat.mod_lt xN scaleS2_pos_nat
  have hrem_le1 : (rem : ℝ) / (scaleS2 : ℝ) ≤ 1 := by
    rw [div_le_one scaleS2_pos]; exact_mod_cast hrem_lt.le
  have hx_le : x ≤ (rem : ℝ) / (scaleS2 : ℝ) + (k : ℝ) := by
    have hR : (xN : ℝ) / (scaleS2 : ℝ) = (rem : ℝ) / (scaleS2 : ℝ) + (k : ℝ) := by
      have : (rem : ℝ) + (scaleS2 : ℝ) * (k : ℝ) = (xN : ℝ) := by exact_mod_cast hdiv
      field_simp [scaleS2_pos.ne']; linarith
    linarith
  have h1 : Real.exp ((rem : ℝ) / (scaleS2 : ℝ)) ≤
      ((scaleS2 + rem + mulHiN scaleS2 rem rem : ℕ) : ℝ) / (scaleS2 : ℝ) := by
    have hsq := exp_le_one_add_add_sq (by positivity) hrem_le1
    have hmul := le_mulHiN scaleS2_pos_nat (by positivity) (by positivity) (le_refl ((rem : ℝ) / (scaleS2 : ℝ)))
      (le_refl ((rem : ℝ) / (scaleS2 : ℝ)))
    rw [← sq] at hmul
    push_cast
    rw [add_div, add_div, div_self scaleS2_pos.ne']
    linarith
  have h2 : Real.exp (k : ℝ) ≤ (powHiN scaleS2 eHiN k : ℝ) / (scaleS2 : ℝ) := by
    rw [show (k : ℝ) = (k : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact le_powHiN scaleS2_pos_nat hk (Real.exp_pos 1).le le_eHiN
  calc Real.exp x ≤ Real.exp ((rem : ℝ) / (scaleS2 : ℝ) + (k : ℝ)) := Real.exp_le_exp.mpr hx_le
    _ = Real.exp ((rem : ℝ) / (scaleS2 : ℝ)) * Real.exp (k : ℝ) := Real.exp_add _ _
    _ ≤ ((mulHiN scaleS2 (scaleS2 + rem + mulHiN scaleS2 rem rem) (powHiN scaleS2 eHiN k) : ℕ) : ℝ) /
        (scaleS2 : ℝ) :=
      le_mulHiN scaleS2_pos_nat (Real.exp_pos _).le (Real.exp_pos _).le h1 h2

lemma buildKTab_sound : ∀ (k r tLo tHi sLo sHi epLo epHi : ℕ),
    ((tLo : ℝ) / (scaleS2 : ℝ) ≤ (3 : ℝ) ^ r / (r.factorial : ℝ)) →
    ((3 : ℝ) ^ r / (r.factorial : ℝ) ≤ (tHi : ℝ) / (scaleS2 : ℝ)) →
    ((sLo : ℝ) / (scaleS2 : ℝ) ≤ ∑ s ∈ Finset.range (r + 1), (3 : ℝ) ^ s / (s.factorial : ℝ)) →
    (∑ s ∈ Finset.range (r + 1), (3 : ℝ) ^ s / (s.factorial : ℝ) ≤ (sHi : ℝ) / (scaleS2 : ℝ)) →
    ((epLo : ℝ) / (scaleS2 : ℝ) ≤ Real.exp (-((r + 1 : ℕ) : ℝ))) →
    (Real.exp (-((r + 1 : ℕ) : ℝ)) ≤ (epHi : ℝ) / (scaleS2 : ℝ)) →
    (buildKTab k r tLo tHi sLo sHi epLo epHi).length = k ∧
    ∀ i < k,
      (((buildKTab k r tLo tHi sLo sHi epLo epHi).getD i (0, 0)).1 : ℝ) / (scaleS2 : ℝ) ≤ KLim (r + i) ∧
      KLim (r + i) ≤ (((buildKTab k r tLo tHi sLo sHi epLo epHi).getD i (0, 0)).2 : ℝ) / (scaleS2 : ℝ) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _; simp [buildKTab]
  | succ k ih =>
    intro r tLo tHi sLo sHi epLo epHi htLo htHi hsLo hsHi hepLo hepHi
    have ht_step_lo : (((tLo * 3) / (r + 1) : ℕ) : ℝ) / (scaleS2 : ℝ) ≤
        (3 : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
      rw [pow_succ, Nat.factorial_succ]
      have hpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      calc (((tLo * 3) / (r + 1) : ℕ) : ℝ) / (scaleS2 : ℝ)
          ≤ ((tLo * 3 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) / (scaleS2 : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_cast_le _ _) scaleS2_pos.le
        _ = ((tLo : ℝ) / (scaleS2 : ℝ)) * (3 / ((r + 1 : ℕ) : ℝ)) := by push_cast; ring
        _ ≤ ((3 : ℝ) ^ r / (r.factorial : ℝ)) * (3 / ((r + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right htLo (by positivity)
        _ = (3 : ℝ) ^ r * 3 / (((r + 1) * r.factorial : ℕ) : ℝ) := by
            push_cast; field_simp
    have ht_step_hi : (3 : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ) ≤
        ((ceilDiv (tHi * 3) (r + 1) : ℕ) : ℝ) / (scaleS2 : ℝ) := by
      rw [pow_succ, Nat.factorial_succ]
      calc (3 : ℝ) ^ r * 3 / (((r + 1) * r.factorial : ℕ) : ℝ)
          = ((3 : ℝ) ^ r / (r.factorial : ℝ)) * (3 / ((r + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp
        _ ≤ ((tHi : ℝ) / (scaleS2 : ℝ)) * (3 / ((r + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right htHi (by positivity)
        _ = ((tHi * 3 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) / (scaleS2 : ℝ) := by push_cast; ring
        _ ≤ ((ceilDiv (tHi * 3) (r + 1) : ℕ) : ℝ) / (scaleS2 : ℝ) :=
            div_le_div_of_nonneg_right (le_ceilDiv_cast _ _ (by omega)) scaleS2_pos.le
    have hs_step_lo : (((sLo + (tLo * 3) / (r + 1) : ℕ) : ℝ) / (scaleS2 : ℝ)) ≤
        ∑ s ∈ Finset.range (r + 1 + 1), (3 : ℝ) ^ s / (s.factorial : ℝ) := by
      rw [Finset.sum_range_succ, Nat.cast_add, add_div]; linarith
    have hs_step_hi : ∑ s ∈ Finset.range (r + 1 + 1), (3 : ℝ) ^ s / (s.factorial : ℝ) ≤
        (((sHi + ceilDiv (tHi * 3) (r + 1) : ℕ) : ℝ) / (scaleS2 : ℝ)) := by
      rw [Finset.sum_range_succ, Nat.cast_add, add_div]; linarith
    have hep_eq : Real.exp (-((r + 1 + 1 : ℕ) : ℝ)) = Real.exp (-((r + 1 : ℕ) : ℝ)) * Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hep_step_lo : (mulLoN scaleS2 epLo einvLoN : ℝ) / (scaleS2 : ℝ) ≤
        Real.exp (-((r + 1 + 1 : ℕ) : ℝ)) := by
      rw [hep_eq]; exact mulLoN_le scaleS2_pos_nat hepLo einvLoN_le
    have hep_step_hi : Real.exp (-((r + 1 + 1 : ℕ) : ℝ)) ≤
        (mulHiN scaleS2 epHi einvHiN : ℝ) / (scaleS2 : ℝ) := by
      rw [hep_eq]; exact le_mulHiN scaleS2_pos_nat (Real.exp_pos _).le (Real.exp_pos _).le hepHi le_einvHiN
    have hrec := ih (r + 1) _ _ _ _ _ _ ht_step_lo ht_step_hi hs_step_lo hs_step_hi hep_step_lo hep_step_hi
    refine ⟨by simp [buildKTab, hrec.1], ?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [buildKTab, List.getD_cons_zero, Nat.add_zero]
      unfold KLim
      exact ⟨mulLoN_le scaleS2_pos_nat hepLo hsLo,
        le_mulHiN scaleS2_pos_nat (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity) hepHi hsHi⟩
    | succ i =>
      simp only [buildKTab, List.getD_cons_succ]
      have := hrec.2 i (by omega)
      rwa [show r + 1 + i = r + (i + 1) by omega] at this

lemma KTab_sound : KTab.length = 36 ∧ ∀ r < 36,
    ((KTab.getD r (0, 0)).1 : ℝ) / (scaleS2 : ℝ) ≤ KLim r ∧
    KLim r ≤ ((KTab.getD r (0, 0)).2 : ℝ) / (scaleS2 : ℝ) := by
  have h := buildKTab_sound 36 0 scaleS2 scaleS2 scaleS2 scaleS2 einvLoN einvHiN
    (by simp [div_self scaleS2_pos.ne']) (by simp [div_self scaleS2_pos.ne'])
    (by simp [div_self scaleS2_pos.ne']) (by simp [div_self scaleS2_pos.ne'])
    (by simpa using einvLoN_le) (by simpa using le_einvHiN)
  simpa [KTab] using h

lemma buildVHiTab_sound : ∀ (k s uPrev : ℕ), 1 ≤ s →
    |uSeq (s - 1)| ≤ (uPrev : ℝ) / (scaleS2 : ℝ) →
    (buildVHiTab k s uPrev).length = k ∧
    ∀ i < k, vSeq (s + i) ≤ ((buildVHiTab k s uPrev).getD i 0 : ℝ) / (scaleS2 : ℝ) := by
  intro k
  induction k with
  | zero => intro _ _ _ _; simp [buildVHiTab]
  | succ k ih =>
    intro s uPrev hs1 hu
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv : vSeq s ≤ ((ceilDiv (uPrev * (s + 3)) s : ℕ) : ℝ) / (scaleS2 : ℝ) := by
      unfold vSeq
      have h13 : 1 + 3 / (s : ℝ) = ((s + 3 : ℕ) : ℝ) / (s : ℝ) := by
        push_cast; field_simp [hspos.ne']
      rw [h13]
      calc (((s + 3 : ℕ) : ℝ) / (s : ℝ)) * |uSeq (s - 1)|
          ≤ (((s + 3 : ℕ) : ℝ) / (s : ℝ)) * ((uPrev : ℝ) / (scaleS2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu (by positivity)
        _ = ((uPrev * (s + 3) : ℕ) : ℝ) / (s : ℝ) / (scaleS2 : ℝ) := by push_cast; ring
        _ ≤ ((ceilDiv (uPrev * (s + 3)) s : ℕ) : ℝ) / (scaleS2 : ℝ) :=
            div_le_div_of_nonneg_right (le_ceilDiv_cast _ _ (by omega)) scaleS2_pos.le
    have hu_next : |uSeq s| ≤ (mulHiN scaleS2 uPrev (divHiN scaleS2 (3 * 100000) (s * 271828)) : ℝ) /
        (scaleS2 : ℝ) := by
      have hrel : |uSeq s| = |uSeq (s - 1)| * (3 * Real.exp (-1) / (s : ℝ)) := by
        unfold uSeq
        have hs_eq : s = (s - 1) + 1 := by omega
        conv_lhs => rw [hs_eq, pow_succ, Nat.factorial_succ]
        rw [abs_div, abs_mul, abs_pow, abs_neg,
            abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.exp (-1)),
            abs_of_pos (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Nat.factorial_pos _))),
            abs_div, abs_pow, abs_neg,
            abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.exp (-1)),
            abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        push_cast
        have hcast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast hs_eq.symm
        rw [hcast]; ring
      rw [hrel]
      have hrat : 3 * Real.exp (-1) / (s : ℝ) ≤
          (divHiN scaleS2 (3 * 100000) (s * 271828) : ℝ) / (scaleS2 : ℝ) := by
        have h1 : 3 * Real.exp (-1) / (s : ℝ) ≤ ((3 * 100000 : ℕ) : ℝ) / ((s * 271828 : ℕ) : ℝ) := by
          push_cast
          have := exp_neg_one_lt
          rw [div_le_div_iff₀ hspos (by positivity)]
          nlinarith
        exact le_trans h1 (le_divHiN scaleS2_pos_nat (by omega))
      exact le_mulHiN scaleS2_pos_nat (abs_nonneg _) (by positivity) hu hrat
    have hrec := ih (s + 1) _ (by omega) (by simpa using hu_next)
    refine ⟨by simp [buildVHiTab, hrec.1], ?_⟩
    intro i hi
    cases i with
    | zero => simp only [buildVHiTab, List.getD_cons_zero, Nat.add_zero]; exact hv
    | succ i =>
      simp only [buildVHiTab, List.getD_cons_succ]
      have := hrec.2 i (by omega)
      rwa [show s + 1 + i = s + (i + 1) by omega] at this

lemma vHiTab_sound : vHiTab.length = 16 ∧
    ∀ i < 16, vSeq (i + 1) ≤ (vHiTab.getD i 0 : ℝ) / (scaleS2 : ℝ) := by
  have h := buildVHiTab_sound 16 1 scaleS2 le_rfl (by simp [uSeq, div_self scaleS2_pos.ne'])
  refine ⟨h.1, fun i hi => ?_⟩
  simpa [vHiTab, add_comm] using h.2 i hi

lemma maxList_ge {xs : List ℕ} {i : ℕ} (hi : i < xs.length) : xs.getD i 0 ≤ maxList xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [maxList]
    | succ i =>
      simp only [List.getD_cons_succ, maxList]
      exact le_trans (ih (by simpa using hi)) (le_max_right _ _)

lemma dotListHi_sound : ∀ (vs ds : List ℕ) (f g : ℕ → ℝ),
    vs.length ≤ ds.length →
    (∀ i < vs.length, 0 ≤ f i ∧ f i ≤ (vs.getD i 0 : ℝ) / (scaleS2 : ℝ)) →
    (∀ i < vs.length, 0 ≤ g i ∧ g i ≤ (ds.getD i 0 : ℝ) / (scaleS2 : ℝ)) →
    ∑ i ∈ Finset.range vs.length, f i * g i ≤ (dotListHi vs ds : ℝ) / (scaleS2 : ℝ) := by
  intro vs
  induction vs with
  | nil => intro ds f g _ _ _; simp [dotListHi]
  | cons v vs ih =>
    intro ds f g hlen hf hg
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      simp only [List.length_cons, dotListHi, Finset.sum_range_succ', Nat.cast_add, add_div]
      have h0 := le_mulHiN scaleS2_pos_nat (hf 0 (by simp)).1 (hg 0 (by simp)).1
        (by simpa using (hf 0 (by simp)).2) (by simpa using (hg 0 (by simp)).2)
      have hrest := ih ds (fun i => f (i + 1)) (fun i => g (i + 1)) (by simpa using hlen)
        (fun i hi => by simpa using hf (i + 1) (by simp; omega))
        (fun i hi => by simpa using hg (i + 1) (by simp; omega))
      linarith

lemma sumKLo_sound : ∀ (ks bs : List (ℕ × ℕ)) (bl : List ℕ) (f g : ℕ → ℝ),
    bl.length ≤ ks.length →
    (∀ i < bl.length, ((ks.getD i (0, 0)).1 : ℝ) / (scaleS2 : ℝ) ≤ f i) →
    (∀ i < bl.length, (bl.getD i 0 : ℝ) / (scaleS2 : ℝ) ≤ g i) →
    (sumKLo ks bl : ℝ) / (scaleS2 : ℝ) ≤ ∑ i ∈ Finset.range bl.length, f i * g i := by
  intro ks
  induction ks with
  | nil =>
    intro _ bl f g hlen _ _
    have h0 : bl.length = 0 := by simpa using hlen
    cases bl with
    | nil => simp [sumKLo]
    | cons _ _ => simp at h0
  | cons k ks ih =>
    intro _ bl f g hlen hf hg
    cases bl with
    | nil => simp [sumKLo]
    | cons b bs =>
      simp only [List.length_cons, sumKLo, Finset.sum_range_succ', Nat.cast_add, add_div]
      have h0 := mulLoN_le scaleS2_pos_nat (by simpa using hf 0 (by simp)) (by simpa using hg 0 (by simp))
      have hrest := ih [] bs (fun i => f (i + 1)) (fun i => g (i + 1)) (by simpa using hlen)
        (fun i hi => by simpa using hf (i + 1) (by simp; omega))
        (fun i hi => by simpa using hg (i + 1) (by simp; omega))
      linarith

lemma sumKHi_sound : ∀ (ks : List (ℕ × ℕ)) (bh : List ℕ) (f g : ℕ → ℝ),
    bh.length ≤ ks.length →
    (∀ i < bh.length, 0 ≤ f i ∧ f i ≤ ((ks.getD i (0, 0)).2 : ℝ) / (scaleS2 : ℝ)) →
    (∀ i < bh.length, 0 ≤ g i ∧ g i ≤ (bh.getD i 0 : ℝ) / (scaleS2 : ℝ)) →
    ∑ i ∈ Finset.range bh.length, f i * g i ≤ (sumKHi ks bh : ℝ) / (scaleS2 : ℝ) := by
  intro ks
  induction ks with
  | nil =>
    intro bh f g hlen _ _
    have h0 : bh.length = 0 := by simpa using hlen
    cases bh with
    | nil => simp [sumKHi]
    | cons _ _ => simp at h0
  | cons k ks ih =>
    intro bh f g hlen hf hg
    cases bh with
    | nil => simp [sumKHi]
    | cons b bs =>
      simp only [List.length_cons, sumKHi, Finset.sum_range_succ', Nat.cast_add, add_div]
      have h0 := le_mulHiN scaleS2_pos_nat (hf 0 (by simp)).1 (hg 0 (by simp)).1
        (by simpa using (hf 0 (by simp)).2) (by simpa using (hg 0 (by simp)).2)
      have hrest := ih bs (fun i => f (i + 1)) (fun i => g (i + 1)) (by simpa using hlen)
        (fun i hi => by simpa using hf (i + 1) (by simp; omega))
        (fun i hi => by simpa using hg (i + 1) (by simp; omega))
      linarith

lemma buildInitDRev_sound {a : ℕ → ℝ} (lo2 hi2 : List ℕ)
    (hlo : ∀ j, 1 ≤ j → j < 36 → (lo2.getD j 0 : ℝ) / (scaleS2 : ℝ) ≤ bSeq a j)
    (hhi : ∀ j, 1 ≤ j → j < 36 → bSeq a j ≤ (hi2.getD j 0 : ℝ) / (scaleS2 : ℝ)) :
    ∀ (k : ℕ) (loRev hiRev dRev : List ℕ),
      loRev.length + k ≤ 35 → hiRev.length = loRev.length → dRev.length = loRev.length →
      (∀ i < loRev.length, (loRev.getD i 0 : ℝ) / (scaleS2 : ℝ) ≤ bSeq a (loRev.length - i)) →
      (∀ i < hiRev.length, bSeq a (hiRev.length - i) ≤ (hiRev.getD i 0 : ℝ) / (scaleS2 : ℝ)) →
      (∀ i < dRev.length, |Dseq a (dRev.length - i)| ≤ (dRev.getD i 0 : ℝ) / (scaleS2 : ℝ)) →
      (buildInitDRev lo2 hi2 k loRev hiRev dRev).length = loRev.length + k ∧
      ∀ i < loRev.length + k,
        |Dseq a (loRev.length + k - i)| ≤
          ((buildInitDRev lo2 hi2 k loRev hiRev dRev).getD i 0 : ℝ) / (scaleS2 : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro loRev hiRev dRev _ _ hdl _ _ hd
    simp only [buildInitDRev, Nat.add_zero]
    exact ⟨hdl, fun i hi => by rw [← hdl]; exact hd i (by omega)⟩
  | succ k ih =>
    intro loRev hiRev dRev hk hhl hdl hloR hhiR hdR
    set m := loRev.length + 1
    set loRev' := lo2.getD m 0 :: loRev
    set hiRev' := hi2.getD m 0 :: hiRev
    have hloR' : ∀ i < loRev'.length, (loRev'.getD i 0 : ℝ) / (scaleS2 : ℝ) ≤ bSeq a (loRev'.length - i) := by
      intro i hi
      cases i with
      | zero => simpa [loRev', m] using hlo m (by omega) (by omega)
      | succ i =>
        simp only [loRev', List.length_cons, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
        exact hloR i (by simpa [loRev'] using hi)
    have hhiR' : ∀ i < hiRev'.length, bSeq a (hiRev'.length - i) ≤ (hiRev'.getD i 0 : ℝ) / (scaleS2 : ℝ) := by
      intro i hi
      cases i with
      | zero =>
        simp only [hiRev', List.length_cons, List.getD_cons_zero, Nat.sub_zero, hhl]
        exact hhi m (by omega) (by omega)
      | succ i =>
        simp only [hiRev', List.length_cons, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
        exact hhiR i (by simpa [hiRev'] using hi)
    have hskLo : (sumKLo KTab loRev' : ℝ) / (scaleS2 : ℝ) ≤ Sker a m := by
      have h := sumKLo_sound KTab [] loRev' KLim (fun r => bSeq a (m - r))
        (by rw [KTab_sound.1]; simp [loRev']; omega)
        (fun i hi => (KTab_sound.2 i (by simp [loRev'] at hi; omega)).1)
        (fun i hi => by simpa [loRev', m] using hloR' i hi)
      simpa [Sker, loRev', m] using h
    have hskHi : Sker a m ≤ (sumKHi KTab hiRev' : ℝ) / (scaleS2 : ℝ) := by
      have h := sumKHi_sound KTab hiRev' KLim (fun r => bSeq a (m - r))
        (by rw [KTab_sound.1]; simp [hiRev', hhl]; omega)
        (fun i hi => ⟨KLim_nonneg i, (KTab_sound.2 i (by simp [hiRev', hhl] at hi; omega)).2⟩)
        (fun i hi => by
          have hbnn : 0 ≤ bSeq a (m - i) := by
            have := hloR' i (by simp [loRev', hiRev', hhl] at hi ⊢; omega)
            simp [loRev', m] at this
            exact le_trans (by positivity) this
          exact ⟨hbnn, by simpa [hiRev', hhl, m] using hhiR' i hi⟩)
      simpa [Sker, hiRev', hhl, m] using h
    set skLo := sumKLo KTab loRev'
    set skHi := sumKHi KTab hiRev'
    set d1 := if scaleS2 > skLo then scaleS2 - skLo else 0
    set d2 := if skHi > scaleS2 then skHi - scaleS2 else 0
    have hd_new : |Dseq a m| ≤ ((max d1 d2 : ℕ) : ℝ) / (scaleS2 : ℝ) := by
      unfold Dseq
      rw [abs_le]
      constructor
      · have hle : Sker a m - 1 ≤ (d2 : ℝ) / (scaleS2 : ℝ) := by
          dsimp only [d2]
          split_ifs with hgt
          · rw [Nat.cast_sub (le_of_lt hgt), sub_div, div_self scaleS2_pos.ne']; linarith
          · have hgt' : skHi ≤ scaleS2 := Nat.le_of_not_lt hgt
            have : (skHi : ℝ) / (scaleS2 : ℝ) ≤ 1 := by
              rw [div_le_one scaleS2_pos]; exact_mod_cast hgt'
            simp only [Nat.cast_zero, zero_div]; linarith
        have hmax : (d2 : ℝ) / (scaleS2 : ℝ) ≤ ((max d1 d2 : ℕ) : ℝ) / (scaleS2 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast le_max_right d1 d2) scaleS2_pos.le
        linarith
      · have hle : 1 - Sker a m ≤ (d1 : ℝ) / (scaleS2 : ℝ) := by
          dsimp only [d1]
          split_ifs with hgt
          · rw [Nat.cast_sub (le_of_lt hgt), sub_div, div_self scaleS2_pos.ne']; linarith
          · have hgt' : scaleS2 ≤ skLo := Nat.le_of_not_lt hgt
            have : 1 ≤ (skLo : ℝ) / (scaleS2 : ℝ) := by
              rw [one_le_div scaleS2_pos]; exact_mod_cast hgt'
            simp only [Nat.cast_zero, zero_div]; linarith
        have hmax : (d1 : ℝ) / (scaleS2 : ℝ) ≤ ((max d1 d2 : ℕ) : ℝ) / (scaleS2 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast le_max_left d1 d2) scaleS2_pos.le
        linarith
    have hdR' : ∀ i < (max d1 d2 :: dRev).length,
        |Dseq a ((max d1 d2 :: dRev).length - i)| ≤
          ((max d1 d2 :: dRev).getD i 0 : ℝ) / (scaleS2 : ℝ) := by
      intro i hi
      cases i with
      | zero => simpa [hdl, m] using hd_new
      | succ i =>
        simp only [List.length_cons, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
        exact hdR i (by simpa using hi)
    have hres := ih loRev' hiRev' (max d1 d2 :: dRev) (by simp [loRev']; omega)
      (by simp [loRev', hiRev', hhl]) (by simp [loRev', hdl]) hloR' hhiR' hdR'
    simpa [buildInitDRev, loRev', hiRev', m, skLo, skHi, d1, d2, add_assoc, add_comm, add_left_comm] using hres

lemma sumS1Fwd_sound (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hn1024 : n < 1024) :
    ∀ (bs : List ℕ) (j0 : ℕ), j0 + bs.length ≤ n →
      (∀ i < bs.length, |bSeq a (j0 + i)| ≤ (bs.getD i 0 : ℝ) / (scaleS2 : ℝ)) →
      ∑ j ∈ Finset.Ico j0 (j0 + bs.length), |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j ≤
        (sumS1Fwd n j0 bs : ℝ) / (scaleS2 : ℝ) := by
  intro bs
  induction bs with
  | nil => intro j0 _ _; simp [sumS1Fwd]
  | cons b bs ih =>
    intro j0 hle hb
    simp only [List.length_cons, sumS1Fwd, Nat.cast_add, add_div]
    have hu : Finset.Ico j0 (j0 + (bs.length + 1)) = {j0} ∪ Finset.Ico (j0 + 1) (j0 + 1 + bs.length) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hd : Disjoint ({j0} : Finset ℕ) (Finset.Ico (j0 + 1) (j0 + 1 + bs.length)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
    rw [hu, Finset.sum_union hd, Finset.sum_singleton]
    have h0 : |bSeq a j0| * (j0 : ℝ) * ((j0 : ℝ) / (n : ℝ)) ^ j0 ≤
        (mulHiN scaleS2 (b * j0) (powHiN scaleS2 (divHiN scaleS2 j0 n) j0) : ℝ) / (scaleS2 : ℝ) := by
      apply le_mulHiN scaleS2_pos_nat (by positivity) (by positivity)
      · rw [Nat.cast_mul, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (by simpa using hb 0 (by simp)) (by positivity)
      · exact le_powHiN scaleS2_pos_nat (by omega) (by positivity) (le_divHiN scaleS2_pos_nat (by omega))
    have hrest := ih (j0 + 1) (by simp only [List.length_cons] at hle; omega) (fun i hi => by
      have := hb (i + 1) (by simp; omega)
      rwa [show j0 + (i + 1) = j0 + 1 + i by omega, List.getD_cons_succ] at this)
    linarith

lemma sumSrFwd_sound (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hn1024 : n < 1024) :
    ∀ (bs : List ℕ) (j0 : ℕ), j0 + bs.length ≤ n →
      (∀ i < bs.length, |bSeq a (j0 + i)| ≤ (bs.getD i 0 : ℝ) / (scaleS2 : ℝ)) →
      ∑ j ∈ Finset.Ico j0 (j0 + bs.length),
          |bSeq a j| * (j : ℝ) * (3 * (j : ℝ) / (7 * (n : ℝ))) ^ j ≤
        (sumSrFwd n j0 bs : ℝ) / (scaleS2 : ℝ) := by
  intro bs
  induction bs with
  | nil => intro j0 _ _; simp [sumSrFwd]
  | cons b bs ih =>
    intro j0 hle hb
    simp only [List.length_cons, sumSrFwd, Nat.cast_add, add_div]
    have hu : Finset.Ico j0 (j0 + (bs.length + 1)) = {j0} ∪ Finset.Ico (j0 + 1) (j0 + 1 + bs.length) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hd : Disjoint ({j0} : Finset ℕ) (Finset.Ico (j0 + 1) (j0 + 1 + bs.length)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
    rw [hu, Finset.sum_union hd, Finset.sum_singleton]
    have h0 : |bSeq a j0| * (j0 : ℝ) * (3 * (j0 : ℝ) / (7 * (n : ℝ))) ^ j0 ≤
        (mulHiN scaleS2 (b * j0) (powHiN scaleS2 (divHiN scaleS2 (3 * j0) (7 * n)) j0) : ℝ) / (scaleS2 : ℝ) := by
      apply le_mulHiN scaleS2_pos_nat (by positivity) (by positivity)
      · rw [Nat.cast_mul, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (by simpa using hb 0 (by simp)) (by positivity)
      · apply le_powHiN scaleS2_pos_nat (by omega) (by positivity)
        have := le_divHiN (S := scaleS2) (a := 3 * j0) (b := 7 * n) scaleS2_pos_nat (by omega)
        push_cast at this; exact this
    have hrest := ih (j0 + 1) (by simp only [List.length_cons] at hle; omega) (fun i hi => by
      have := hb (i + 1) (by simp; omega)
      rwa [show j0 + (i + 1) = j0 + 1 + i by omega, List.getD_cons_succ] at this)
    linarith

lemma sumE3Loop_sound (a : ℕ → ℝ) (m : ℕ) (hm : 3 ≤ m) (hm500 : m < 500) :
    ∀ (rem r bnLo bnHi tLo tHi : ℕ) (ks : List (ℕ × ℕ)) (bs : List ℕ),
      1 ≤ r → r + rem ≤ m + 1 → rem ≤ ks.length → rem ≤ bs.length →
      ((tLo : ℝ) / (scaleS2 : ℝ) ≤ (m.choose (r - 1) : ℝ) * (3 / ((m + 1 : ℕ) : ℝ)) ^ (r - 1)) →
      ((m.choose (r - 1) : ℝ) * (3 / ((m + 1 : ℕ) : ℝ)) ^ (r - 1) ≤ (tHi : ℝ) / (scaleS2 : ℝ)) →
      ((bnLo : ℝ) / (scaleS2 : ℝ) ≤ Bn (m + 1) (r - 1)) →
      (Bn (m + 1) (r - 1) ≤ (bnHi : ℝ) / (scaleS2 : ℝ)) →
      (∀ i < rem, ((ks.getD i (0, 0)).1 : ℝ) / (scaleS2 : ℝ) ≤ KLim (r + i) ∧
                  KLim (r + i) ≤ ((ks.getD i (0, 0)).2 : ℝ) / (scaleS2 : ℝ)) →
      (∀ i < rem, |bSeq a (m - (r + i))| ≤ (bs.getD i 0 : ℝ) / (scaleS2 : ℝ)) →
      ∑ j ∈ Finset.Ico r (r + rem), |Kn (m + 1) j - KLim j| * |bSeq a (m - j)| ≤
        (sumE3Loop m (m + 1) rem r bnLo bnHi tLo tHi ks bs : ℝ) / (scaleS2 : ℝ) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; simp [sumE3Loop]
  | succ rem ih =>
    intro r bnLo bnHi tLo tHi ks bs hr1 hrm hks hbs htLo htHi hbnLo hbnHi hK hb
    cases ks with
    | nil => simp at hks
    | cons k ks =>
      cases bs with
      | nil => simp at hbs
      | cons b bs =>
        set n := m + 1
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        have hchoose_rel : (m.choose r : ℝ) * (3 / (n : ℝ)) ^ r =
            ((m.choose (r - 1) : ℝ) * (3 / (n : ℝ)) ^ (r - 1)) *
              ((3 * (m - r + 1) : ℕ) : ℝ) / ((r * n : ℕ) : ℝ) := by
          have hr_eq : r = (r - 1) + 1 := by omega
          have hnat : m.choose r * r = m.choose (r - 1) * (m - r + 1) := by
            have := Nat.choose_succ_right_eq m (r - 1)
            rw [← hr_eq] at this
            have hsub : m - (r - 1) = m - r + 1 := by omega
            rw [hsub] at this; linarith
          have hR : (m.choose r : ℝ) * (r : ℝ) = (m.choose (r - 1) : ℝ) * ((m - r + 1 : ℕ) : ℝ) := by
            exact_mod_cast hnat
          rw [show (3 / (n : ℝ)) ^ r = (3 / (n : ℝ)) ^ (r - 1) * (3 / (n : ℝ)) by
            rw [← pow_succ, ← hr_eq]]
          have hR' : (m.choose r : ℝ) = (m.choose (r - 1) : ℝ) * ((m - r + 1 : ℕ) : ℝ) / (r : ℝ) := by
            rw [eq_div_iff hrpos.ne']; exact hR
          rw [hR']
          push_cast [Nat.cast_mul, Nat.cast_add]
          field_simp [hnpos.ne', hrpos.ne']
        set num := 3 * (m - r + 1)
        set den := r * n
        set tLo' := (tLo * num) / den
        set tHi' := ceilDiv (tHi * num) den
        have htLo' : (tLo' : ℝ) / (scaleS2 : ℝ) ≤ (m.choose r : ℝ) * (3 / (n : ℝ)) ^ r := by
          rw [hchoose_rel]
          calc (tLo' : ℝ) / (scaleS2 : ℝ)
              ≤ ((tLo * num : ℕ) : ℝ) / (den : ℝ) / (scaleS2 : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_cast_le _ _) scaleS2_pos.le
            _ = ((tLo : ℝ) / (scaleS2 : ℝ)) * (num : ℝ) / (den : ℝ) := by push_cast; ring
            _ ≤ ((m.choose (r - 1) : ℝ) * (3 / (n : ℝ)) ^ (r - 1)) * (num : ℝ) / (den : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htLo (by positivity)) (by positivity)
        have htHi' : (m.choose r : ℝ) * (3 / (n : ℝ)) ^ r ≤ (tHi' : ℝ) / (scaleS2 : ℝ) := by
          rw [hchoose_rel]
          calc ((m.choose (r - 1) : ℝ) * (3 / (n : ℝ)) ^ (r - 1)) * (num : ℝ) / (den : ℝ)
              ≤ ((tHi : ℝ) / (scaleS2 : ℝ)) * (num : ℝ) / (den : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htHi (by positivity)) (by positivity)
            _ = ((tHi * num : ℕ) : ℝ) / (den : ℝ) / (scaleS2 : ℝ) := by push_cast; ring
            _ ≤ (tHi' : ℝ) / (scaleS2 : ℝ) :=
                div_le_div_of_nonneg_right (le_ceilDiv_cast _ _ (by positivity)) scaleS2_pos.le
        have hBn_succ : Bn n r = Bn n (r - 1) + (m.choose r : ℝ) * (3 / (n : ℝ)) ^ r := by
          unfold Bn
          have hr_eq : r + 1 = (r - 1 + 1) + 1 := by omega
          rw [hr_eq, Finset.sum_range_succ, show n - 1 = m by omega, show r - 1 + 1 = r by omega]
        have hbnLo' : ((bnLo + tLo' : ℕ) : ℝ) / (scaleS2 : ℝ) ≤ Bn n r := by
          rw [hBn_succ, Nat.cast_add bnLo tLo', add_div]; linarith
        have hbnHi' : Bn n r ≤ ((bnHi + tHi' : ℕ) : ℝ) / (scaleS2 : ℝ) := by
          rw [hBn_succ, Nat.cast_add bnHi tHi', add_div]; linarith
        set anLo := powLoN scaleS2 (divLoN scaleS2 (m - r) n) (m - r + 1)
        set anHi := powHiN scaleS2 (divHiN scaleS2 (m - r) n) (m - r + 1)
        have hanLo : (anLo : ℝ) / (scaleS2 : ℝ) ≤ An n r := by
          have := powLoN_le scaleS2_pos_nat (e := m - r + 1) (by omega)
            (divLoN_le scaleS2_pos_nat (a := m - r) (b := n) (by omega))
          simpa [An, n, show m + 1 - 1 - r = m - r by omega, show m + 1 - r = m - r + 1 by omega] using this
        have hanHi : An n r ≤ (anHi : ℝ) / (scaleS2 : ℝ) := by
          have := le_powHiN scaleS2_pos_nat (e := m - r + 1) (by omega) (by positivity)
            (le_divHiN scaleS2_pos_nat (a := m - r) (b := n) (by omega))
          simpa [An, n, show m + 1 - 1 - r = m - r by omega, show m + 1 - r = m - r + 1 by omega] using this
        have hknLo : (mulLoN scaleS2 anLo (bnLo + tLo') : ℝ) / (scaleS2 : ℝ) ≤ Kn n r :=
          mulLoN_le scaleS2_pos_nat hanLo hbnLo'
        have hknHi : Kn n r ≤ (mulHiN scaleS2 anHi (bnHi + tHi') : ℝ) / (scaleS2 : ℝ) :=
          le_mulHiN scaleS2_pos_nat (by unfold An; positivity)
            (by unfold Bn; exact Finset.sum_nonneg fun _ _ => by positivity) hanHi hbnHi'
        set knLo := mulLoN scaleS2 anLo (bnLo + tLo')
        set knHi := mulHiN scaleS2 anHi (bnHi + tHi')
        set d1 := if knHi > k.1 then knHi - k.1 else 0
        set d2 := if k.2 > knLo then k.2 - knLo else 0
        have hk0 := hK 0 (by omega)
        simp only [List.getD_cons_zero, Nat.add_zero] at hk0
        have hdiff_r : |Kn n r - KLim r| ≤ ((max d1 d2 : ℕ) : ℝ) / (scaleS2 : ℝ) := by
          rw [abs_le]; constructor
          · have hle : KLim r - Kn n r ≤ (d2 : ℝ) / (scaleS2 : ℝ) := by
              dsimp only [d2]; split_ifs with hgt
              · rw [Nat.cast_sub (le_of_lt hgt), sub_div]; linarith
              · have hgt' : k.2 ≤ knLo := Nat.le_of_not_lt hgt
                have : (k.2 : ℝ) / (scaleS2 : ℝ) ≤ (knLo : ℝ) / (scaleS2 : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hgt') scaleS2_pos.le
                simp only [Nat.cast_zero, zero_div]; linarith
            have hmax : (d2 : ℝ) / (scaleS2 : ℝ) ≤ ((max d1 d2 : ℕ) : ℝ) / (scaleS2 : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast le_max_right d1 d2) scaleS2_pos.le
            linarith
          · have hle : Kn n r - KLim r ≤ (d1 : ℝ) / (scaleS2 : ℝ) := by
              dsimp only [d1]; split_ifs with hgt
              · rw [Nat.cast_sub (le_of_lt hgt), sub_div]; linarith
              · have hgt' : knHi ≤ k.1 := Nat.le_of_not_lt hgt
                have : (knHi : ℝ) / (scaleS2 : ℝ) ≤ (k.1 : ℝ) / (scaleS2 : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hgt') scaleS2_pos.le
                simp only [Nat.cast_zero, zero_div]; linarith
            have hmax : (d1 : ℝ) / (scaleS2 : ℝ) ≤ ((max d1 d2 : ℕ) : ℝ) / (scaleS2 : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast le_max_left d1 d2) scaleS2_pos.le
            linarith
        have hterm0 : |Kn n r - KLim r| * |bSeq a (m - r)| ≤
            (mulHiN scaleS2 (max d1 d2) b : ℝ) / (scaleS2 : ℝ) :=
          le_mulHiN scaleS2_pos_nat (abs_nonneg _) (abs_nonneg _) hdiff_r
            (by simpa using hb 0 (by omega))
        have hrec := ih (r + 1) (bnLo + tLo') (bnHi + tHi') tLo' tHi' ks bs
          (by omega) (by omega) (by simpa using hks) (by simpa using hbs)
          (by simpa using htLo') (by simpa using htHi') (by simpa using hbnLo') (by simpa using hbnHi')
          (fun i hi => by
            have := hK (i + 1) (by omega)
            simpa [show r + (i + 1) = r + 1 + i by omega] using this)
          (fun i hi => by
            have := hb (i + 1) (by omega)
            simpa [show r + (i + 1) = r + 1 + i by omega] using this)
        have hu : Finset.Ico r (r + (rem + 1)) = {r} ∪ Finset.Ico (r + 1) (r + 1 + rem) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        have hd : Disjoint ({r} : Finset ℕ) (Finset.Ico (r + 1) (r + 1 + rem)) := by
          rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
        rw [hu, Finset.sum_union hd, Finset.sum_singleton]
        simp only [sumE3Loop, Nat.cast_add, add_div]
        linarith

lemma step6b_sound {a : ℕ → ℝ} (ha : IsA375448 a)
    {m b2 b3 b4 b5 : ℕ} (hm36 : 36 ≤ m) (hm450 : m < 450)
    {bRev dRev : List ℕ} (hb_len : bRev.length = m - 1) (hd_len : dRev.length = m - 1)
    (hb_inv : ∀ j, 1 ≤ j → j < m →
      |bSeq a j| ≤ (bRev.getD (m - 1 - j) 0 : ℝ) / (scaleS2 : ℝ) ∧ bRev.getD (m - 1 - j) 0 ≤ 12 * scaleS2)
    (hd_inv : ∀ j, 1 ≤ j → j < m →
      |Dseq a j| ≤ (dRev.getD (m - 1 - j) 0 : ℝ) / (scaleS2 : ℝ) ∧ dRev.getD (m - 1 - j) 0 ≤ 2 * scaleS2)
    (hb2 : |bSeq a 2| ≤ (b2 : ℝ) / (scaleS2 : ℝ))
    (hb3 : |bSeq a 3| ≤ (b3 : ℝ) / (scaleS2 : ℝ))
    (hb4 : |bSeq a 4| ≤ (b4 : ℝ) / (scaleS2 : ℝ))
    (hb5 : |bSeq a 5| ≤ (b5 : ℝ) / (scaleS2 : ℝ))
    {bn dn : ℕ} (hstep : step6b m b2 b3 b4 b5 bRev dRev = some (bn, dn)) :
    |bSeq a m| ≤ (bn : ℝ) / (scaleS2 : ℝ) ∧ bn ≤ 12 * scaleS2 ∧
    |Dseq a m| ≤ (dn : ℝ) / (scaleS2 : ℝ) ∧ dn ≤ 2 * scaleS2 := by
  set n := m + 1
  set H := splitH n
  have hn : 37 ≤ n := by omega
  have hH_ge : 28 ≤ H := by unfold H splitH; omega
  have hH_le : H ≤ m := by unfold H splitH; omega
  have hBcap12 : ∀ j, 1 ≤ j → j < m → |bSeq a j| ≤ 12 := by
    intro j hj1 hjm
    have h1 := (hb_inv j hj1 hjm).1
    have h2 : (bRev.getD (m - 1 - j) 0 : ℝ) / (scaleS2 : ℝ) ≤ 12 := by
      rw [div_le_iff₀ scaleS2_pos]; exact_mod_cast (hb_inv j hj1 hjm).2
    linarith
  have hDcap2 : ∀ j, 1 ≤ j → j < m → |Dseq a j| ≤ 2 := by
    intro j hj1 hjm
    have h1 := (hd_inv j hj1 hjm).1
    have h2 : (dRev.getD (m - 1 - j) 0 : ℝ) / (scaleS2 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ scaleS2_pos]; exact_mod_cast (hd_inv j hj1 hjm).2
    linarith
  -- Unpack step6b
  unfold step6b at hstep
  dsimp only at hstep
  set pairS :=
    if m < 115 then
      let bFwd2 := (bRev.drop (m - H)).reverse.tail
      (n * sumS1Fwd n 2 bFwd2, n * sumSrFwd n 2 bFwd2)
    else
      let s1 :=
        mulHiN scaleS2 b2 (divHiN scaleS2 8 n)
        + mulHiN scaleS2 b3 (divHiN scaleS2 81 (n * n))
        + mulHiN scaleS2 b4 (divHiN scaleS2 1024 (n ^ 3))
        + mulHiN scaleS2 b5 (divHiN scaleS2 15625 (n ^ 4))
        + divHiN scaleS2 (12 * H * H * 46656) (n ^ 5)
        + divHiN scaleS2 (12 * H * H * 32) (n ^ 4)
      let sr :=
        mulHiN scaleS2 b2 (divHiN scaleS2 72 (49 * n))
        + mulHiN scaleS2 b3 (divHiN scaleS2 2187 (343 * n * n))
        + mulHiN scaleS2 b4 (divHiN scaleS2 82944 (2401 * n ^ 3))
        + mulHiN scaleS2 b5 (divHiN scaleS2 3796875 (16807 * n ^ 4))
        + divHiN scaleS2 (12 * H * H * 354) (n ^ 5)
      (s1, sr)
  set nS1 := pairS.1
  set nSr := pairS.2
  have hS1_bound :
      (n : ℝ) * ∑ j ∈ Finset.Ico 2 H, |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j ≤
        (nS1 : ℝ) / (scaleS2 : ℝ) ∧
      (n : ℝ) * ∑ j ∈ Finset.Ico 2 H, |bSeq a j| * (j : ℝ) * (3 * (j : ℝ) / (7 * (n : ℝ))) ^ j ≤
        (nSr : ℝ) / (scaleS2 : ℝ) := by
    dsimp only [nS1, nSr, pairS]
    split_ifs with hm115
    · set bFwd2 := (bRev.drop (m - H)).reverse.tail
      have hlen_drop : (bRev.drop (m - H)).length = H - 1 := by
        rw [List.length_drop, hb_len]; omega
      have hlen_fwd : bFwd2.length = H - 2 := by
        dsimp only [bFwd2]; rw [List.length_tail, List.length_reverse, hlen_drop]; omega
      have hfwd_get : ∀ i < H - 2, bFwd2.getD i 0 = bRev.getD (m - 1 - (2 + i)) 0 := by
        intro i hi
        have hlen_rev : (bRev.drop (m - H)).reverse.length = H - 1 := by
          rw [List.length_reverse, hlen_drop]
        have htail_get : bFwd2.getD i 0 = (bRev.drop (m - H)).reverse.getD (i + 1) 0 := by
          dsimp only [bFwd2]
          cases hr : (bRev.drop (m - H)).reverse with
          | nil => rw [hr] at hlen_rev; simp at hlen_rev; omega
          | cons x xs => simp
        rw [htail_get]
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_reverse,
            List.getElem_drop, ← List.getD_eq_getElem _ _ (by omega)]
        congr 1; omega
      have hbf : ∀ i < bFwd2.length, |bSeq a (2 + i)| ≤ (bFwd2.getD i 0 : ℝ) / (scaleS2 : ℝ) := by
        intro i hi
        rw [hlen_fwd] at hi
        rw [hfwd_get i hi]
        exact (hb_inv (2 + i) (by omega) (by omega)).1
      have h1 := sumS1Fwd_sound a n (by omega) (by omega) bFwd2 2 (by omega) hbf
      have h2 := sumSrFwd_sound a n (by omega) (by omega) bFwd2 2 (by omega) hbf
      rw [hlen_fwd, show 2 + (H - 2) = H by omega] at h1 h2
      constructor
      · rw [Nat.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · rw [Nat.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    · have hn116 : 116 ≤ n := by omega
      have hS1a := n_mul_S1_le_analytic a hn116 (Bcap := 12) (by norm_num) (fun j hj6 hjH => hBcap12 j (by omega) (by omega))
      have hSra := n_mul_Srho_le_analytic a (by omega) (Bcap := 12) (by norm_num) (fun j hj6 hjH => hBcap12 j (by omega) (by omega))
      constructor
      · refine le_trans hS1a ?_
        simp only [Nat.cast_add, add_div]
        have t2 : |bSeq a 2| * (8 / (n : ℝ)) ≤ (mulHiN scaleS2 b2 (divHiN scaleS2 8 n) : ℝ) / (scaleS2 : ℝ) :=
          le_mulHiN scaleS2_pos_nat (abs_nonneg _) (by positivity) hb2
            (by simpa using le_divHiN scaleS2_pos_nat (a := 8) (b := n) (by omega))
        have t3 : |bSeq a 3| * (81 / (n : ℝ) ^ 2) ≤ (mulHiN scaleS2 b3 (divHiN scaleS2 81 (n * n)) : ℝ) / (scaleS2 : ℝ) :=
          le_mulHiN scaleS2_pos_nat (abs_nonneg _) (by positivity) hb3
            (by have := le_divHiN scaleS2_pos_nat (a := 81) (b := n * n) (by positivity); push_cast at this; rwa [← sq] at this)
        have t4 : |bSeq a 4| * (1024 / (n : ℝ) ^ 3) ≤ (mulHiN scaleS2 b4 (divHiN scaleS2 1024 (n ^ 3)) : ℝ) / (scaleS2 : ℝ) :=
          le_mulHiN scaleS2_pos_nat (abs_nonneg _) (by positivity) hb4
            (by have := le_divHiN scaleS2_pos_nat (a := 1024) (b := n ^ 3) (by positivity); push_cast at this; exact this)
        have t5 : |bSeq a 5| * (15625 / (n : ℝ) ^ 4) ≤ (mulHiN scaleS2 b5 (divHiN scaleS2 15625 (n ^ 4)) : ℝ) / (scaleS2 : ℝ) :=
          le_mulHiN scaleS2_pos_nat (abs_nonneg _) (by positivity) hb5
            (by have := le_divHiN scaleS2_pos_nat (a := 15625) (b := n ^ 4) (by positivity); push_cast at this; exact this)
        have t6 : 12 * (H : ℝ) ^ 2 * (46656 / (n : ℝ) ^ 5) ≤ (divHiN scaleS2 (12 * H * H * 46656) (n ^ 5) : ℝ) / (scaleS2 : ℝ) := by
          have := le_divHiN scaleS2_pos_nat (a := 12 * H * H * 46656) (b := n ^ 5) (by positivity)
          push_cast at this; convert this using 1; ring
        have t7 : 12 * (H : ℝ) ^ 2 * (32 / (n : ℝ) ^ 4) ≤ (divHiN scaleS2 (12 * H * H * 32) (n ^ 4) : ℝ) / (scaleS2 : ℝ) := by
          have := le_divHiN scaleS2_pos_nat (a := 12 * H * H * 32) (b := n ^ 4) (by positivity)
          push_cast at this; convert this using 1; ring
        linarith [show (12 : ℝ) * (H : ℝ) ^ 2 * (46656 / (n : ℝ) ^ 5 + 32 / (n : ℝ) ^ 4) =
          12 * (H : ℝ) ^ 2 * (46656 / (n : ℝ) ^ 5) + 12 * (H : ℝ) ^ 2 * (32 / (n : ℝ) ^ 4) by ring]
      · refine le_trans hSra ?_
        simp only [Nat.cast_add, add_div]
        have t2 : |bSeq a 2| * (72 / (49 * (n : ℝ))) ≤ (mulHiN scaleS2 b2 (divHiN scaleS2 72 (49 * n)) : ℝ) / (scaleS2 : ℝ) :=
          le_mulHiN scaleS2_pos_nat (abs_nonneg _) (by positivity) hb2
            (by have := le_divHiN scaleS2_pos_nat (a := 72) (b := 49 * n) (by omega); push_cast at this; exact this)
        have t3 : |bSeq a 3| * (2187 / (343 * (n : ℝ) ^ 2)) ≤ (mulHiN scaleS2 b3 (divHiN scaleS2 2187 (343 * n * n)) : ℝ) / (scaleS2 : ℝ) :=
          le_mulHiN scaleS2_pos_nat (abs_nonneg _) (by positivity) hb3
            (by have := le_divHiN scaleS2_pos_nat (a := 2187) (b := 343 * n * n) (by positivity); push_cast at this; convert this using 1; ring)
        have t4 : |bSeq a 4| * (82944 / (2401 * (n : ℝ) ^ 3)) ≤ (mulHiN scaleS2 b4 (divHiN scaleS2 82944 (2401 * n ^ 3)) : ℝ) / (scaleS2 : ℝ) :=
          le_mulHiN scaleS2_pos_nat (abs_nonneg _) (by positivity) hb4
            (by have := le_divHiN scaleS2_pos_nat (a := 82944) (b := 2401 * n ^ 3) (by positivity); push_cast at this; exact this)
        have t5 : |bSeq a 5| * (3796875 / (16807 * (n : ℝ) ^ 4)) ≤ (mulHiN scaleS2 b5 (divHiN scaleS2 3796875 (16807 * n ^ 4)) : ℝ) / (scaleS2 : ℝ) :=
          le_mulHiN scaleS2_pos_nat (abs_nonneg _) (by positivity) hb5
            (by have := le_divHiN scaleS2_pos_nat (a := 3796875) (b := 16807 * n ^ 4) (by positivity); push_cast at this; exact this)
        have t6 : 12 * (H : ℝ) ^ 2 * (354 / (n : ℝ) ^ 5) ≤ (divHiN scaleS2 (12 * H * H * 354) (n ^ 5) : ℝ) / (scaleS2 : ℝ) := by
          have := le_divHiN scaleS2_pos_nat (a := 12 * H * H * 354) (b := n ^ 5) (by positivity)
          push_cast at this; convert this using 1; ring
        linarith
  set e1 := ceilDiv (mulHiN scaleS2 exp3HiN (expAnyHiN nS1)) (n * n)
  set bBig := maxList (bRev.tail.take (m - 1 - H))
  set e2 := mulHiN scaleS2 (mulHiN scaleS2 (divHiN scaleS2 3 4) bBig)
    (mulHiN scaleS2 nSr (mulHiN scaleS2 exp97HiN (expAnyHiN nSr)))
  set rmax := min (m - H) 12
  set e3Main := sumE3Loop m n rmax 1 scaleS2 scaleS2 scaleS2 scaleS2 KTab.tail bRev
  set e3 := if m - H ≥ 13 then e3Main + e3TailHiN else e3Main
  set e4 := mulHiN scaleS2 (12 * 32 * scaleS2) (powHiN scaleS2 einvHiN (m - H + 2))
  set eeq := e1 + e2 + e3 + e4
  set convD := dotListHi vHiTab dRev + 2 * vTailHiN
  set rhs := baseHiN + mulHiN scaleS2 eHiN eeq + convD
  set mnLo := powLoN scaleS2 (divLoN scaleS2 m n) n
  set lhsLo := mulLoN scaleS2 eLoN mnLo
  set bNew := divHiN scaleS2 rhs lhsLo
  set dNew := eeq + mulHiN scaleS2 (einvHiN - mnLo) bNew
  have hstep' : (if 0 < lhsLo && mnLo ≤ einvHiN && nS1 < 100 * scaleS2 && nSr < 100 * scaleS2 then
      if bNew ≤ 12 * scaleS2 && dNew ≤ 2 * scaleS2 then some (bNew, dNew) else none
    else none) = some (bn, dn) := hstep
  split_ifs at hstep' with hcond1 hcond2
  · simp only [Option.some.injEq, Prod.mk.injEq] at hstep'
    rcases hstep' with ⟨hbn, hdn⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1 hcond2
    rcases hcond1 with ⟨⟨⟨hlhs_pos, hmn_le⟩, hnS1_lt⟩, hnSr_lt⟩
    rcases hcond2 with ⟨hbn_le, hdn_le⟩
    -- Bound |E1 a n| ≤ e1 / scaleS2
    have hE1 : |E1 a n| ≤ (e1 : ℝ) / (scaleS2 : ℝ) := by
      have h1 := abs_E1_le a (n := n) (by omega)
      have hS1_nn : 0 ≤ (n : ℝ) * ∑ j ∈ Finset.Ico 2 H, |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      have hexp1 : Real.exp (3 + (n : ℝ) * ∑ j ∈ Finset.Ico 2 H, |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j) ≤
          (mulHiN scaleS2 exp3HiN (expAnyHiN nS1) : ℝ) / (scaleS2 : ℝ) := by
        rw [Real.exp_add]
        exact le_mulHiN scaleS2_pos_nat (Real.exp_pos 3).le (Real.exp_pos _).le le_exp3HiN
          (le_expAnyHiN hS1_nn hS1_bound.1
            (Nat.div_lt_of_lt_mul (lt_of_lt_of_le hnS1_lt (by rw [mul_comm]; exact Nat.mul_le_mul_right scaleS2 (by decide : 100 ≤ 1024)))))
      calc |E1 a n|
          ≤ Real.exp (3 + (n : ℝ) * ∑ j ∈ Finset.Ico 2 H, |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j) / (n : ℝ) ^ 2 := h1
        _ ≤ ((mulHiN scaleS2 exp3HiN (expAnyHiN nS1) : ℝ) / (scaleS2 : ℝ)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hexp1 (by positivity)
        _ = ((mulHiN scaleS2 exp3HiN (expAnyHiN nS1) : ℝ) / ((n * n : ℕ) : ℝ)) / (scaleS2 : ℝ) := by
            push_cast; ring
        _ ≤ (e1 : ℝ) / (scaleS2 : ℝ) :=
            div_le_div_of_nonneg_right (le_ceilDiv_cast _ _ (by positivity)) scaleS2_pos.le
    -- Bound |E2 a n| ≤ e2 / scaleS2
    have hE2 : |E2 a n| ≤ (e2 : ℝ) / (scaleS2 : ℝ) := by
      have hBbig_bound : ∀ j, H ≤ j → j < n - 2 → |bSeq a j| ≤ (bBig : ℝ) / (scaleS2 : ℝ) := by
        intro j hjH hjn2
        have h1 := (hb_inv j (by omega) (by omega)).1
        have hlen_tail : bRev.tail.length = m - 2 := by rw [List.length_tail, hb_len]; omega
        have hlen_take : (bRev.tail.take (m - 1 - H)).length = m - 1 - H := by
          rw [List.length_take, hlen_tail]; omega
        set idx := m - 2 - j
        have hidx_lt : idx < (bRev.tail.take (m - 1 - H)).length := by omega
        have hget : (bRev.tail.take (m - 1 - H)).getD idx 0 = bRev.getD (m - 1 - j) 0 := by
          rw [List.getD_eq_getElem _ _ hidx_lt, List.getElem_take]
          have htail_get : bRev.tail[idx]'(by omega) = bRev[idx + 1]'(by omega) := by
            cases bRev with
            | nil => simp at hb_len; omega
            | cons x xs => simp
          rw [htail_get, ← List.getD_eq_getElem _ _ (by omega)]
          congr 1; omega
        have hle_max : bRev.getD (m - 1 - j) 0 ≤ bBig := by
          rw [← hget]; exact maxList_ge hidx_lt
        exact le_trans h1 (div_le_div_of_nonneg_right (by exact_mod_cast hle_max) scaleS2_pos.le)
      have h2 := abs_E2_le a (n := n) (by omega) (Bbig := (bBig : ℝ) / (scaleS2 : ℝ)) (by positivity) hBbig_bound
      dsimp only at h2
      set nSrho := (n : ℝ) * ∑ j ∈ Finset.Ico 2 H, |bSeq a j| * (j : ℝ) * (3 * (j : ℝ) / (7 * (n : ℝ))) ^ j
      have hnSrho_nn : 0 ≤ nSrho := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      have hfac1 : (3 / 4 : ℝ) * ((bBig : ℝ) / (scaleS2 : ℝ)) ≤
          (mulHiN scaleS2 (divHiN scaleS2 3 4) bBig : ℝ) / (scaleS2 : ℝ) :=
        le_mulHiN scaleS2_pos_nat (by norm_num) (by positivity)
          (by simpa using le_divHiN scaleS2_pos_nat (a := 3) (b := 4) (by norm_num)) le_rfl
      have hfac2 : Real.exp (9 / 7 + nSrho) ≤
          (mulHiN scaleS2 exp97HiN (expAnyHiN nSr) : ℝ) / (scaleS2 : ℝ) := by
        rw [Real.exp_add]
        exact le_mulHiN scaleS2_pos_nat (Real.exp_pos _).le (Real.exp_pos _).le le_exp97HiN
          (le_expAnyHiN hnSrho_nn hS1_bound.2
            (Nat.div_lt_of_lt_mul (lt_of_lt_of_le hnSr_lt (by rw [mul_comm]; exact Nat.mul_le_mul_right scaleS2 (by decide : 100 ≤ 1024)))))
      have hfac3 : nSrho * Real.exp (9 / 7 + nSrho) ≤
          (mulHiN scaleS2 nSr (mulHiN scaleS2 exp97HiN (expAnyHiN nSr)) : ℝ) / (scaleS2 : ℝ) :=
        le_mulHiN scaleS2_pos_nat hnSrho_nn (Real.exp_pos _).le hS1_bound.2 hfac2
      calc |E2 a n|
          ≤ ((3 / 4 : ℝ) * ((bBig : ℝ) / (scaleS2 : ℝ))) * (nSrho * Real.exp (9 / 7 + nSrho)) := by
            linarith [h2, show (3 / 4 : ℝ) * ((bBig : ℝ) / (scaleS2 : ℝ)) * nSrho * Real.exp (9 / 7 + nSrho) =
              ((3 / 4 : ℝ) * ((bBig : ℝ) / (scaleS2 : ℝ))) * (nSrho * Real.exp (9 / 7 + nSrho)) by ring]
        _ ≤ (e2 : ℝ) / (scaleS2 : ℝ) :=
            le_mulHiN scaleS2_pos_nat (by positivity) (by positivity) hfac1 hfac3
    -- Bound |E3 a m| ≤ e3 / scaleS2
    have hE3 : |E3 a m| ≤ (e3 : ℝ) / (scaleS2 : ℝ) := by
      have hmain_e3 : ∑ j ∈ Finset.Ico 1 (1 + rmax), |Kn n j - KLim j| * |bSeq a (m - j)| ≤
          (e3Main : ℝ) / (scaleS2 : ℝ) := by
        apply sumE3Loop_sound a m (by omega) (by omega) rmax 1 scaleS2 scaleS2 scaleS2 scaleS2 KTab.tail bRev
          le_rfl (by omega)
          (by rw [List.length_tail, KTab_sound.1]; omega)
          (by rw [hb_len]; omega)
          (by simp [div_self scaleS2_pos.ne'])
          (by simp [div_self scaleS2_pos.ne'])
          (by simp [Bn, div_self scaleS2_pos.ne'])
          (by simp [Bn, div_self scaleS2_pos.ne'])
          (fun i hi => by
            have htail_get : KTab.tail.getD i (0, 0) = KTab.getD (i + 1) (0, 0) := by
              have hKlen := KTab_sound.1
              cases hK : KTab with
              | nil => rw [hK] at hKlen; simp at hKlen
              | cons x xs => simp
            rw [htail_get, add_comm 1 i]
            exact KTab_sound.2 (i + 1) (by omega))
          (fun i hi => by
            have := (hb_inv (m - (1 + i)) (by omega) (by omega)).1
            rwa [show m - 1 - (m - (1 + i)) = i by omega] at this)
      unfold E3
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have habs_eq : ∀ r ∈ Finset.Ico 1 (n - H),
          |(Kn n r - KLim r) * bSeq a (m - r)| = |Kn n r - KLim r| * |bSeq a (m - r)| :=
        fun r _ => abs_mul _ _
      rw [Finset.sum_congr rfl habs_eq]
      dsimp only [e3]
      split_ifs with h13
      · have hrmax_eq : rmax = 12 := by omega
        have hu : Finset.Ico 1 (n - H) = Finset.Ico 1 13 ∪ Finset.Ico 13 (n - H) := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hd : Disjoint (Finset.Ico 1 13) (Finset.Ico 13 (n - H)) := by
          rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
        rw [hu, Finset.sum_union hd, Nat.cast_add, add_div]
        rw [hrmax_eq] at hmain_e3
        have htail := abs_E3_tail_le a (m := m) (by omega) (Bcap := 12) (by norm_num) hBcap12
        have htailN : (12 : ℝ) * (5 / 10000 : ℝ) ≤ (e3TailHiN : ℝ) / (scaleS2 : ℝ) := by
          have := le_divHiN scaleS2_pos_nat (a := 60) (b := 10000) (by norm_num)
          unfold e3TailHiN; push_cast at this; linarith
        linarith
      · have hrmax_eq : 1 + rmax = n - H := by omega
        rw [hrmax_eq] at hmain_e3; exact hmain_e3
    -- Bound |E4 a m| ≤ e4 / scaleS2
    have hE4 : |E4 a m| ≤ (e4 : ℝ) / (scaleS2 : ℝ) := by
      have h1 := abs_E4_le a (m := m) (by omega) (Bcap := 12) (by norm_num) hBcap12
      have hpow : (Real.exp (-1)) ^ (m - H + 2) ≤ (powHiN scaleS2 einvHiN (m - H + 2) : ℝ) / (scaleS2 : ℝ) :=
        le_powHiN scaleS2_pos_nat (by omega) (Real.exp_pos _).le le_einvHiN
      have hconst : (12 : ℝ) * 32 ≤ ((12 * 32 * scaleS2 : ℕ) : ℝ) / (scaleS2 : ℝ) := by
        push_cast; field_simp [scaleS2_pos.ne']; norm_num
      rw [show m + 1 - splitH (m + 1) + 1 = m - H + 2 by dsimp only [H, n] at hH_le ⊢; omega] at h1
      exact le_trans h1 (le_mulHiN scaleS2_pos_nat (by norm_num) (by positivity) hconst hpow)
    -- Bound |Eeq a m| ≤ eeq / scaleS2
    have hEeq : |Eeq a m| ≤ (eeq : ℝ) / (scaleS2 : ℝ) := by
      unfold Eeq
      have htri : |E1 a n + E2 a n + E3 a m + E4 a m| ≤ |E1 a n| + |E2 a n| + |E3 a m| + |E4 a m| := by
        have := abs_add_le (E1 a n + E2 a n + E3 a m) (E4 a m)
        have := abs_add_le (E1 a n + E2 a n) (E3 a m)
        have := abs_add_le (E1 a n) (E2 a n)
        linarith
      dsimp only [eeq]; simp only [Nat.cast_add, add_div]; linarith
    -- Bound convolution RHS and LHS of `exact_conv_identity`
    have hbase_bound : |(Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s + uSeq (m - 1)| ≤
        (baseHiN : ℝ) / (scaleS2 : ℝ) := by
      have hu := sum_uSeq_bounds (m := m) (by omega)
      have hum1 := abs_uSeq_le_one_div_million (t := m - 1) (by omega)
      have he1_pos : 0 ≤ Real.exp 1 - 1 := by linarith [exp_one_gt_271828]
      have h1 : |(Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s| ≤
          (mulHiN scaleS2 (eHiN - scaleS2) (divHiN scaleS2 35 100) : ℝ) / (scaleS2 : ℝ) := by
        rw [abs_mul, abs_of_nonneg he1_pos, abs_of_nonneg hu.1]
        have he_sub : Real.exp 1 - 1 ≤ ((eHiN - scaleS2 : ℕ) : ℝ) / (scaleS2 : ℝ) := by
          have hge : scaleS2 ≤ eHiN := by
            have : (1 : ℝ) ≤ (eHiN : ℝ) / (scaleS2 : ℝ) := le_trans (by linarith [exp_one_gt_271828]) le_eHiN
            have : (scaleS2 : ℝ) ≤ (eHiN : ℝ) := (one_le_div scaleS2_pos).mp this
            exact_mod_cast this
          rw [Nat.cast_sub hge, sub_div, div_self scaleS2_pos.ne']
          linarith [le_eHiN]
        have h35 : ∑ s ∈ Finset.range m, uSeq s ≤ (divHiN scaleS2 35 100 : ℝ) / (scaleS2 : ℝ) :=
          le_trans hu.2 (by simpa using le_divHiN scaleS2_pos_nat (a := 35) (b := 100) (by norm_num))
        exact le_mulHiN scaleS2_pos_nat he1_pos hu.1 he_sub h35
      have h2 : |uSeq (m - 1)| ≤ (divHiN scaleS2 1 1000000 : ℝ) / (scaleS2 : ℝ) :=
        le_trans hum1 (by simpa using le_divHiN scaleS2_pos_nat (a := 1) (b := 1000000) (by norm_num))
      unfold baseHiN; rw [Nat.cast_add, add_div]
      linarith [abs_add_le ((Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s) (uSeq (m - 1))]
    have hconvD_bound :
        |∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s)| ≤
          ((dotListHi vHiTab dRev + 2 * vTailHiN : ℕ) : ℝ) / (scaleS2 : ℝ) := by
      have habs : |∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s)| ≤
          ∑ s ∈ Finset.Ico 1 m, vSeq s * |Dseq a (m - s)| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
        unfold vSeq
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 3 / (s : ℝ))]
      have hu : Finset.Ico 1 m = Finset.Ico 1 17 ∪ Finset.Ico 17 m := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Ico 1 17) (Finset.Ico 17 m) := by
        rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      have hhead : ∑ s ∈ Finset.Ico 1 17, vSeq s * |Dseq a (m - s)| ≤
          (dotListHi vHiTab dRev : ℝ) / (scaleS2 : ℝ) := by
        have hre : ∑ s ∈ Finset.Ico 1 17, vSeq s * |Dseq a (m - s)| =
            ∑ i ∈ Finset.range 16, vSeq (i + 1) * |Dseq a (m - (i + 1))| := by
          refine Finset.sum_nbij' (fun s => s - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
          · intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
          · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
          · intro s hs; simp only [Finset.mem_Ico] at hs; omega
          · intro i _; omega
          · intro s hs; have : s - 1 + 1 = s := by have := (Finset.mem_Ico.mp hs).1; omega
            rw [this]
        rw [hre, ← vHiTab_sound.1]
        exact dotListHi_sound vHiTab dRev (fun i => vSeq (i + 1)) (fun i => |Dseq a (m - (i + 1))|)
          (by rw [vHiTab_sound.1, hd_len]; omega)
          (fun i hi => ⟨vSeq_nonneg _, vHiTab_sound.2 i (by rw [vHiTab_sound.1] at hi; exact hi)⟩)
          (fun i hi => by
            rw [vHiTab_sound.1] at hi
            have := (hd_inv (m - (i + 1)) (by omega) (by omega)).1
            rw [show m - 1 - (m - (i + 1)) = i by omega] at this
            exact ⟨abs_nonneg _, this⟩)
      have htail : ∑ s ∈ Finset.Ico 17 m, vSeq s * |Dseq a (m - s)| ≤
          ((2 * vTailHiN : ℕ) : ℝ) / (scaleS2 : ℝ) := by
        have h1 : ∑ s ∈ Finset.Ico 17 m, vSeq s * |Dseq a (m - s)| ≤
            2 * ∑ s ∈ Finset.Ico 17 m, vSeq s := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro s hs
          have hs17 : 17 ≤ s := (Finset.mem_Ico.mp hs).1
          have hsm : s < m := (Finset.mem_Ico.mp hs).2
          have := mul_le_mul_of_nonneg_left (hDcap2 (m - s) (by omega) (by omega)) (vSeq_nonneg s)
          linarith
        have h2 : (1 / 100000 : ℝ) ≤ (vTailHiN : ℝ) / (scaleS2 : ℝ) := by
          simpa [vTailHiN] using le_divHiN scaleS2_pos_nat (a := 1) (b := 100000) (by norm_num)
        have h3 := sum_vSeq_tail_le m
        rw [Nat.cast_mul, mul_div_assoc]; push_cast; linarith
      have hsum : ∑ s ∈ Finset.Ico 1 m, vSeq s * |Dseq a (m - s)| =
          ∑ s ∈ Finset.Ico 1 17, vSeq s * |Dseq a (m - s)| +
          ∑ s ∈ Finset.Ico 17 m, vSeq s * |Dseq a (m - s)| := by
        rw [hu, Finset.sum_union hd]
      rw [Nat.cast_add, add_div]; linarith
    -- Deduce |bSeq a m| ≤ bn / scaleS2 and |Dseq a m| ≤ dn / scaleS2!
    have hmnLo_le : (mnLo : ℝ) / (scaleS2 : ℝ) ≤ ((m : ℝ) / (n : ℝ)) ^ n :=
      powLoN_le scaleS2_pos_nat (by omega) (divLoN_le scaleS2_pos_nat (by omega))
    have hlhsLo_le : (lhsLo : ℝ) / (scaleS2 : ℝ) ≤ Real.exp 1 * ((m : ℝ) / (n : ℝ)) ^ n :=
      mulLoN_le scaleS2_pos_nat eLoN_le hmnLo_le
    have hlhs_rpos : (0 : ℝ) < (lhsLo : ℝ) / (scaleS2 : ℝ) :=
      div_pos (Nat.cast_pos.mpr hlhs_pos) scaleS2_pos
    have hid := exact_conv_identity ha (m := m) (by omega)
    have hrhs_bound : Real.exp 1 * ((m : ℝ) / (n : ℝ)) ^ n * |bSeq a m| ≤ (rhs : ℝ) / (scaleS2 : ℝ) := by
      have hpos_coeff : 0 ≤ Real.exp 1 * ((m : ℝ) / (n : ℝ)) ^ n := by positivity
      rw [← abs_of_nonneg hpos_coeff, ← abs_mul, hid]
      have htri :
          |(Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s + uSeq (m - 1) - Real.exp 1 * Eeq a m +
            ∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s)| ≤
          |(Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s + uSeq (m - 1)| +
          Real.exp 1 * |Eeq a m| +
          |∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s)| := by
        have h1 := abs_add_le ((Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s + uSeq (m - 1) - Real.exp 1 * Eeq a m)
          (∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s))
        have h2 := abs_sub ((Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s + uSeq (m - 1)) (Real.exp 1 * Eeq a m)
        rw [abs_mul, abs_of_pos (Real.exp_pos 1)] at h2
        linarith
      have heEeq : Real.exp 1 * |Eeq a m| ≤ (mulHiN scaleS2 eHiN eeq : ℝ) / (scaleS2 : ℝ) :=
        le_mulHiN scaleS2_pos_nat (Real.exp_pos 1).le (abs_nonneg _) le_eHiN hEeq
      dsimp only [rhs]; simp only [Nat.cast_add, add_div]; linarith
    have hb_new : |bSeq a m| ≤ (bn : ℝ) / (scaleS2 : ℝ) := by
      rw [← hbn]
      have h1 : (lhsLo : ℝ) / (scaleS2 : ℝ) * |bSeq a m| ≤ (rhs : ℝ) / (scaleS2 : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hlhsLo_le (abs_nonneg _)) hrhs_bound
      have h2 : |bSeq a m| ≤ (rhs : ℝ) / (lhsLo : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right scaleS2_pos] at h1
        rw [le_div_iff₀ (Nat.cast_pos.mpr hlhs_pos)]
        linarith
      exact le_trans h2 (le_divHiN scaleS2_pos_nat hlhs_pos)
    have hD_new : |Dseq a m| ≤ (dn : ℝ) / (scaleS2 : ℝ) := by
      rw [← hdn]
      have hD_eq := Dseq_eq_Eeq_sub ha (m := m) (by omega)
      have hgap_nn := (einv_sub_pow_bounds (m := m) (by omega)).1
      have hgap_le : Real.exp (-1) - ((m : ℝ) / (n : ℝ)) ^ n ≤
          ((einvHiN - mnLo : ℕ) : ℝ) / (scaleS2 : ℝ) := by
        rw [Nat.cast_sub hmn_le, sub_div]; linarith [le_einvHiN, hmnLo_le]
      have htri : |Dseq a m| ≤ |Eeq a m| + (Real.exp (-1) - ((m : ℝ) / (n : ℝ)) ^ n) * |bSeq a m| := by
        rw [hD_eq]
        have := abs_sub (Eeq a m) ((Real.exp (-1) - ((m : ℝ) / (n : ℝ)) ^ n) * bSeq a m)
        rw [abs_mul, abs_of_nonneg hgap_nn] at this; exact this
      have hprod : (Real.exp (-1) - ((m : ℝ) / (n : ℝ)) ^ n) * |bSeq a m| ≤
          (mulHiN scaleS2 (einvHiN - mnLo) bn : ℝ) / (scaleS2 : ℝ) :=
        le_mulHiN scaleS2_pos_nat hgap_nn (abs_nonneg _) hgap_le hb_new
      rw [← hbn] at hprod
      dsimp only [dNew]
      rw [Nat.cast_add, add_div]; linarith
    exact ⟨hb_new, hbn ▸ hbn_le, hD_new, hdn ▸ hdn_le⟩
  all_goals simp at hstep'

lemma runStage6b_sound {a : ℕ → ℝ} (ha : IsA375448 a) (b2 b3 b4 b5 : ℕ)
    (hb2 : |bSeq a 2| ≤ (b2 : ℝ) / (scaleS2 : ℝ))
    (hb3 : |bSeq a 3| ≤ (b3 : ℝ) / (scaleS2 : ℝ))
    (hb4 : |bSeq a 4| ≤ (b4 : ℝ) / (scaleS2 : ℝ))
    (hb5 : |bSeq a 5| ≤ (b5 : ℝ) / (scaleS2 : ℝ)) :
    ∀ (k m : ℕ) (bRev dRev bOut dOut : List ℕ),
      36 ≤ m → m + k ≤ 450 → bRev.length = m - 1 → dRev.length = m - 1 →
      (∀ j, 1 ≤ j → j < m →
        |bSeq a j| ≤ (bRev.getD (m - 1 - j) 0 : ℝ) / (scaleS2 : ℝ) ∧ bRev.getD (m - 1 - j) 0 ≤ 12 * scaleS2) →
      (∀ j, 1 ≤ j → j < m →
        |Dseq a j| ≤ (dRev.getD (m - 1 - j) 0 : ℝ) / (scaleS2 : ℝ) ∧ dRev.getD (m - 1 - j) 0 ≤ 2 * scaleS2) →
      runStage6b b2 b3 b4 b5 k m bRev dRev = some (bOut, dOut) →
      bOut.length = m + k - 1 ∧ dOut.length = m + k - 1 ∧
      (∀ j, 1 ≤ j → j < m + k →
        |bSeq a j| ≤ (bOut.getD (m + k - 1 - j) 0 : ℝ) / (scaleS2 : ℝ) ∧ bOut.getD (m + k - 1 - j) 0 ≤ 12 * scaleS2) ∧
      (∀ j, 1 ≤ j → j < m + k →
        |Dseq a j| ≤ (dOut.getD (m + k - 1 - j) 0 : ℝ) / (scaleS2 : ℝ) ∧ dOut.getD (m + k - 1 - j) 0 ≤ 2 * scaleS2) := by
  intro k
  induction k with
  | zero =>
    intro m bRev dRev bOut dOut _ _ hbl hdl hb hd hrun
    simp only [runStage6b, Option.some.injEq, Prod.mk.injEq, Nat.add_zero] at hrun ⊢
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨hbl, hdl, hb, hd⟩
  | succ k ih =>
    intro m bRev dRev bOut dOut hm hmk hbl hdl hb hd hrun
    unfold runStage6b at hrun
    cases hs : step6b m b2 b3 b4 b5 bRev dRev with
    | none => rw [hs] at hrun; simp at hrun
    | some p =>
      rw [hs] at hrun
      rcases p with ⟨bn, dn⟩
      have hstep := step6b_sound ha hm (by omega) hbl hdl hb hd hb2 hb3 hb4 hb5 hs
      have hb' : ∀ j, 1 ≤ j → j < m + 1 →
          |bSeq a j| ≤ ((bn :: bRev).getD (m + 1 - 1 - j) 0 : ℝ) / (scaleS2 : ℝ) ∧
            (bn :: bRev).getD (m + 1 - 1 - j) 0 ≤ 12 * scaleS2 := by
        intro j hj1 hjm1
        by_cases hjeq : j = m
        · subst hjeq; simpa using ⟨hstep.1, hstep.2.1⟩
        · have hsub : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
          rw [hsub, List.getD_cons_succ]; exact hb j hj1 (by omega)
      have hd' : ∀ j, 1 ≤ j → j < m + 1 →
          |Dseq a j| ≤ ((dn :: dRev).getD (m + 1 - 1 - j) 0 : ℝ) / (scaleS2 : ℝ) ∧
            (dn :: dRev).getD (m + 1 - 1 - j) 0 ≤ 2 * scaleS2 := by
        intro j hj1 hjm1
        by_cases hjeq : j = m
        · subst hjeq; simpa using ⟨hstep.2.2.1, hstep.2.2.2⟩
        · have hsub : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
          rw [hsub, List.getD_cons_succ]; exact hd j hj1 (by omega)
      have hres := ih (m + 1) (bn :: bRev) (dn :: dRev) bOut dOut
        (by omega) (by omega) (by simp [hbl]; omega) (by simp [hdl]; omega) hb' hd' hrun
      simpa [show m + 1 + k = m + (k + 1) by omega] using hres

theorem base_bounds_lt_400 {a : ℕ → ℝ} (ha : IsA375448 a) :
    (∀ m, 1 ≤ m → m < 400 → |bSeq a m| ≤ 12) ∧
    (∀ m, 200 ≤ m → m < 400 → |bSeq a m| ≤ 3) ∧
    (∀ m, 1 ≤ m → m < 400 → |Dseq a m| ≤ 2) ∧
    (∀ m, 380 ≤ m → m < 400 → |Dseq a m| ≤ 18 / 100) := by
  have hchk := checkFullBase_eq_true
  unfold checkFullBase at hchk
  cases h6a : runSteps6a 34 [0, 3 * scaleS1] [0, 3 * scaleS1] with
  | none => rw [h6a] at hchk; simp at hchk
  | some p6a =>
    rw [h6a] at hchk
    rcases p6a with ⟨lo6a, hi6a⟩
    have hinit_lo : ∀ j, 1 ≤ j → j < ([0, 3 * scaleS1] : List ℕ).length →
        (([0, 3 * scaleS1].getD j 0 : ℕ) : ℝ) / (scaleS1 : ℝ) ≤ bSeq a j := by
      intro j hj1 hjlt
      have hjeq : j = 1 := by simp at hjlt; omega
      subst hjeq; simp [b_one_eq_three ha, mul_div_cancel_right₀ _ scaleS1_pos.ne']
    have hinit_hi : ∀ j, 1 ≤ j → j < ([0, 3 * scaleS1] : List ℕ).length →
        bSeq a j ≤ (([0, 3 * scaleS1].getD j 0 : ℕ) : ℝ) / (scaleS1 : ℝ) := by
      intro j hj1 hjlt
      have hjeq : j = 1 := by simp at hjlt; omega
      subst hjeq; simp [b_one_eq_three ha, mul_div_cancel_right₀ _ scaleS1_pos.ne']
    have hs6a := runSteps6a_sound ha 34 [0, 3 * scaleS1] [0, 3 * scaleS1] lo6a hi6a
      (by simp) (by simp) rfl hinit_lo hinit_hi h6a
    have hlo_len : lo6a.length = 36 := by simpa using hs6a.1
    have hhi_len : hi6a.length = 36 := by simpa using hs6a.2.1
    set lo2 := lo6a.map (· / downShift)
    set hi2 := hi6a.map (fun x => ceilDiv x downShift)
    have hdown_pos : 0 < downShift := by unfold downShift; positivity
    have hdown_rpos : (0 : ℝ) < (downShift : ℝ) := Nat.cast_pos.mpr hdown_pos
    have hS1_eq : (scaleS1 : ℝ) = (scaleS2 : ℝ) * (downShift : ℝ) := by exact_mod_cast scaleS1_eq_mul
    have hlo2 : ∀ j, 1 ≤ j → j < 36 → (lo2.getD j 0 : ℝ) / (scaleS2 : ℝ) ≤ bSeq a j := by
      intro j hj1 hj36
      dsimp only [lo2]
      rw [list_getD_map_of_lt _ _ 0 0 (by omega)]
      have h1 := hs6a.2.2.1 j hj1 (by omega)
      calc ((lo6a.getD j 0 / downShift : ℕ) : ℝ) / (scaleS2 : ℝ)
          ≤ ((lo6a.getD j 0 : ℝ) / (downShift : ℝ)) / (scaleS2 : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_cast_le _ _) scaleS2_pos.le
        _ = (lo6a.getD j 0 : ℝ) / (scaleS1 : ℝ) := by rw [hS1_eq]; ring
        _ ≤ bSeq a j := h1
    have hhi2 : ∀ j, 1 ≤ j → j < 36 → bSeq a j ≤ (hi2.getD j 0 : ℝ) / (scaleS2 : ℝ) := by
      intro j hj1 hj36
      dsimp only [hi2]
      rw [list_getD_map_of_lt _ _ 0 0 (by omega)]
      have h1 := hs6a.2.2.2 j hj1 (by omega)
      calc bSeq a j ≤ (hi6a.getD j 0 : ℝ) / (scaleS1 : ℝ) := h1
        _ = ((hi6a.getD j 0 : ℝ) / (downShift : ℝ)) / (scaleS2 : ℝ) := by rw [hS1_eq]; ring
        _ ≤ ((ceilDiv (hi6a.getD j 0) downShift : ℕ) : ℝ) / (scaleS2 : ℝ) :=
            div_le_div_of_nonneg_right (le_ceilDiv_cast _ _ hdown_pos) scaleS2_pos.le
    have habs_b : ∀ j, 1 ≤ j → j < 36 → |bSeq a j| ≤ (hi2.getD j 0 : ℝ) / (scaleS2 : ℝ) := by
      intro j hj1 hj36
      have hnn : 0 ≤ bSeq a j := le_trans (by positivity) (hlo2 j hj1 hj36)
      rw [abs_of_nonneg hnn]; exact hhi2 j hj1 hj36
    set bRevInit := hi2.tail.reverse
    set dRevInit := buildInitDRev lo2 hi2 35 [] [] []
    have hbRevInit_len : bRevInit.length = 35 := by
      dsimp only [bRevInit, hi2]; rw [List.length_reverse, List.length_tail, List.length_map, hhi_len]
    have hdRevInit_sound := buildInitDRev_sound lo2 hi2 hlo2 hhi2 35 [] [] []
      (by simp) rfl rfl (by simp) (by simp) (by simp)
    have hdRevInit_len : dRevInit.length = 35 := by simpa [dRevInit] using hdRevInit_sound.1
    dsimp only at hchk
    split_ifs at hchk with hinit_all
    · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hinit_all
      rcases hinit_all with ⟨hbInit_all, hdInit_all⟩
      have hbInit_inv : ∀ j, 1 ≤ j → j < 36 →
          |bSeq a j| ≤ (bRevInit.getD (36 - 1 - j) 0 : ℝ) / (scaleS2 : ℝ) ∧
            bRevInit.getD (36 - 1 - j) 0 ≤ 12 * scaleS2 := by
        intro j hj1 hj36
        have hlen_hi2 : hi2.length = 36 := by simp [hi2, hhi_len]
        have hlen_tail : hi2.tail.length = 35 := by rw [List.length_tail, hlen_hi2]
        have hget : bRevInit.getD (35 - j) 0 = hi2.getD j 0 := by
          dsimp only [bRevInit]
          rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, hlen_tail]; omega),
              List.getElem_reverse]
          have htail_get : ∀ (xs : List ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < xs.length),
              xs.tail[k - 1]'(by rw [List.length_tail]; omega) = xs[k]'hk := by
            intro xs k hk1 hk
            cases xs with
            | nil => simp at hk
            | cons x xs =>
              cases k with
              | zero => omega
              | succ k' => simp
          have hidx : hi2.tail.length - 1 - (35 - j) = j - 1 := by omega
          simp only [hidx]
          rw [htail_get hi2 j hj1 (by omega), ← List.getD_eq_getElem _ _ (by omega)]
        have hmem : bRevInit.getD (35 - j) 0 ∈ bRevInit := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        exact ⟨by rw [show 36 - 1 - j = 35 - j by omega, hget]; exact habs_b j hj1 hj36,
               hbInit_all _ hmem⟩
      have hdInit_inv : ∀ j, 1 ≤ j → j < 36 →
          |Dseq a j| ≤ (dRevInit.getD (36 - 1 - j) 0 : ℝ) / (scaleS2 : ℝ) ∧
            dRevInit.getD (36 - 1 - j) 0 ≤ 2 * scaleS2 := by
        intro j hj1 hj36
        have h1 := hdRevInit_sound.2 (35 - j) (by simp; omega)
        simp only [List.length_nil, zero_add] at h1
        rw [show 35 - (35 - j) = j by omega] at h1
        have hmem : dRevInit.getD (35 - j) 0 ∈ dRevInit := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        exact ⟨h1, hdInit_all _ hmem⟩
      cases h6b : runStage6b (hi2.getD 2 0) (hi2.getD 3 0) (hi2.getD 4 0) (hi2.getD 5 0)
          364 36 bRevInit dRevInit with
      | none => rw [h6b] at hchk; simp at hchk
      | some p6b =>
        rw [h6b] at hchk
        rcases p6b with ⟨bRevFinal, dRevFinal⟩
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨hbTake, hdTake⟩
        have hs6b := runStage6b_sound ha (hi2.getD 2 0) (hi2.getD 3 0) (hi2.getD 4 0) (hi2.getD 5 0)
          (habs_b 2 (by omega) (by omega)) (habs_b 3 (by omega) (by omega))
          (habs_b 4 (by omega) (by omega)) (habs_b 5 (by omega) (by omega))
          364 36 bRevInit dRevInit bRevFinal dRevFinal
          le_rfl (by omega) hbRevInit_len hdRevInit_len hbInit_inv hdInit_inv h6b
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro m hm1 hm400
          have h := hs6b.2.2.1 m hm1 hm400
          have hle : (bRevFinal.getD (399 - m) 0 : ℝ) / (scaleS2 : ℝ) ≤ 12 := by
            rw [div_le_iff₀ scaleS2_pos]; exact_mod_cast h.2
          linarith [h.1]
        · intro m hm200 hm400
          have h := hs6b.2.2.1 m (by omega) hm400
          have hmem : bRevFinal.getD (399 - m) 0 ∈ bRevFinal.take 200 := by
            have hlt : 399 - m < (bRevFinal.take 200).length := by
              rw [List.length_take, hs6b.1]; omega
            have heq : (bRevFinal.take 200)[399 - m]'hlt = bRevFinal.getD (399 - m) 0 := by
              rw [List.getElem_take, ← List.getD_eq_getElem _ _ (by rw [hs6b.1]; omega)]
            rw [← heq]; exact List.getElem_mem _
          have hle3 : bRevFinal.getD (399 - m) 0 ≤ 3 * scaleS2 := hbTake _ hmem
          have hleR : (bRevFinal.getD (399 - m) 0 : ℝ) / (scaleS2 : ℝ) ≤ 3 := by
            rw [div_le_iff₀ scaleS2_pos]; exact_mod_cast hle3
          linarith [h.1]
        · intro m hm1 hm400
          have h := hs6b.2.2.2 m hm1 hm400
          have hle : (dRevFinal.getD (399 - m) 0 : ℝ) / (scaleS2 : ℝ) ≤ 2 := by
            rw [div_le_iff₀ scaleS2_pos]; exact_mod_cast h.2
          linarith [h.1]
        · intro m hm380 hm400
          have h := hs6b.2.2.2 m (by omega) hm400
          have hmem : dRevFinal.getD (399 - m) 0 ∈ dRevFinal.take 20 := by
            have hlt : 399 - m < (dRevFinal.take 20).length := by
              rw [List.length_take, hs6b.2.1]; omega
            have heq : (dRevFinal.take 20)[399 - m]'hlt = dRevFinal.getD (399 - m) 0 := by
              rw [List.getElem_take, ← List.getD_eq_getElem _ _ (by rw [hs6b.2.1]; omega)]
            rw [← heq]; exact List.getElem_mem _
          have hle18 : dRevFinal.getD (399 - m) 0 ≤ divLoN scaleS2 18 100 := hdTake _ hmem
          have hleR : (dRevFinal.getD (399 - m) 0 : ℝ) / (scaleS2 : ℝ) ≤ 18 / 100 :=
            le_trans (div_le_div_of_nonneg_right
                (by exact_mod_cast hle18 : ((dRevFinal.getD (399 - m) 0 : ℕ) : ℝ) ≤ (divLoN scaleS2 18 100 : ℝ))
                scaleS2_pos.le)
              (by simpa using divLoN_le scaleS2_pos_nat (a := 18) (b := 100) (by norm_num))
          linarith [h.1]

/-! ## Section 6: Analytic strong induction for `m ≥ 400` -/

lemma Eeq_analytic_bound {a : ℕ → ℝ} (ha : IsA375448 a) {m : ℕ} (hm : 400 ≤ m)
    (hB12 : ∀ j, 1 ≤ j → j < m → |bSeq a j| ≤ 12)
    (hB3 : ∀ j, 200 ≤ j → j < m → |bSeq a j| ≤ 3) :
    |Eeq a m| ≤ 61 / ((m + 1 : ℕ) : ℝ) + 730 / ((m + 1 : ℕ) : ℝ) ^ 2 +
      384 * (1 / 2 : ℝ) ^ (m / 5) := by
  set n := m + 1
  set H := splitH n
  have hn401 : 401 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnR : (401 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn401
  have hHn : (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show H ≤ n by unfold H splitH; omega)
  have hHm : splitH n ≤ m := by unfold splitH; omega
  have hH200 : 200 ≤ H := by unfold H splitH; omega
  have hb2_abs : |bSeq a 2| = 3 / 4 := by rw [b_two_eq ha]; norm_num
  have hb3_abs : |bSeq a 3| = 11 / 27 := by rw [b_three_eq ha]; norm_num
  have he3 : Real.exp 3 < 20.09 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have h1 : (Real.exp 1) ^ 3 < (2.71829 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ exp_one_lt_271829 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.71829 : ℝ) ^ 3 < 20.09 by norm_num]
  -- 1. Bound |E1 a n| ≤ 25 / n^2
  have hE1 : |E1 a n| ≤ 25 / (n : ℝ) ^ 2 := by
    have hS1 := n_mul_S1_le_analytic a (n := n) (by omega) (Bcap := 12) (by norm_num)
      (fun j hj6 hjH => hB12 j (by omega) (by omega))
    have hS1_small : (n : ℝ) * ∑ j ∈ Finset.Ico 2 H, |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j ≤ 1 / 10 := by
      refine le_trans hS1 ?_
      rw [hb2_abs, hb3_abs]
      have hb4 := hB12 4 (by omega) (by omega)
      have hb5 := hB12 5 (by omega) (by omega)
      have hH2_le : (H : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hHn 2
      have h1 : (3 / 4 : ℝ) * (8 / (n : ℝ)) ≤ 6 / 401 := by
        rw [show (3 / 4 : ℝ) * (8 / (n : ℝ)) = 6 / (n : ℝ) by ring]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
      have h2 : (11 / 27 : ℝ) * (81 / (n : ℝ) ^ 2) ≤ 33 / 401 ^ 2 := by
        rw [show (11 / 27 : ℝ) * (81 / (n : ℝ) ^ 2) = 33 / (n : ℝ) ^ 2 by ring]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hnR 2)
      have h3 : |bSeq a 4| * (1024 / (n : ℝ) ^ 3) ≤ 12 * (1024 / 401 ^ 3) :=
        mul_le_mul hb4 (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hnR 3))
          (by positivity) (by norm_num)
      have h4 : |bSeq a 5| * (15625 / (n : ℝ) ^ 4) ≤ 12 * (15625 / 401 ^ 4) :=
        mul_le_mul hb5 (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hnR 4))
          (by positivity) (by norm_num)
      have h5 : 12 * (H : ℝ) ^ 2 * (46656 / (n : ℝ) ^ 5 + 32 / (n : ℝ) ^ 4) ≤
          12 * (46656 / 401 ^ 3 + 32 / 401 ^ 2) := by
        have ha : (H : ℝ) ^ 2 * (46656 / (n : ℝ) ^ 5 + 32 / (n : ℝ) ^ 4) ≤
            (n : ℝ) ^ 2 * (46656 / (n : ℝ) ^ 5 + 32 / (n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hH2_le (by positivity)
        have hb : (n : ℝ) ^ 2 * (46656 / (n : ℝ) ^ 5 + 32 / (n : ℝ) ^ 4) =
            46656 / (n : ℝ) ^ 3 + 32 / (n : ℝ) ^ 2 := by field_simp [hnpos.ne']
        have hc : 46656 / (n : ℝ) ^ 3 ≤ 46656 / 401 ^ 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hnR 3)
        have hd : 32 / (n : ℝ) ^ 2 ≤ 32 / 401 ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hnR 2)
        linarith
      linarith
    have hexp : Real.exp (3 + (n : ℝ) * ∑ j ∈ Finset.Ico 2 H, |bSeq a j| * (j : ℝ) * ((j : ℝ) / (n : ℝ)) ^ j) ≤ 25 := by
      calc Real.exp (3 + _) ≤ Real.exp (3 + 1 / 10) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 3 * Real.exp (1 / 10) := Real.exp_add _ _
        _ ≤ 20.09 * (1 + 1 / 10 + (1 / 10 : ℝ) ^ 2) :=
            mul_le_mul he3.le (exp_le_one_add_add_sq (by norm_num) (by norm_num)) (Real.exp_pos _).le (by norm_num)
        _ ≤ 25 := by norm_num
    exact le_trans (abs_E1_le a (by omega)) (div_le_div_of_nonneg_right hexp (by positivity))
  -- 2. Bound |E2 a n| ≤ 10 / n
  have hE2 : |E2 a n| ≤ 10 / (n : ℝ) := by
    have hSr := n_mul_Srho_le_analytic a (n := n) (by omega) (Bcap := 12) (by norm_num)
      (fun j hj6 hjH => hB12 j (by omega) (by omega))
    set nSrho := (n : ℝ) * ∑ j ∈ Finset.Ico 2 H, |bSeq a j| * (j : ℝ) * (3 * (j : ℝ) / (7 * (n : ℝ))) ^ j
    have hnSr_le : nSrho ≤ 12 / (10 * (n : ℝ)) := by
      refine le_trans hSr ?_
      rw [hb2_abs, hb3_abs]
      have hb4 := hB12 4 (by omega) (by omega)
      have hb5 := hB12 5 (by omega) (by omega)
      have hH2_le : (H : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hHn 2
      have h1 : (3 / 4 : ℝ) * (72 / (49 * (n : ℝ))) = (54 / 49 : ℝ) / (n : ℝ) := by ring
      have h2 : (11 / 27 : ℝ) * (2187 / (343 * (n : ℝ) ^ 2)) ≤ (891 / (343 * 401 : ℝ)) / (n : ℝ) := by
        rw [show (11 / 27 : ℝ) * (2187 / (343 * (n : ℝ) ^ 2)) = (891 / (343 * (n : ℝ))) / (n : ℝ) by ring]
        apply div_le_div_of_nonneg_right _ hnpos.le
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have h3 : |bSeq a 4| * (82944 / (2401 * (n : ℝ) ^ 3)) ≤ (12 * 82944 / (2401 * 401 ^ 2 : ℝ)) / (n : ℝ) := by
        have ha : |bSeq a 4| * (82944 / (2401 * (n : ℝ) ^ 3)) ≤ 12 * (82944 / (2401 * (n : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hb4 (by positivity)
        have hb : 12 * (82944 / (2401 * (n : ℝ) ^ 3)) = (12 * 82944 / (2401 * (n : ℝ) ^ 2)) / (n : ℝ) := by ring
        have hc : 12 * 82944 / (2401 * (n : ℝ) ^ 2) ≤ 12 * 82944 / (2401 * 401 ^ 2 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hnR 2) (by norm_num))
        linarith [div_le_div_of_nonneg_right hc hnpos.le]
      have h4 : |bSeq a 5| * (3796875 / (16807 * (n : ℝ) ^ 4)) ≤ (12 * 3796875 / (16807 * 401 ^ 3 : ℝ)) / (n : ℝ) := by
        have ha : |bSeq a 5| * (3796875 / (16807 * (n : ℝ) ^ 4)) ≤ 12 * (3796875 / (16807 * (n : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right hb5 (by positivity)
        have hb : 12 * (3796875 / (16807 * (n : ℝ) ^ 4)) = (12 * 3796875 / (16807 * (n : ℝ) ^ 3)) / (n : ℝ) := by ring
        have hc : 12 * 3796875 / (16807 * (n : ℝ) ^ 3) ≤ 12 * 3796875 / (16807 * 401 ^ 3 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hnR 3) (by norm_num))
        linarith [div_le_div_of_nonneg_right hc hnpos.le]
      have h5 : 12 * (H : ℝ) ^ 2 * (354 / (n : ℝ) ^ 5) ≤ (12 * 354 / (401 ^ 2 : ℝ)) / (n : ℝ) := by
        have ha : 12 * (H : ℝ) ^ 2 * (354 / (n : ℝ) ^ 5) ≤ 12 * (n : ℝ) ^ 2 * (354 / (n : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH2_le (by norm_num)) (by positivity)
        have hb : 12 * (n : ℝ) ^ 2 * (354 / (n : ℝ) ^ 5) = (12 * 354 / (n : ℝ) ^ 2) / (n : ℝ) := by
          field_simp [hnpos.ne']
        have hc : 12 * 354 / (n : ℝ) ^ 2 ≤ 12 * 354 / (401 ^ 2 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hnR 2)
        linarith [div_le_div_of_nonneg_right hc hnpos.le]
      have hsum_c : (54 / 49 : ℝ) + 891 / (343 * 401 : ℝ) + 12 * 82944 / (2401 * 401 ^ 2 : ℝ) +
          12 * 3796875 / (16807 * 401 ^ 3 : ℝ) + 12 * 354 / (401 ^ 2 : ℝ) ≤ 12 / 10 := by norm_num
      have hdiv_le : ((54 / 49 : ℝ) + 891 / (343 * 401 : ℝ) + 12 * 82944 / (2401 * 401 ^ 2 : ℝ) +
          12 * 3796875 / (16807 * 401 ^ 3 : ℝ) + 12 * 354 / (401 ^ 2 : ℝ)) / (n : ℝ) ≤
          (12 / 10 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hsum_c hnpos.le
      have h12_eq : (12 / 10 : ℝ) / (n : ℝ) = 12 / (10 * (n : ℝ)) := by ring
      have hadd_div : ((54 / 49 : ℝ) + 891 / (343 * 401 : ℝ) + 12 * 82944 / (2401 * 401 ^ 2 : ℝ) +
          12 * 3796875 / (16807 * 401 ^ 3 : ℝ) + 12 * 354 / (401 ^ 2 : ℝ)) / (n : ℝ) =
          (54 / 49 : ℝ) / (n : ℝ) + (891 / (343 * 401 : ℝ)) / (n : ℝ) +
          (12 * 82944 / (2401 * 401 ^ 2 : ℝ)) / (n : ℝ) +
          (12 * 3796875 / (16807 * 401 ^ 3 : ℝ)) / (n : ℝ) +
          (12 * 354 / (401 ^ 2 : ℝ)) / (n : ℝ) := by ring
      linarith
    have h2_raw := abs_E2_le a (n := n) (by omega) (Bbig := 3) (by norm_num)
      (fun j hjH hjn2 => hB3 j (by omega) (by omega))
    have hnSr_small : nSrho ≤ 1 / 100 := by
      have : 12 / (10 * (n : ℝ)) ≤ 12 / (10 * 401) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    have hexp : Real.exp (9 / 7 + nSrho) ≤ 3.7 := by
      calc Real.exp (9 / 7 + nSrho) ≤ Real.exp (9 / 7 + 1 / 100) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (9 / 7) * Real.exp (1 / 100) := Real.exp_add _ _
        _ ≤ 3.62 * (1 + 1 / 100 + (1 / 100 : ℝ) ^ 2) :=
            mul_le_mul exp_nine_sevenths_lt.le (exp_le_one_add_add_sq (by norm_num) (by norm_num))
              (Real.exp_pos _).le (by norm_num)
        _ ≤ 3.7 := by norm_num
    calc |E2 a n| ≤ (3 / 4 : ℝ) * 3 * nSrho * Real.exp (9 / 7 + nSrho) := h2_raw
      _ ≤ (3 / 4 : ℝ) * 3 * (12 / (10 * (n : ℝ))) * 3.7 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnSr_le (by positivity)) hexp (Real.exp_pos _).le (by positivity)
      _ = (999 / 100 : ℝ) / (n : ℝ) := by ring
      _ ≤ 10 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hnpos.le
  -- 3. Bound |E3 a m| ≤ 3 * (1675 / (100 * n) + 235 / n^2) = 50.25 / n + 705 / n^2
  have hE3 := abs_E3_analytic_le a (m := m) (by omega) (Bbig := 3) (by norm_num)
    (fun j hjH hjm => hB3 j (by change H ≤ j at hjH; omega) hjm)
  -- 4. Bound |E4 a m| ≤ 384 * (1 / 2) ^ (m / 5)
  have hE4 : |E4 a m| ≤ 384 * (1 / 2 : ℝ) ^ (m / 5) := by
    have h4 := abs_E4_le a (m := m) (by omega) (Bcap := 12) (by norm_num) hB12
    have hpow1 : (Real.exp (-1)) ^ (m + 1 - H + 1) ≤ (1 / 2 : ℝ) ^ (m + 1 - H + 1) :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [exp_neg_one_lt]) _
    have hexp_ge : m / 5 ≤ m + 1 - H + 1 := by unfold H splitH; omega
    have hpow2 : (1 / 2 : ℝ) ^ (m + 1 - H + 1) ≤ (1 / 2 : ℝ) ^ (m / 5) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hexp_ge
    calc |E4 a m| ≤ 12 * 32 * (Real.exp (-1)) ^ (m + 1 - H + 1) := h4
      _ ≤ 384 * (1 / 2 : ℝ) ^ (m / 5) := by linarith [mul_le_mul_of_nonneg_left (le_trans hpow1 hpow2) (by norm_num : (0 : ℝ) ≤ 384)]
  -- Combine E1, E2, E3, E4
  unfold Eeq
  have htri : |E1 a n + E2 a n + E3 a m + E4 a m| ≤ |E1 a n| + |E2 a n| + |E3 a m| + |E4 a m| := by
    have := abs_add_le (E1 a n + E2 a n + E3 a m) (E4 a m)
    have := abs_add_le (E1 a n + E2 a n) (E3 a m)
    have := abs_add_le (E1 a n) (E2 a n)
    linarith
  have h50 : 3 * (1675 / (100 * (n : ℝ)) + 235 / (n : ℝ) ^ 2) + 10 / (n : ℝ) + 25 / (n : ℝ) ^ 2 ≤
      61 / (n : ℝ) + 730 / (n : ℝ) ^ 2 := by
    have : 3 * (1675 / (100 * (n : ℝ)) + 235 / (n : ℝ) ^ 2) + 10 / (n : ℝ) + 25 / (n : ℝ) ^ 2 =
        (6025 / 100 : ℝ) / (n : ℝ) + 730 / (n : ℝ) ^ 2 := by ring
    rw [this]
    linarith [div_le_div_of_nonneg_right (show (6025 / 100 : ℝ) ≤ 61 by norm_num) hnpos.le]
  linarith

theorem uniform_bounds_all {a : ℕ → ℝ} (ha : IsA375448 a) :
    ∀ m, 1 ≤ m →
      |bSeq a m| ≤ 12 ∧ (200 ≤ m → |bSeq a m| ≤ 3) ∧
      |Dseq a m| ≤ 2 ∧ (380 ≤ m → |Dseq a m| ≤ 18 / 100) := by
  have hbase := base_bounds_lt_400 ha
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1
    by_cases hm400 : m < 400
    · exact ⟨hbase.1 m hm1 hm400, fun h200 => hbase.2.1 m h200 hm400,
             hbase.2.2.1 m hm1 hm400, fun h380 => hbase.2.2.2 m h380 hm400⟩
    · push_neg at hm400
      set n := m + 1
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnR : (401 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 401 ≤ n by omega)
      have hB12 : ∀ j, 1 ≤ j → j < m → |bSeq a j| ≤ 12 := fun j hj1 hjm => (ih j hjm hj1).1
      have hB3 : ∀ j, 200 ≤ j → j < m → |bSeq a j| ≤ 3 := fun j hj200 hjm => (ih j hjm (by omega)).2.1 hj200
      have hD2 : ∀ j, 1 ≤ j → j < m → |Dseq a j| ≤ 2 := fun j hj1 hjm => (ih j hjm hj1).2.2.1
      have hD18 : ∀ j, 380 ≤ j → j < m → |Dseq a j| ≤ 18 / 100 := fun j hj380 hjm => (ih j hjm (by omega)).2.2.2 hj380
      have hEeq_raw := Eeq_analytic_bound ha hm400 hB12 hB3
      have hEeq_num : |Eeq a m| ≤ 16 / 100 := by
        have h1 : 61 / (n : ℝ) ≤ 61 / 401 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
        have h2 : 730 / (n : ℝ) ^ 2 ≤ 730 / 401 ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hnR 2)
        have h3 : 384 * (1 / 2 : ℝ) ^ (m / 5) ≤ 384 * (1 / 2 : ℝ) ^ 80 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) (by norm_num)
        have h4 : 384 * (1 / 2 : ℝ) ^ 80 ≤ 1 / 10000 := by norm_num
        linarith
      -- Bound |bSeq a m| ≤ 3 from `exact_conv_identity`
      have hb_le3 : |bSeq a m| ≤ 3 := by
        have hid := exact_conv_identity ha (m := m) (by omega)
        have hlhs_ge := exp_mul_pow_ge_99_100 (m := m) (by omega)
        have hpos_coeff : 0 ≤ Real.exp 1 * ((m : ℝ) / (n : ℝ)) ^ n := by positivity
        have hu := sum_uSeq_bounds (m := m) (by omega)
        have hum1 := abs_uSeq_le_one_div_million (t := m - 1) (by omega)
        have hconv : |∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s)| ≤
            (852 / 100 : ℝ) * (18 / 100) + 2 / 100000 := by
          have habs : |∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s)| ≤
              ∑ s ∈ Finset.Ico 1 m, vSeq s * |Dseq a (m - s)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
            unfold vSeq; rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 3 / (s : ℝ))]
          have hu_s : Finset.Ico 1 m = Finset.Ico 1 17 ∪ Finset.Ico 17 m := by
            ext s; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hd_s : Disjoint (Finset.Ico 1 17) (Finset.Ico 17 m) := by
            rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
          have hsplit_s : ∑ s ∈ Finset.Ico 1 m, vSeq s * |Dseq a (m - s)| =
              ∑ s ∈ Finset.Ico 1 17, vSeq s * |Dseq a (m - s)| +
              ∑ s ∈ Finset.Ico 17 m, vSeq s * |Dseq a (m - s)| := by
            rw [hu_s, Finset.sum_union hd_s]
          have hhead : ∑ s ∈ Finset.Ico 1 17, vSeq s * |Dseq a (m - s)| ≤ (852 / 100 : ℝ) * (18 / 100) := by
            have h1 : ∑ s ∈ Finset.Ico 1 17, vSeq s * |Dseq a (m - s)| ≤
                (18 / 100 : ℝ) * ∑ s ∈ Finset.Ico 1 17, vSeq s := by
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum; intro s hs
              have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
              have hs17 : s < 17 := (Finset.mem_Ico.mp hs).2
              linarith [mul_le_mul_of_nonneg_left (hD18 (m - s) (by omega) (by omega)) (vSeq_nonneg s)]
            have h2 := sum_vSeq_le 17
            nlinarith
          have htail : ∑ s ∈ Finset.Ico 17 m, vSeq s * |Dseq a (m - s)| ≤ 2 / 100000 := by
            have h1 : ∑ s ∈ Finset.Ico 17 m, vSeq s * |Dseq a (m - s)| ≤
                2 * ∑ s ∈ Finset.Ico 17 m, vSeq s := by
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum; intro s hs
              have hs17 : 17 ≤ s := (Finset.mem_Ico.mp hs).1
              have hsm : s < m := (Finset.mem_Ico.mp hs).2
              linarith [mul_le_mul_of_nonneg_left (hD2 (m - s) (by omega) (by omega)) (vSeq_nonneg s)]
            linarith [sum_vSeq_tail_le m]
          linarith
        have htri : Real.exp 1 * ((m : ℝ) / (n : ℝ)) ^ n * |bSeq a m| ≤
            (Real.exp 1 - 1) * (35 / 100) + 1 / 1000000 + Real.exp 1 * (16 / 100) +
            ((852 / 100 : ℝ) * (18 / 100) + 2 / 100000) := by
          rw [← abs_of_nonneg hpos_coeff, ← abs_mul, hid]
          have h1 := abs_add_le ((Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s + uSeq (m - 1) - Real.exp 1 * Eeq a m)
            (∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s))
          have h2 := abs_sub ((Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s + uSeq (m - 1)) (Real.exp 1 * Eeq a m)
          have h3 := abs_add_le ((Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s) (uSeq (m - 1))
          have he1_nn : 0 ≤ Real.exp 1 - 1 := by linarith [exp_one_gt_271828]
          rw [abs_mul, abs_of_pos (Real.exp_pos 1)] at h2
          rw [abs_mul, abs_of_nonneg he1_nn, abs_of_nonneg hu.1] at h3
          have h4 := mul_le_mul_of_nonneg_left hu.2 he1_nn
          have h5 := mul_le_mul_of_nonneg_left hEeq_num (Real.exp_pos 1).le
          linarith
        have hnum : (Real.exp 1 - 1) * (35 / 100) + 1 / 1000000 + Real.exp 1 * (16 / 100) +
            ((852 / 100 : ℝ) * (18 / 100) + 2 / 100000) ≤ (99 / 100 : ℝ) * 3 := by
          linarith [exp_one_lt_271829]
        have hmul := mul_le_mul_of_nonneg_right hlhs_ge (abs_nonneg (bSeq a m))
        linarith
      -- Bound |Dseq a m| ≤ 18 / 100
      have hD_le18 : |Dseq a m| ≤ 18 / 100 := by
        have hD_eq := Dseq_eq_Eeq_sub ha (m := m) (by omega)
        have hgap := einv_sub_pow_bounds (m := m) (by omega)
        have htri : |Dseq a m| ≤ |Eeq a m| + (Real.exp (-1) - ((m : ℝ) / (n : ℝ)) ^ n) * |bSeq a m| := by
          rw [hD_eq]
          have := abs_sub (Eeq a m) ((Real.exp (-1) - ((m : ℝ) / (n : ℝ)) ^ n) * bSeq a m)
          rw [abs_mul, abs_of_nonneg hgap.1] at this; exact this
        have hprod : (Real.exp (-1) - ((m : ℝ) / (n : ℝ)) ^ n) * |bSeq a m| ≤ 3 / 401 := by
          calc _ ≤ (1 / (n : ℝ)) * 3 := mul_le_mul hgap.2 hb_le3 (abs_nonneg _) (by positivity)
            _ = 3 / (n : ℝ) := by ring
            _ ≤ 3 / 401 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
        linarith
      exact ⟨by linarith, fun _ => hb_le3, by linarith, fun _ => hD_le18⟩

/-! ## Section 7: Asymptotic limit `bSeq a m → (e - 1) / exp(3 * exp(-1))` -/

lemma tendsto_Eeq_zero {a : ℕ → ℝ} (ha : IsA375448 a) :
    Tendsto (Eeq a) atTop (𝓝 0) := by
  have hunif := uniform_bounds_all ha
  have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun m => by push_cast; rfl
  have h1 : Tendsto (fun m : ℕ => 61 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have := hinv.const_mul (61 : ℝ)
    rw [mul_zero] at this
    exact this.congr fun m => by ring
  have h2 : Tendsto (fun m : ℕ => 730 / ((m + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    have hsq := (hinv.mul hinv).const_mul (730 : ℝ)
    simp only [mul_zero] at hsq
    exact hsq.congr fun m => by ring
  have h3 : Tendsto (fun m : ℕ => 384 * (1 / 2 : ℝ) ^ (m / 5)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hdiv5 : Tendsto (fun m : ℕ => m / 5) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b; exact ⟨5 * b, fun m hm => by omega⟩
    simpa using (hpow.comp hdiv5).const_mul (384 : ℝ)
  have hsum : Tendsto (fun m : ℕ =>
      61 / ((m + 1 : ℕ) : ℝ) + 730 / ((m + 1 : ℕ) : ℝ) ^ 2 + 384 * (1 / 2 : ℝ) ^ (m / 5))
      atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [eventually_ge_atTop 400] with m hm
  rw [Real.norm_eq_abs]
  exact Eeq_analytic_bound ha hm (fun j hj1 _ => (hunif j hj1).1) (fun j hj200 _ => (hunif j (by omega)).2.1 hj200)

lemma tendsto_Dseq_zero {a : ℕ → ℝ} (ha : IsA375448 a) :
    Tendsto (Dseq a) atTop (𝓝 0) := by
  have hunif := uniform_bounds_all ha
  have hE := tendsto_Eeq_zero ha
  have hinv : Tendsto (fun m : ℕ => 3 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun m => by push_cast; rfl
    have := h0.const_mul (3 : ℝ)
    rw [mul_zero] at this
    exact this.congr fun m => by ring
  have hsum : Tendsto (fun m : ℕ => |Eeq a m| + 3 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa using hE.abs.add hinv
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [eventually_ge_atTop 200] with m hm
  rw [Real.norm_eq_abs, Dseq_eq_Eeq_sub ha (by omega)]
  have hgap := einv_sub_pow_bounds (m := m) (by omega)
  have htri := abs_sub (Eeq a m) ((Real.exp (-1) - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) * bSeq a m)
  rw [abs_mul, abs_of_nonneg hgap.1] at htri
  have hb3 := (hunif m (by omega)).2.1 hm
  have hprod : (Real.exp (-1) - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) * |bSeq a m| ≤
      3 / ((m + 1 : ℕ) : ℝ) := by
    calc _ ≤ (1 / ((m + 1 : ℕ) : ℝ)) * 3 := mul_le_mul hgap.2 hb3 (abs_nonneg _) (by positivity)
      _ = 3 / ((m + 1 : ℕ) : ℝ) := by ring
  linarith

lemma tendsto_sum_uSeq :
    Tendsto (fun m : ℕ => ∑ s ∈ Finset.range m, uSeq s) atTop (𝓝 (Real.exp (-(3 * Real.exp (-1))))) := by
  set x : ℝ := -(3 * Real.exp (-1))
  have hx_abs : |x| ≤ 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
    linarith [exp_neg_one_lt]
  have hzero : Tendsto (fun m : ℕ => |x| ^ m / (m.factorial : ℝ) * 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ => ((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (m - 4) * 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hsh : Tendsto (fun m : ℕ => m - 4) atTop atTop := by
        rw [tendsto_atTop_atTop]; intro b; exact ⟨b + 4, fun m hm => by omega⟩
      simpa using ((h0.comp hsh).const_mul ((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ))).mul_const 2
    refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ hpow
    filter_upwards [eventually_ge_atTop 4] with m hm
    have h1 : |x| ^ m / (m.factorial : ℝ) ≤ (2 : ℝ) ^ m / (m.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx_abs m) (by positivity)
    have h2 := two_pow_div_fac_shift_le 4 (m - 4) le_rfl
    rw [show 4 + (m - 4) = m by omega] at h2
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop 4] with m hm
  rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_sub_comm]
  have hxc : ‖(x : ℂ)‖ / (m.succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hm5 : (5 : ℝ) ≤ (m.succ : ℝ) := by exact_mod_cast (show 5 ≤ m.succ by omega)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcb := Complex.exp_bound' (x := (x : ℂ)) (n := m) hxc
  have hnorm_eq : ‖Complex.exp (x : ℂ) - ∑ s ∈ Finset.range m, (x : ℂ) ^ s / (s.factorial : ℂ)‖ =
      |Real.exp x - ∑ s ∈ Finset.range m, uSeq s| := by
    have hcast : Complex.exp (x : ℂ) - ∑ s ∈ Finset.range m, (x : ℂ) ^ s / (s.factorial : ℂ) =
        ((Real.exp x - ∑ s ∈ Finset.range m, uSeq s : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_sum]
      congr 1; apply Finset.sum_congr rfl; intro s _
      unfold uSeq; dsimp only [x]; push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, Complex.norm_real, Real.norm_eq_abs] at hcb
  exact hcb

lemma tendsto_uSeq_sub_one_zero :
    Tendsto (fun m : ℕ => uSeq (m - 1)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ => ((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (m - 5)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsh : Tendsto (fun m : ℕ => m - 5) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b; exact ⟨b + 5, fun m hm => by omega⟩
    simpa using (h0.comp hsh).const_mul ((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ))
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [eventually_ge_atTop 5] with m hm
  rw [Real.norm_eq_abs]
  have h1 := abs_uSeq_le_two_pow_div_fac (m - 1)
  have h2 := two_pow_div_fac_shift_le 4 (m - 5) le_rfl
  rw [show 4 + (m - 5) = m - 1 by omega] at h2
  exact le_trans h1 h2

lemma tendsto_conv_vSeq_Dseq_zero {a : ℕ → ℝ} (ha : IsA375448 a) :
    Tendsto (fun m : ℕ => ∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s))
      atTop (𝓝 0) := by
  have hunif := uniform_bounds_all ha
  have hD0 := tendsto_Dseq_zero ha
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Find K ≥ 17 such that 2 * ∑_{s ∈ Ico K m} vSeq s < ε / 2 (using 2 * 2 * (2^4/4!) * (1/2)^(K - 5) < ε / 2)
  have htail_lim : Tendsto (fun K : ℕ => 8 * ((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul
      (8 * ((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)))
  obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (by linarith)
  set K := max (K0 + 5) 17
  have hK_tail : ∀ m : ℕ, 2 * ∑ s ∈ Finset.Ico K m, vSeq s < ε / 2 := by
    intro m
    by_cases hKm : K ≤ m
    · have hterm : ∀ s ∈ Finset.Ico K m,
          vSeq s ≤ 2 * (((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (K - 5)) * (1 / 2 : ℝ) ^ (s - K) := by
        intro s hs
        have hsK : K ≤ s := (Finset.mem_Ico.mp hs).1
        unfold vSeq
        have h13 : 1 + 3 / (s : ℝ) ≤ 2 := by
          have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
          have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 3 ≤ s by omega)
          rw [show (2 : ℝ) = 1 + 1 by norm_num]; linarith [(div_le_one hspos).mpr this]
        have hsh := two_pow_div_fac_shift_le 4 (s - 5) le_rfl
        rw [show 4 + (s - 5) = s - 1 by omega] at hsh
        have hpow_split : (1 / 2 : ℝ) ^ (s - 5) = (1 / 2 : ℝ) ^ (K - 5) * (1 / 2 : ℝ) ^ (s - K) := by
          rw [← pow_add, show (K - 5) + (s - K) = s - 5 by omega]
        rw [hpow_split] at hsh
        have hu := le_trans (abs_uSeq_le_two_pow_div_fac (s - 1)) hsh
        calc (1 + 3 / (s : ℝ)) * |uSeq (s - 1)|
            ≤ 2 * (((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * ((1 / 2 : ℝ) ^ (K - 5) * (1 / 2 : ℝ) ^ (s - K))) :=
              mul_le_mul h13 hu (abs_nonneg _) (by positivity)
          _ = 2 * (((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (K - 5)) * (1 / 2 : ℝ) ^ (s - K) := by ring
      have hre : ∑ s ∈ Finset.Ico K m, (1 / 2 : ℝ) ^ (s - K) = ∑ j ∈ Finset.range (m - K), (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_nbij' (fun s => s - K) (fun j => K + j) ?_ ?_ ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro s hs; simp only [Finset.mem_Ico] at hs; omega
        · intro j _; omega
        · intro s _; rfl
      have hgeom : ∑ j ∈ Finset.range (m - K), (1 / 2 : ℝ) ^ j ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have : 0 ≤ (1 / 2 : ℝ) ^ (m - K) := by positivity
        ring_nf; linarith
      have hK_lt := hK0 (K - 5) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK_lt
      calc 2 * ∑ s ∈ Finset.Ico K m, vSeq s
          ≤ 2 * ∑ s ∈ Finset.Ico K m,
              (2 * (((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (K - 5)) * (1 / 2 : ℝ) ^ (s - K)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
        _ = 4 * (((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (K - 5)) *
              ∑ s ∈ Finset.Ico K m, (1 / 2 : ℝ) ^ (s - K) := by
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
        _ ≤ 4 * (((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (K - 5)) * 2 := by
            rw [hre]; exact mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 8 * ((2 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ (K - 5) := by ring
        _ < ε / 2 := hK_lt
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero]; linarith
  -- Now pick M0 so for k ≥ M0, |Dseq a k| < ε / (2 * 9)
  obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hD0) (ε / 18) (by linarith)
  refine ⟨K + M0 + 1, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have habs : |∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s)| ≤
      ∑ s ∈ Finset.Ico 1 m, vSeq s * |Dseq a (m - s)| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
    unfold vSeq; rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 3 / (s : ℝ))]
  have hu : Finset.Ico 1 m = Finset.Ico 1 K ∪ Finset.Ico K m := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hd : Disjoint (Finset.Ico 1 K) (Finset.Ico K m) := by
    rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
  have hsplit_rhs : ∑ s ∈ Finset.Ico 1 m, vSeq s * |Dseq a (m - s)| =
      ∑ s ∈ Finset.Ico 1 K, vSeq s * |Dseq a (m - s)| +
      ∑ s ∈ Finset.Ico K m, vSeq s * |Dseq a (m - s)| := by
    rw [hu, Finset.sum_union hd]
  have hhead : ∑ s ∈ Finset.Ico 1 K, vSeq s * |Dseq a (m - s)| < ε / 2 := by
    have h1 : ∑ s ∈ Finset.Ico 1 K, vSeq s * |Dseq a (m - s)| ≤
        (ε / 18) * ∑ s ∈ Finset.Ico 1 K, vSeq s := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro s hs
      have hsK : s < K := (Finset.mem_Ico.mp hs).2
      have hDm := hM0 (m - s) (by omega)
      rw [Real.dist_eq, sub_zero] at hDm
      linarith [mul_le_mul_of_nonneg_left hDm.le (vSeq_nonneg s)]
    have h2 := sum_vSeq_le K
    nlinarith
  have htail : ∑ s ∈ Finset.Ico K m, vSeq s * |Dseq a (m - s)| < ε / 2 := by
    have h1 : ∑ s ∈ Finset.Ico K m, vSeq s * |Dseq a (m - s)| ≤
        2 * ∑ s ∈ Finset.Ico K m, vSeq s := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro s hs
      have hsK : K ≤ s := (Finset.mem_Ico.mp hs).1
      have hsm : s < m := (Finset.mem_Ico.mp hs).2
      linarith [mul_le_mul_of_nonneg_left (hunif (m - s) (by omega)).2.2.1 (vSeq_nonneg s)]
    linarith [hK_tail m]
  linarith

lemma tendsto_exp_mul_pow_one :
    Tendsto (fun m : ℕ => Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun m : ℕ => Real.exp 1 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun m => by push_cast; rfl
    have := h0.const_mul (Real.exp 1)
    rw [mul_zero] at this
    exact this.congr fun m => by ring
  have hdiff : Tendsto (fun m : ℕ => Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [Real.norm_eq_abs]
    have hgap := einv_sub_pow_bounds (m := m) hm
    have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrew : Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) - 1 =
        -(Real.exp 1 * (Real.exp (-1) - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1))) := by
      rw [mul_sub, hexp]; ring
    rw [hrew, abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos 1).le hgap.1)]
    calc Real.exp 1 * (Real.exp (-1) - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1))
        ≤ Real.exp 1 * (1 / ((m + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hgap.2 (Real.exp_pos 1).le
      _ = Real.exp 1 / ((m + 1 : ℕ) : ℝ) := by ring
  have hadd := hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at hadd
  exact hadd.congr fun m => by ring

theorem tendsto_bSeq_limit {a : ℕ → ℝ} (ha : IsA375448 a) :
    Tendsto (bSeq a) atTop (𝓝 ((Real.exp 1 - 1) / Real.exp (3 * Real.exp (-1)))) := by
  set c := (Real.exp 1 - 1) / Real.exp (3 * Real.exp (-1))
  have hc_eq : (Real.exp 1 - 1) * Real.exp (-(3 * Real.exp (-1))) = c := by
    dsimp only [c]; rw [Real.exp_neg, div_eq_mul_inv]
  have hrhs : Tendsto (fun m : ℕ =>
      (Real.exp 1 - 1) * ∑ s ∈ Finset.range m, uSeq s + uSeq (m - 1)
      - Real.exp 1 * Eeq a m
      + ∑ s ∈ Finset.Ico 1 m, (1 + 3 / (s : ℝ)) * uSeq (s - 1) * Dseq a (m - s))
      atTop (𝓝 c) := by
    have h1 := tendsto_sum_uSeq.const_mul (Real.exp 1 - 1)
    have h2 := tendsto_uSeq_sub_one_zero
    have h3 := (tendsto_Eeq_zero ha).const_mul (Real.exp 1)
    have h4 := tendsto_conv_vSeq_Dseq_zero ha
    have hcomb := ((h1.add h2).sub h3).add h4
    simpa [hc_eq] using hcomb
  have hlhs_tendsto : Tendsto (fun m : ℕ =>
      Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * bSeq a m) atTop (𝓝 c) := by
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    exact (exact_conv_identity ha hm).symm
  have hdiv := hlhs_tendsto.div tendsto_exp_mul_pow_one one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hne : Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≠ 0 := by positivity
  exact mul_div_cancel_left₀ (bSeq a m) hne

theorem main_proof : ∀ a : ℕ → ℝ, IsA375448 a →
    Asymptotics.IsEquivalent Filter.atTop a
      (fun n : ℕ => ((Real.exp 1 - 1) / Real.exp (3 * Real.exp (-1))) * (n : ℝ) ^ (n + 1)) := by
  intro a ha
  set c := (Real.exp 1 - 1) / Real.exp (3 * Real.exp (-1))
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact div_pos (by linarith [exp_one_gt_271828]) (Real.exp_pos _)
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim := tendsto_bSeq_limit ha
    have hdiv := hlim.div_const c
    rw [div_self hc_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [Pi.div_apply, bSeq]
    field_simp [hc_pos.ne', hnpos.ne']
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (mul_pos hc_pos (pow_pos hnpos (n + 1))).ne'

end OMA.A375448Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a375448.main :=
  OMA.A375448Proof.main_proof

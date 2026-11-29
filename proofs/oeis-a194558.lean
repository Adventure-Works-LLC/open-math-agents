import OMAStatements.S_oeis_a194558
import Mathlib.Tactic

namespace A194558Proof

open PowerSeries
open OMA.S_oeis_a194558

-- Basic divisibility by powers of X in PowerSeries

private lemma X_pow_dvd_of_coeff_zero {R : Type*} [CommRing R] {f : PowerSeries R} {k : ℕ}
    (h : ∀ j < k, coeff j f = 0) : X ^ k ∣ f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hc0 : constantCoeff f = 0 := by
      rw [← coeff_zero_eq_constantCoeff]
      exact h 0 (Nat.zero_lt_succ k)
    obtain ⟨g, rfl⟩ := X_dvd_iff.mpr hc0
    have hg : ∀ j < k, coeff j g = 0 := by
      intro j hj
      have := h (j + 1) (Nat.succ_lt_succ hj)
      rwa [coeff_succ_X_mul] at this
    obtain ⟨q, rfl⟩ := ih hg
    refine ⟨q, ?_⟩
    rw [pow_succ', mul_assoc]

private lemma coeff_eq_zero_of_X_pow_dvd {R : Type*} [CommRing R] {m k : ℕ} {f : PowerSeries R}
    (hmk : m < k) (hdvd : X ^ k ∣ f) : coeff m f = 0 := by
  induction k generalizing m f with
  | zero => omega
  | succ k ih =>
    obtain ⟨g, rfl⟩ := hdvd
    have hmul : X ^ (k + 1) * g = X * (X ^ k * g) := by rw [pow_succ', mul_assoc]
    rw [hmul]
    cases m with
    | zero => simp
    | succ m =>
      rw [coeff_succ_X_mul]
      exact ih (by omega) ⟨g, rfl⟩

-- Step 1: Derivative characterization and functional equation for subst _ (exp ℚ)

private lemma eq_C_of_derivative_eq_zero {f : PowerSeries ℚ}
    (hd : PowerSeries.derivative ℚ f = 0) : f = C (constantCoeff f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have h1 : coeff n (PowerSeries.derivative ℚ f) = 0 := by rw [hd]; simp
    rw [coeff_derivative] at h1
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h0 : coeff (n + 1) f = 0 := by
      have : coeff (n + 1) f * ((n + 1 : ℕ) : ℚ) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using h1
      exact (mul_eq_zero.mp this).resolve_right hne
    simp [h0]

private lemma constantCoeff_subst_exp {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    constantCoeff ((exp ℚ).subst f) = 1 := by
  have hsub : HasSubst f := HasSubst.of_constantCoeff_zero hf
  rw [← coeff_zero_eq_constantCoeff, coeff_subst' hsub]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    have hpow : coeff 0 (f ^ d) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_pow, hf, zero_pow hd]
    simp [hpow]

private lemma derivative_subst_exp {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    PowerSeries.derivative ℚ ((exp ℚ).subst f) = (exp ℚ).subst f * PowerSeries.derivative ℚ f := by
  have hsub : HasSubst f := HasSubst.of_constantCoeff_zero hf
  rw [derivative_subst hsub, derivative_exp]

private lemma subst_exp_mul_neg {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    (exp ℚ).subst f * (exp ℚ).subst (-f) = 1 := by
  have hfn : constantCoeff (-f) = 0 := by simp [hf]
  have hd : PowerSeries.derivative ℚ ((exp ℚ).subst f * (exp ℚ).subst (-f)) = 0 := by
    rw [Derivation.leibniz, derivative_subst_exp hf, derivative_subst_exp hfn, map_neg]
    simp only [smul_eq_mul]
    ring
  have hC := eq_C_of_derivative_eq_zero hd
  have hc : constantCoeff ((exp ℚ).subst f * (exp ℚ).subst (-f)) = 1 := by
    rw [map_mul, constantCoeff_subst_exp hf, constantCoeff_subst_exp hfn, mul_one]
  rw [hC, hc, map_one]

private lemma subst_exp_add {f g : PowerSeries ℚ}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (exp ℚ).subst (f + g) = (exp ℚ).subst f * (exp ℚ).subst g := by
  have hfg : constantCoeff (f + g) = 0 := by simp [hf, hg]
  have hfn : constantCoeff (-f) = 0 := by simp [hf]
  have hgn : constantCoeff (-g) = 0 := by simp [hg]
  set P := (exp ℚ).subst (f + g) * (exp ℚ).subst (-f) * (exp ℚ).subst (-g)
  have hd : PowerSeries.derivative ℚ P = 0 := by
    dsimp only [P]
    rw [Derivation.leibniz, Derivation.leibniz,
      derivative_subst_exp hfg, derivative_subst_exp hfn, derivative_subst_exp hgn,
      map_add, map_neg, map_neg]
    simp only [smul_eq_mul]
    ring
  have hC := eq_C_of_derivative_eq_zero hd
  have hc : constantCoeff P = 1 := by
    dsimp only [P]
    rw [map_mul, map_mul, constantCoeff_subst_exp hfg,
      constantCoeff_subst_exp hfn, constantCoeff_subst_exp hgn]
    ring
  have hP1 : P = 1 := by rw [hC, hc, map_one]
  calc (exp ℚ).subst (f + g)
      = (exp ℚ).subst (f + g) * ((exp ℚ).subst (-f) * (exp ℚ).subst f) *
          ((exp ℚ).subst (-g) * (exp ℚ).subst g) := by
            rw [mul_comm ((exp ℚ).subst (-f)), subst_exp_mul_neg hf,
              mul_comm ((exp ℚ).subst (-g)), subst_exp_mul_neg hg, mul_one, mul_one]
    _ = P * ((exp ℚ).subst f * (exp ℚ).subst g) := by dsimp only [P]; ring
    _ = (exp ℚ).subst f * (exp ℚ).subst g := by rw [hP1, one_mul]

private lemma subst_exp_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℚ) (hf : ∀ i ∈ s, constantCoeff (f i) = 0) :
    (exp ℚ).subst (∑ i ∈ s, f i) = ∏ i ∈ s, (exp ℚ).subst (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    ext n
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero (by simp))]
    rw [finsum_eq_single _ 0]
    · cases n <;> simp
    · intro d hd
      rw [zero_pow hd, map_zero, smul_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : constantCoeff (f a) = 0 := hf a (Finset.mem_insert_self a s)
    have hfs : constantCoeff (∑ i ∈ s, f i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [subst_exp_add hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

-- Step 2: exp(sum_{m>=1} X^m / m) = 1 / (1 - X) = sum X^m

private noncomputable def Llog : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 0 else ((m : ℚ))⁻¹

private noncomputable def ones : PowerSeries ℚ :=
  PowerSeries.mk fun _ => (1 : ℚ)

private lemma constantCoeff_Llog : constantCoeff Llog = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [Llog]

private lemma derivative_Llog : PowerSeries.derivative ℚ Llog = ones := by
  ext n
  rw [coeff_derivative]
  simp only [Llog, ones, coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp
  push_cast
  ring

private lemma one_sub_X_mul_ones : (1 - X : PowerSeries ℚ) * ones = 1 := by
  ext n
  have h1 : (1 - X : PowerSeries ℚ) * ones = ones - X * ones := by ring
  rw [h1]
  cases n with
  | zero => simp [ones]
  | succ n =>
    simp only [map_sub, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero, ↓reduceIte, ones, coeff_mk,
      sub_self]

private lemma subst_exp_Llog : (exp ℚ).subst Llog = ones := by
  have hd : PowerSeries.derivative ℚ ((1 - X : PowerSeries ℚ) * (exp ℚ).subst Llog) = 0 := by
    rw [Derivation.leibniz, derivative_subst_exp constantCoeff_Llog, derivative_Llog,
      map_sub, Derivation.map_one_eq_zero, derivative_X]
    simp only [smul_eq_mul]
    calc (1 - X : PowerSeries ℚ) * ((exp ℚ).subst Llog * ones) +
          (exp ℚ).subst Llog * (0 - 1)
        = ((1 - X : PowerSeries ℚ) * ones - 1) * (exp ℚ).subst Llog := by ring
      _ = 0 := by rw [one_sub_X_mul_ones, sub_self, zero_mul]
  have hC := eq_C_of_derivative_eq_zero hd
  have hc : constantCoeff ((1 - X : PowerSeries ℚ) * (exp ℚ).subst Llog) = 1 := by
    rw [map_mul, map_sub, map_one, constantCoeff_X, constantCoeff_subst_exp constantCoeff_Llog]
    ring
  have hprod : (1 - X : PowerSeries ℚ) * (exp ℚ).subst Llog = 1 := by
    rw [hC, hc, map_one]
  calc (exp ℚ).subst Llog
      = ones * ((1 - X : PowerSeries ℚ) * (exp ℚ).subst Llog) := by
          rw [← mul_assoc, mul_comm ones, one_sub_X_mul_ones, one_mul]
    _ = ones := by rw [hprod, mul_one]

-- Step 3: Integrality and order of G n and Y n = G n ^ n - X ^ n

private lemma isInt_coeff_pow {f : PowerSeries ℚ} {N : ℕ}
    (hf : ∀ i ≤ N, ∃ z : ℤ, coeff i f = z) (k m : ℕ) (hm : m ≤ N) :
    ∃ z : ℤ, coeff m (f ^ k) = z := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨1, by simp⟩
    | succ m => exact ⟨0, by simp⟩
  | succ k ih =>
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ i ∈ Finset.range (m + 1), ∃ z : ℤ, coeff i f * coeff (m - i) (f ^ k) = z := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      obtain ⟨z1, hz1⟩ := hf i (by omega)
      obtain ⟨z2, hz2⟩ := ih (m - i) (by omega)
      exact ⟨z1 * z2, by rw [hz1, hz2]; push_cast; rfl⟩
    choose zf hzf using hterm
    refine ⟨∑ i ∈ (Finset.range (m + 1)).attach, zf i.1 i.2, ?_⟩
    rw [← Finset.sum_attach (Finset.range (m + 1)), Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact hzf i.1 i.2

private lemma G_coeff_isInt {G : PowerSeries ℚ} {n : ℕ} (hG : G = X + X * G ^ n) :
    ∀ m : ℕ, ∃ z : ℤ, coeff m G = z := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      refine ⟨0, ?_⟩
      have := congrArg (coeff 0) hG
      simpa using this
    | succ m =>
      have h1 : coeff (m + 1) G = coeff (m + 1) (X : PowerSeries ℚ) + coeff m (G ^ n) := by
        have := congrArg (coeff (m + 1)) hG
        simpa [map_add, coeff_succ_X_mul] using this
      obtain ⟨z1, hz1⟩ := isInt_coeff_pow (N := m) (fun i hi => ih i (by omega)) n m le_rfl
      rw [h1, hz1]
      by_cases hm0 : m = 0
      · subst hm0
        exact ⟨1 + z1, by simp⟩
      · have hne : m + 1 ≠ 1 := by omega
        refine ⟨z1, ?_⟩
        rw [coeff_X, if_neg hne, zero_add]

private lemma G_pow_sub_X_pow_props {G : PowerSeries ℚ} {n : ℕ} (hn : 1 ≤ n)
    (hG : G = X + X * G ^ n) :
    (∀ m : ℕ, ∃ z : ℤ, coeff m (G ^ n - (X : PowerSeries ℚ) ^ n) = z) ∧
    (X : PowerSeries ℚ) ^ (2 * n) ∣ G ^ n - (X : PowerSeries ℚ) ^ n := by
  have hint := G_coeff_isInt hG
  constructor
  · intro m
    obtain ⟨z1, hz1⟩ := isInt_coeff_pow (N := m) (fun i _ => hint i) n m le_rfl
    rw [map_sub, hz1, coeff_X_pow]
    split_ifs
    · exact ⟨z1 - 1, by push_cast; rfl⟩
    · exact ⟨z1, by ring⟩
  · have hXG : (X : PowerSeries ℚ) ∣ G := by
      refine ⟨1 + G ^ n, ?_⟩
      calc G = X + X * G ^ n := hG
        _ = X * (1 + G ^ n) := by ring
    have hXnGn : (X : PowerSeries ℚ) ^ n ∣ G ^ n := pow_dvd_pow_of_dvd hXG n
    have hG' : G = X * (1 + G ^ n) := by
      calc G = X + X * G ^ n := hG
        _ = X * (1 + G ^ n) := by ring
    have hGn : G ^ n = (X : PowerSeries ℚ) ^ n * (1 + G ^ n) ^ n := by
      calc G ^ n = ((X : PowerSeries ℚ) * (1 + G ^ n)) ^ n := congrArg (· ^ n) hG'
        _ = (X : PowerSeries ℚ) ^ n * (1 + G ^ n) ^ n := mul_pow _ _ _
    have hfac : G ^ n - (X : PowerSeries ℚ) ^ n = (X : PowerSeries ℚ) ^ n * ((1 + G ^ n) ^ n - 1) := by
      calc G ^ n - (X : PowerSeries ℚ) ^ n
          = (X : PowerSeries ℚ) ^ n * (1 + G ^ n) ^ n - (X : PowerSeries ℚ) ^ n := by
              exact congrArg (· - (X : PowerSeries ℚ) ^ n) hGn
        _ = (X : PowerSeries ℚ) ^ n * ((1 + G ^ n) ^ n - 1) := by ring
    have hdvd1 : (X : PowerSeries ℚ) ^ n ∣ (1 + G ^ n) ^ n - 1 := by
      have hbin : ∀ k : ℕ, (X : PowerSeries ℚ) ^ n ∣ (1 + G ^ n) ^ k - 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : (1 + G ^ n) ^ (k + 1) - 1 =
              (1 + G ^ n) * ((1 + G ^ n) ^ k - 1) + G ^ n := by
            rw [pow_succ']
            ring
          rw [hstep]
          exact dvd_add (dvd_mul_of_dvd_right ih _) hXnGn
      exact hbin n
    rw [hfac, two_mul, pow_add]
    exact mul_dvd_mul_left ((X : PowerSeries ℚ) ^ n) hdvd1

-- Step 4: Half-factorial integrality and its closure properties

private def IsHalfFactIntegral (F : PowerSeries ℚ) : Prop :=
  ∀ m : ℕ, ∃ z : ℤ, ((m / 2).factorial : ℚ) * coeff m F = z

private lemma halfFact_dvd_mul (i j : ℕ) :
    (i / 2).factorial * (j / 2).factorial ∣ ((i + j) / 2).factorial := by
  have h1 : (i / 2).factorial * (j / 2).factorial ∣ (i / 2 + j / 2).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial_add (i / 2) (j / 2)
  have h2 : i / 2 + j / 2 ≤ (i + j) / 2 := by omega
  exact h1.trans (Nat.factorial_dvd_factorial h2)

private lemma isHalfFactIntegral_mul {F H : PowerSeries ℚ}
    (hF : IsHalfFactIntegral F) (hH : IsHalfFactIntegral H) :
    IsHalfFactIntegral (F * H) := by
  intro m
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ∃ z : ℤ, ((m / 2).factorial : ℚ) * (coeff i F * coeff (m - i) H) = z := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp12 : i + (m - i) = m := Nat.add_sub_of_le him
    obtain ⟨z1, hz1⟩ := hF i
    obtain ⟨z2, hz2⟩ := hH (m - i)
    obtain ⟨q, hq⟩ := halfFact_dvd_mul i (m - i)
    rw [hp12] at hq
    refine ⟨(q : ℤ) * z1 * z2, ?_⟩
    have hqQ : ((m / 2).factorial : ℚ) =
        ((i / 2).factorial : ℚ) * (((m - i) / 2).factorial : ℚ) * (q : ℚ) := by
      exact_mod_cast hq
    rw [hqQ]
    calc ((i / 2).factorial : ℚ) * (((m - i) / 2).factorial : ℚ) * (q : ℚ) *
          (coeff i F * coeff (m - i) H)
        = (q : ℚ) * (((i / 2).factorial : ℚ) * coeff i F) *
            ((((m - i) / 2).factorial : ℚ) * coeff (m - i) H) := by ring
      _ = (q : ℚ) * (z1 : ℚ) * (z2 : ℚ) := by rw [hz1, hz2]
      _ = (((q : ℤ) * z1 * z2 : ℤ) : ℚ) := by push_cast; rfl
  choose zf hzf using hterm
  refine ⟨∑ i ∈ (Finset.range (m + 1)).attach, zf i.1 i.2, ?_⟩
  rw [← Finset.sum_attach (Finset.range (m + 1)), Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact hzf i.1 i.2

private lemma isHalfFactIntegral_one : IsHalfFactIntegral 1 := by
  intro m
  cases m with
  | zero => exact ⟨1, by simp⟩
  | succ m => exact ⟨0, by simp⟩

private lemma isHalfFactIntegral_ones : IsHalfFactIntegral ones := by
  intro m
  exact ⟨((m / 2).factorial : ℤ), by simp [ones]⟩

private lemma isHalfFactIntegral_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → PowerSeries ℚ) (hF : ∀ i ∈ s, IsHalfFactIntegral (F i)) :
    IsHalfFactIntegral (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using isHalfFactIntegral_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isHalfFactIntegral_mul (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma factorial_mul_pow_dvd_mul_factorial (n k : ℕ) (hn : 1 ≤ n) :
    k.factorial * n ^ k ∣ (n * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : n * (k + 1) = (n * k + (n - 1)) + 1 := by
      rw [Nat.mul_add, mul_one]
      omega
    have hle : n * k ≤ n * k + (n - 1) := by omega
    have hd1 : (n * k).factorial ∣ (n * k + (n - 1)).factorial :=
      Nat.factorial_dvd_factorial hle
    have hd2 : (k + 1) * n * (k.factorial * n ^ k) ∣
        (n * (k + 1)) * (n * k + (n - 1)).factorial := by
      rw [mul_comm (k + 1) n]
      exact Nat.mul_dvd_mul_left (n * (k + 1)) (ih.trans hd1)
    have hfacL : (k + 1).factorial * n ^ (k + 1) = (k + 1) * n * (k.factorial * n ^ k) := by
      rw [Nat.factorial_succ, pow_succ']
      ring
    have hfacR : (n * (k + 1)).factorial = (n * (k + 1)) * (n * k + (n - 1)).factorial := by
      conv_lhs => rw [hstep, Nat.factorial_succ]
      rw [← hstep]
    rw [hfacL, hfacR]
    exact hd2

private lemma isHalfFactIntegral_exp_div {Y : PowerSeries ℚ} {n : ℕ} (hn : 1 ≤ n)
    (hYint : ∀ m : ℕ, ∃ z : ℤ, coeff m Y = z) (hYdvd : X ^ (2 * n) ∣ Y) :
    IsHalfFactIntegral ((exp ℚ).subst (C ((n : ℚ)⁻¹) * Y)) := by
  have hY0 : constantCoeff Y = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    exact coeff_eq_zero_of_X_pow_dvd (by omega) hYdvd
  have hCY0 : constantCoeff (C ((n : ℚ)⁻¹) * Y) = 0 := by
    rw [map_mul, hY0, mul_zero]
  have hsub : HasSubst (C ((n : ℚ)⁻¹) * Y) := HasSubst.of_constantCoeff_zero hCY0
  intro m
  rw [coeff_subst' hsub]
  have hfin : finsum (fun d : ℕ => coeff d (exp ℚ) • coeff m ((C ((n : ℚ)⁻¹) * Y) ^ d)) =
      ∑ d ∈ Finset.range (m + 1), coeff d (exp ℚ) • coeff m ((C ((n : ℚ)⁻¹) * Y) ^ d) := by
    apply finsum_eq_sum_of_support_subset
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hdge : m + 1 ≤ d := by omega
    have hmd : m < 2 * n * d := by nlinarith
    have hXd : X ^ (2 * n * d) ∣ (C ((n : ℚ)⁻¹) * Y) ^ d := by
      rw [mul_pow, pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hYdvd d) _
    have h0 : coeff m ((C ((n : ℚ)⁻¹) * Y) ^ d) = 0 := coeff_eq_zero_of_X_pow_dvd hmd hXd
    exact hd (by simp [h0])
  rw [hfin, Finset.mul_sum]
  have hterm : ∀ d ∈ Finset.range (m + 1),
      ∃ z : ℤ, ((m / 2).factorial : ℚ) *
        (coeff d (exp ℚ) • coeff m ((C ((n : ℚ)⁻¹) * Y) ^ d)) = z := by
    intro d _
    by_cases hdm : 2 * n * d ≤ m
    · have hnd : n * d ≤ m / 2 := by
        have h2 : 2 * (n * d) ≤ m := by linarith
        omega
      have hdvd1 : d.factorial * n ^ d ∣ (n * d).factorial :=
        factorial_mul_pow_dvd_mul_factorial n d hn
      have hdvd2 : (n * d).factorial ∣ (m / 2).factorial := Nat.factorial_dvd_factorial hnd
      obtain ⟨q, hq⟩ := hdvd1.trans hdvd2
      obtain ⟨z, hz⟩ := isInt_coeff_pow (N := m) (fun i _ => hYint i) d m le_rfl
      refine ⟨(q : ℤ) * z, ?_⟩
      have hqQ : ((m / 2).factorial : ℚ) =
          (d.factorial : ℚ) * ((n : ℚ) ^ d) * (q : ℚ) := by
        exact_mod_cast hq
      have hpow : coeff m ((C ((n : ℚ)⁻¹) * Y) ^ d) = ((n : ℚ) ^ d)⁻¹ * coeff m (Y ^ d) := by
        rw [mul_pow, ← map_pow, coeff_C_mul, inv_pow]
      have hne1 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hne2 : ((n : ℚ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      rw [coeff_exp, smul_eq_mul, hpow, hz, hqQ]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      field_simp
      push_cast
      ring
    · have hmd : m < 2 * n * d := by omega
      have hXd : X ^ (2 * n * d) ∣ (C ((n : ℚ)⁻¹) * Y) ^ d := by
        rw [mul_pow, pow_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hYdvd d) _
      have h0 : coeff m ((C ((n : ℚ)⁻¹) * Y) ^ d) = 0 := coeff_eq_zero_of_X_pow_dvd hmd hXd
      exact ⟨0, by simp [h0]⟩
  choose zf hzf using hterm
  refine ⟨∑ d ∈ (Finset.range (m + 1)).attach, zf d.1 d.2, ?_⟩
  rw [← Finset.sum_attach (Finset.range (m + 1)), Int.cast_sum]
  apply Finset.sum_congr rfl
  intro d _
  exact hzf d.1 d.2

-- Step 5: Remainder with order >= m + 1 does not change coeff m of exp

private lemma coeff_mul_subst_exp_of_X_pow_dvd {m : ℕ} {P R : PowerSeries ℚ}
    (hR : X ^ (m + 1) ∣ R) :
    coeff m (P * (exp ℚ).subst R) = coeff m P := by
  have hR0 : constantCoeff R = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    exact coeff_eq_zero_of_X_pow_dvd (Nat.zero_lt_succ m) hR
  have hsub : HasSubst R := HasSubst.of_constantCoeff_zero hR0
  have hER : ∀ j ≤ m, coeff j ((exp ℚ).subst R) = if j = 0 then 1 else 0 := by
    intro j hj
    rw [coeff_subst' hsub]
    rw [finsum_eq_single _ 0]
    · cases j <;> simp
    · intro d hd
      have hRd' : X ^ (m + 1) ∣ R ^ d := hR.trans (dvd_pow_self R hd)
      have h0 : coeff j (R ^ d) = 0 := coeff_eq_zero_of_X_pow_dvd (by omega) hRd'
      simp [h0]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single m]
  · simp [hER 0 (Nat.zero_le m)]
  · intro i hi hne
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub0 : m - i ≠ 0 := by omega
    rw [hER (m - i) (by omega), if_neg hsub0, mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self m))

-- Putting everything together

private lemma main_proof (G : ℕ → PowerSeries ℚ)
    (hG : ∀ n : ℕ, 1 ≤ n → G n = X + X * G n ^ n) (m : ℕ) :
    ∃ z : ℤ, a G m = z := by
  let Y : ℕ → PowerSeries ℚ := fun n => G n ^ n - X ^ n
  have hYprops : ∀ n : ℕ, 1 ≤ n →
      (∀ k : ℕ, ∃ z : ℤ, coeff k (Y n) = z) ∧ X ^ (2 * n) ∣ Y n :=
    fun n hn => G_pow_sub_X_pow_props hn (hG n hn)
  let S : PowerSeries ℚ := ∑ n ∈ Finset.Icc 1 m, C ((n : ℚ)⁻¹) * Y n
  let R : PowerSeries ℚ := logA G - (Llog + S)
  have hS0 : constantCoeff S = 0 := by
    dsimp only [S]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hY0 : constantCoeff (Y n) = 0 := by
      rw [← coeff_zero_eq_constantCoeff]
      exact coeff_eq_zero_of_X_pow_dvd (by omega) (hYprops n hn1).2
    rw [map_mul, hY0, mul_zero]
  have hRdvd : X ^ (m + 1) ∣ R := by
    apply X_pow_dvd_of_coeff_zero
    intro j hj
    dsimp only [R]
    rw [map_sub, map_add, sub_eq_zero]
    cases j with
    | zero =>
      have hcL : coeff 0 Llog = 0 := by simp [Llog]
      have hcS : coeff 0 S = 0 := by rw [coeff_zero_eq_constantCoeff, hS0]
      simp [logA, hcL, hcS]
    | succ j =>
      have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
      have hjm : j + 1 ≤ m := by omega
      simp only [logA, Llog, coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
      dsimp only [S]
      rw [map_sum]
      have hSsplit : ∑ n ∈ Finset.Icc 1 m, coeff (j + 1) (C ((n : ℚ)⁻¹) * Y n) =
          ∑ n ∈ Finset.Icc 1 (j + 1), coeff (j + 1) (Y n) / (n : ℚ) := by
        have hsub : Finset.Icc 1 (j + 1) ⊆ Finset.Icc 1 m :=
          Finset.Icc_subset_Icc_right hjm
        rw [← Finset.sum_subset hsub]
        · apply Finset.sum_congr rfl
          intro n _
          rw [coeff_C_mul, div_eq_inv_mul]
        · intro n hnm hnj
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnm).1
          have hgt : j + 1 < n := by
            simp only [Finset.mem_Icc] at hnj
            omega
          have h0 : coeff (j + 1) (Y n) = 0 :=
            coeff_eq_zero_of_X_pow_dvd (by omega) (hYprops n hn1).2
          rw [coeff_C_mul, h0, mul_zero]
      rw [hSsplit]
      have hXsum : ∑ n ∈ Finset.Icc 1 (j + 1), coeff (j + 1) (X ^ n : PowerSeries ℚ) / (n : ℚ) =
          ((j + 1 : ℕ) : ℚ)⁻¹ := by
        rw [Finset.sum_eq_single (j + 1)]
        · rw [coeff_X_pow_self, one_div]
        · intro n hn hne
          rw [coeff_X_pow, if_neg (Ne.symm hne), zero_div]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_Icc.mpr ⟨hj1, le_rfl⟩)
      rw [← hXsum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      dsimp only [Y]
      rw [map_sub]
      ring
  have hR0 : constantCoeff R = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    exact coeff_eq_zero_of_X_pow_dvd (Nat.zero_lt_succ m) hRdvd
  have hlog : logA G = Llog + S + R := by dsimp only [R]; ring
  have hAeq : A G = (ones * ∏ n ∈ Finset.Icc 1 m, (exp ℚ).subst (C ((n : ℚ)⁻¹) * Y n)) *
      (exp ℚ).subst R := by
    unfold A
    rw [hlog, subst_exp_add (by simp [constantCoeff_Llog, hS0]) hR0,
      subst_exp_add constantCoeff_Llog hS0, subst_exp_Llog]
    congr 2
    dsimp only [S]
    apply subst_exp_sum
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hY0 : constantCoeff (Y n) = 0 := by
      rw [← coeff_zero_eq_constantCoeff]
      exact coeff_eq_zero_of_X_pow_dvd (by omega) (hYprops n hn1).2
    rw [map_mul, hY0, mul_zero]
  have hintProd : IsHalfFactIntegral
      (ones * ∏ n ∈ Finset.Icc 1 m, (exp ℚ).subst (C ((n : ℚ)⁻¹) * Y n)) := by
    apply isHalfFactIntegral_mul isHalfFactIntegral_ones
    apply isHalfFactIntegral_prod
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact isHalfFactIntegral_exp_div hn1 (hYprops n hn1).1 (hYprops n hn1).2
  unfold a
  rw [hAeq, coeff_mul_subst_exp_of_X_pow_dvd hRdvd]
  exact hintProd m

end A194558Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a194558.main :=
  A194558Proof.main_proof

import OMAStatements.S_oeis_a382131
import Mathlib.Tactic

namespace A382131Proof

open OMA.S_oeis_a382131 Filter
open scoped Topology Classical

private noncomputable def fReal (x : ℝ) : ℝ := x ^ (x / (x - 1))

private noncomputable def cNat (n : ℕ) : ℕ := ⌈fReal n⌉₊

private lemma fReal_eq_mul_exp {x : ℝ} (hx : 1 < x) :
    fReal x = x * Real.exp (Real.log x / (x - 1)) := by
  unfold fReal
  have hx0 : 0 < x := by linarith
  have hxm1 : x - 1 ≠ 0 := by linarith
  have hexp : x / (x - 1) = 1 + 1 / (x - 1) := by field_simp; ring
  rw [hexp, Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0]
  ring_nf

-- Step 1: Elementary log and exp bounds

private lemma two_mul_log_lt_sub_inv {u : ℝ} (hu : 1 < u) :
    2 * Real.log u < u - u⁻¹ := by
  let h : ℝ → ℝ := fun t => t - t⁻¹ - 2 * Real.log t
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt h (1 + t⁻¹ ^ 2 - 2 * t⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by
      have : (1 : ℝ) ≤ t := ht
      linarith
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    have h3 : HasDerivAt (fun s : ℝ => 2 * Real.log s) (2 * t⁻¹) t :=
      (Real.hasDerivAt_log ht0).const_mul 2
    have hsub := (h1.sub h2).sub h3
    have heq : 1 - -(t ^ 2)⁻¹ - 2 * t⁻¹ = 1 + t⁻¹ ^ 2 - 2 * t⁻¹ := by
      rw [inv_pow]
      ring
    rw [← heq]
    exact hsub
  have hmono : StrictMonoOn h (Set.Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : 1 < t := ht
      rw [(hderiv t (le_of_lt ht1)).deriv]
      have hsq : 1 + t⁻¹ ^ 2 - 2 * t⁻¹ = (1 - t⁻¹) ^ 2 := by ring
      rw [hsq]
      have hne : 1 - t⁻¹ ≠ 0 := by
        have ht0 : 0 < t := by linarith
        intro heq
        have : t⁻¹ = 1 := by linarith
        have : t = 1 := by
          have := congrArg Inv.inv this
          simpa using this
        linarith
      exact sq_pos_of_ne_zero hne
  have hlt : h 1 < h u := hmono (show (1 : ℝ) ≤ 1 from le_rfl) (le_of_lt hu) hu
  have h1 : h 1 = 0 := by simp [h]
  rw [h1] at hlt
  dsimp only [h] at hlt
  linarith

private lemma x_mul_log_sq_lt {x : ℝ} (hx : 1 < x) :
    x * Real.log x ^ 2 < (x - 1) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hu : 1 < Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hx
  have h2 := two_mul_log_lt_sub_inv hu
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (le_of_lt hx0)]
    ring
  have hsq_pos : 0 < Real.sqrt x := by linarith
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx0)
  have hmul : Real.sqrt x * Real.log x < x - 1 := by
    rw [hlog]
    have h1 : Real.sqrt x * (Real.sqrt x - (Real.sqrt x)⁻¹) = x - 1 := by
      rw [mul_sub, hsq, mul_inv_cancel₀ hsq_pos.ne']
    rw [← h1]
    exact mul_lt_mul_of_pos_left h2 hsq_pos
  have hnn : 0 ≤ Real.sqrt x * Real.log x :=
    mul_nonneg (le_of_lt hsq_pos) (Real.log_nonneg (le_of_lt hx))
  have hsq_lt : (Real.sqrt x * Real.log x) ^ 2 < (x - 1) ^ 2 :=
    sq_lt_sq' (by linarith) hmul
  have hlhs : (Real.sqrt x * Real.log x) ^ 2 = x * Real.log x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hx0)]
  linarith

private lemma log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hlog : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hx0]
    ring
  rw [hlog]
  have h1 : Real.log (Real.sqrt (Real.sqrt x)) ≤ Real.sqrt (Real.sqrt x) - 1 :=
    Real.log_le_sub_one_of_pos hs0
  linarith

private lemma exp_le_one_add_add_two_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + 2 * t ^ 2 := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    linarith [Real.add_one_le_exp (-t)]
  rw [Real.exp_neg] at h1
  have hpos1 : 0 < 1 - t := by linarith
  have hpos2 : 0 < Real.exp t := Real.exp_pos t
  have hinv : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [le_inv_comm₀ hpos2 hpos1]
    exact h1
  have h2 : (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos1]
    nlinarith
  exact hinv.trans h2

-- Step 2: Bounds on fReal n - n

private lemma log_le_fReal_sub {x : ℝ} (hx : 1 < x) :
    Real.log x ≤ fReal x - x := by
  rw [fReal_eq_mul_exp hx]
  have hx0 : 0 < x := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (le_of_lt hx)
  have hexp : 1 + Real.log x / (x - 1) ≤ Real.exp (Real.log x / (x - 1)) := by
    linarith [Real.add_one_le_exp (Real.log x / (x - 1))]
  have hmul : x * (1 + Real.log x / (x - 1)) ≤ x * Real.exp (Real.log x / (x - 1)) :=
    mul_le_mul_of_nonneg_left hexp (le_of_lt hx0)
  have hfrac : Real.log x ≤ x * (Real.log x / (x - 1)) := by
    rw [← mul_div_assoc, le_div_iff₀ hxm1]
    nlinarith
  linarith

private lemma fReal_sub_le {x : ℝ} (hx : 100 ≤ x) :
    fReal x - x ≤ Real.log x + 100 / Real.sqrt x := by
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq_ge : 10 ≤ Real.sqrt x := by
    rw [show (10 : ℝ) = Real.sqrt 100 by norm_num]
    exact Real.sqrt_le_sqrt hx
  have hlog_le : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) :=
    log_le_four_mul_sqrt_sqrt (by linarith)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_sq : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
    have h1 : Real.log x ^ 2 ≤ (4 * Real.sqrt (Real.sqrt x)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have h2 : (4 * Real.sqrt (Real.sqrt x)) ^ 2 = 16 * Real.sqrt x := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]
      ring
    linarith
  have hlog_le_sq : Real.log x ≤ 4 * Real.sqrt x := by
    have hss : Real.sqrt (Real.sqrt x) ≤ Real.sqrt x := by
      have : Real.sqrt (Real.sqrt x) ^ 2 ≤ Real.sqrt x ^ 2 := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
        nlinarith
      nlinarith [Real.sqrt_nonneg (Real.sqrt x)]
    linarith
  set t := Real.log x / (x - 1)
  have ht0 : 0 ≤ t := div_nonneg hlog_nn (le_of_lt hxm1)
  have hxm1_ge : x / 2 ≤ x - 1 := by linarith
  have ht1 : t ≤ 1 / 2 := by
    dsimp only [t]
    rw [div_le_div_iff₀ hxm1 (by norm_num : (0 : ℝ) < 2)]
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx0)
    nlinarith
  have hexp := exp_le_one_add_add_two_sq ht0 ht1
  rw [fReal_eq_mul_exp hx1]
  have hstep1 : x * Real.exp t - x ≤ x * t + 2 * x * t ^ 2 := by
    nlinarith
  have hterm1 : x * t - Real.log x ≤ 8 / Real.sqrt x := by
    have heq : x * t - Real.log x = Real.log x / (x - 1) := by
      dsimp only [t]
      field_simp
      ring
    rw [heq, div_le_div_iff₀ hxm1 hsq_pos]
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx0)
    nlinarith
  have hterm2 : 2 * x * t ^ 2 ≤ 92 / Real.sqrt x := by
    dsimp only [t]
    rw [div_pow]
    have heq : 2 * x * (Real.log x ^ 2 / (x - 1) ^ 2) =
        (2 * x * Real.log x ^ 2) / (x - 1) ^ 2 := by ring
    rw [heq, div_le_div_iff₀ (pow_pos hxm1 2) hsq_pos]
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx0)
    have h1 : 2 * x * Real.log x ^ 2 * Real.sqrt x ≤ 32 * x ^ 2 := by
      have : Real.log x ^ 2 * Real.sqrt x ≤ 16 * x := by nlinarith
      nlinarith
    have h2 : (x / 2) ^ 2 ≤ (x - 1) ^ 2 := by nlinarith
    have h3 : 92 * (x / 2) ^ 2 = 23 * x ^ 2 := by ring
    -- Note 32 vs 23: use tighter (x - 1) >= (99/100)*x so 92 * (99/100)^2 > 90 > 32!
    have h4 : (9 / 10 : ℝ) * x ≤ x - 1 := by linarith
    have h5 : (81 / 100 : ℝ) * x ^ 2 ≤ (x - 1) ^ 2 := by nlinarith
    nlinarith
  dsimp only [t] at hstep1 hterm1 hterm2
  have h100 : 8 / Real.sqrt x + 92 / Real.sqrt x = 100 / Real.sqrt x := by ring
  linarith

-- Step 3: Strict monotonicity of g(x) = fReal x - x on [2, ∞)

private lemma fReal_sub_strictMono : StrictMonoOn (fun x => fReal x - x) (Set.Ici (2 : ℝ)) := by
  let g : ℝ → ℝ := fun x => x * Real.exp (Real.log x / (x - 1)) - x
  have hEq : Set.EqOn (fun x => fReal x - x) g (Set.Ici 2) := fun x hx => by
    dsimp only [g]
    rw [fReal_eq_mul_exp (by linarith [Set.mem_Ici.mp hx])]
  have hderiv : ∀ x ∈ Set.Ici (2 : ℝ),
      HasDerivAt g (Real.exp (Real.log x / (x - 1)) *
        (1 + (x - 1 - x * Real.log x) / (x - 1) ^ 2) - 1) x := by
    intro x hx
    have hx2 : 2 ≤ x := hx
    have hx0 : x ≠ 0 := by linarith
    have hxm1 : x - 1 ≠ 0 := by linarith
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have hsub1 : HasDerivAt (fun s : ℝ => s - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have ht : HasDerivAt (fun s : ℝ => Real.log s / (s - 1))
        ((x⁻¹ * (x - 1) - Real.log x * 1) / (x - 1) ^ 2) x := hlog.div hsub1 hxm1
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (Real.log s / (s - 1)))
        (Real.exp (Real.log x / (x - 1)) *
          ((x⁻¹ * (x - 1) - Real.log x * 1) / (x - 1) ^ 2)) x := ht.exp
    have hprod := (hasDerivAt_id x).mul hexp
    have hg := hprod.sub (hasDerivAt_id x)
    have hsimp : 1 * Real.exp (Real.log x / (x - 1)) +
        x * (Real.exp (Real.log x / (x - 1)) * ((x⁻¹ * (x - 1) - Real.log x * 1) / (x - 1) ^ 2)) - 1 =
        Real.exp (Real.log x / (x - 1)) * (1 + (x - 1 - x * Real.log x) / (x - 1) ^ 2) - 1 := by
      have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
      calc 1 * Real.exp (Real.log x / (x - 1)) +
            x * (Real.exp (Real.log x / (x - 1)) * ((x⁻¹ * (x - 1) - Real.log x * 1) / (x - 1) ^ 2)) - 1
          = Real.exp (Real.log x / (x - 1)) *
              (1 + (x * x⁻¹ * (x - 1) - x * Real.log x) / (x - 1) ^ 2) - 1 := by ring
        _ = Real.exp (Real.log x / (x - 1)) *
              (1 + (x - 1 - x * Real.log x) / (x - 1) ^ 2) - 1 := by rw [hxinv, one_mul]
    rw [← hsimp]
    exact hg
  have hg_mono : StrictMonoOn g (Set.Ici 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 2)
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx2 : 2 < x := hx
      have hxm1 : 0 < x - 1 := by linarith
      rw [(hderiv x (le_of_lt hx2)).deriv]
      set t := Real.log x / (x - 1)
      have h1t : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hfac_pos : 0 < 1 + (x - 1 - x * Real.log x) / (x - 1) ^ 2 := by
        have hlog : Real.log x < x - 1 := Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
        have hnum : 0 < (x - 1) ^ 2 + (x - 1) - x * Real.log x := by nlinarith
        have hrewrite : 1 + (x - 1 - x * Real.log x) / (x - 1) ^ 2 =
            ((x - 1) ^ 2 + (x - 1) - x * Real.log x) / (x - 1) ^ 2 := by
          field_simp
          ring
        rw [hrewrite]
        exact div_pos hnum (pow_pos hxm1 2)
      have hmul : (1 + t) * (1 + (x - 1 - x * Real.log x) / (x - 1) ^ 2) ≤
          Real.exp t * (1 + (x - 1 - x * Real.log x) / (x - 1) ^ 2) :=
        mul_le_mul_of_nonneg_right h1t (le_of_lt hfac_pos)
      have hident : (1 + t) * (1 + (x - 1 - x * Real.log x) / (x - 1) ^ 2) - 1 =
          ((x - 1) ^ 2 - x * Real.log x ^ 2) / (x - 1) ^ 3 := by
        dsimp only [t]
        field_simp
        ring
      have hpos : 0 < ((x - 1) ^ 2 - x * Real.log x ^ 2) / (x - 1) ^ 3 :=
        div_pos (sub_pos.mpr (x_mul_log_sq_lt (by linarith))) (pow_pos hxm1 3)
      linarith
  intro x hx y hy hxy
  rw [hEq hx, hEq hy]
  exact hg_mono hx hy hxy

private lemma cNat_two : cNat 2 = 4 := by
  simp only [cNat, fReal, Nat.cast_ofNat]
  norm_num

private lemma cNat_lt_succ {n : ℕ} (hn : 2 ≤ n) : cNat n + 1 ≤ cNat (n + 1) := by
  have hlt : fReal n - n < fReal ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) := by
    have h := fReal_sub_strictMono (show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
      (show (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 2 ≤ n + 1))
      (by push_cast; linarith)
    exact h
  have hf : fReal n + 1 < fReal ((n + 1 : ℕ) : ℝ) := by
    push_cast at hlt ⊢
    linarith
  have hnn : 0 ≤ fReal n := by
    rw [fReal_eq_mul_exp (by exact_mod_cast (by omega : 1 < n))]
    positivity
  unfold cNat
  have hceil : ⌈fReal n⌉₊ + 1 = ⌈fReal n + 1⌉₊ := by
    rw [Nat.ceil_add_one hnn]
  rw [hceil]
  exact Nat.ceil_mono (le_of_lt hf)

private lemma cNat_strictMono {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) : cNat m < cNat n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  clear hmn
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    have := cNat_lt_succ hm
    omega
  | succ k ih =>
    have h2 := cNat_lt_succ (n := m + k + 1) (by omega)
    have hadd : m + (k + 1) + 1 = (m + k + 1) + 1 := by omega
    rw [hadd]
    omega

private lemma cNat_ge_four {n : ℕ} (hn : 2 ≤ n) : 4 ≤ cNat n := by
  by_cases h : n = 2
  · subst h; rw [cNat_two]
  · have := cNat_strictMono (m := 2) (n := n) le_rfl (by omega)
    rw [cNat_two] at this
    omega

-- Step 4: Exact count of IsTerm below cNat n

private lemma count_IsTerm_cNat {n : ℕ} (hn : 2 ≤ n) :
    Nat.count IsTerm (cNat n) = cNat n - n := by
  rw [Nat.count_eq_card_filter_range]
  have hpart : ((Finset.range (cNat n)).filter IsTerm).card +
      ((Finset.range (cNat n)).filter (fun m => m = 0 ∨ InA381767 m)).card = cNat n := by
    have hcompl : (Finset.range (cNat n)).filter (fun m => m = 0 ∨ InA381767 m) =
        (Finset.range (cNat n)).filter (fun m => ¬ IsTerm m) := by
      ext m
      rw [Finset.mem_filter, Finset.mem_filter]
      unfold IsTerm
      constructor
      · rintro ⟨hm, h0 | hA⟩
        · exact ⟨hm, fun h => by omega⟩
        · exact ⟨hm, fun h => h.2 hA⟩
      · rintro ⟨hm, hnot⟩
        refine ⟨hm, ?_⟩
        by_cases hm0 : m = 0
        · exact Or.inl hm0
        · exact Or.inr (by by_contra hA; exact hnot ⟨by omega, hA⟩)
    rw [hcompl, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
      Finset.filter_union_filter_not_eq, Finset.card_range]
  have hbad : (Finset.range (cNat n)).filter (fun m => m = 0 ∨ InA381767 m) =
      {0, 1} ∪ (Finset.Ico 2 n).image cNat := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨hmc, rfl | (rfl | ⟨j, hj2, rfl⟩)⟩
      · left; left; rfl
      · left; right; rfl
      · right
        refine ⟨j, ⟨hj2, ?_⟩, rfl⟩
        by_contra hge
        have hle : n ≤ j := by omega
        by_cases heq : n = j
        · subst heq; exact lt_irrefl _ hmc
        · exact lt_asymm hmc (cNat_strictMono hn (by omega))
    · rintro ((rfl | rfl) | ⟨j, ⟨hj2, hjn⟩, rfl⟩)
      · exact ⟨by have := cNat_ge_four hn; omega, Or.inl rfl⟩
      · exact ⟨by have := cNat_ge_four hn; omega, Or.inr (Or.inl rfl)⟩
      · exact ⟨cNat_strictMono hj2 hjn, Or.inr (Or.inr ⟨j, hj2, rfl⟩)⟩
  have hdisj : Disjoint ({0, 1} : Finset ℕ) ((Finset.Ico 2 n).image cNat) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx2
    have h4 := cNat_ge_four (Finset.mem_Ico.mp hj).1
    omega
  have hinj : Set.InjOn cNat (Finset.Ico 2 n : Set ℕ) := by
    intro i hi j hj hij
    have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (cNat_strictMono hi2 hlt).ne
    · exact heq
    · exact absurd hij.symm (cNat_strictMono hj2 hgt).ne
  have hcard_bad : ((Finset.range (cNat n)).filter (fun m => m = 0 ∨ InA381767 m)).card = n := by
    rw [hbad, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
      Nat.card_Ico]
    have h01 : ({0, 1} : Finset ℕ).card = 2 := by decide
    rw [h01]
    omega
  rw [hcard_bad] at hpart
  have hcnt_eq : ((Finset.range (cNat n)).filter IsTerm).card = cNat n - n := by omega
  convert hcnt_eq

private lemma IsTerm_infinite : {m : ℕ | IsTerm m}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro B
  set n := max 2 (⌈Real.exp ((B : ℝ) + 2)⌉₊ + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hlog : (B : ℝ) + 2 < Real.log (n : ℝ) := by
    have hlt : Real.exp ((B : ℝ) + 2) < (n : ℝ) := by
      have h1 : (⌈Real.exp ((B : ℝ) + 2)⌉₊ : ℝ) < (n : ℝ) := by
        exact_mod_cast (show ⌈Real.exp ((B : ℝ) + 2)⌉₊ < n by omega)
      exact lt_of_le_of_lt (Nat.le_ceil _) h1
    have := Real.log_lt_log (Real.exp_pos _) hlt
    rwa [Real.log_exp] at this
  have hfn : (n : ℝ) + Real.log (n : ℝ) ≤ fReal (n : ℝ) := by
    linarith [log_le_fReal_sub (x := (n : ℝ)) (by exact_mod_cast (by omega : 1 < n))]
  have hcn : (B : ℝ) + 2 < (cNat n : ℝ) - (n : ℝ) := by
    have hc : fReal (n : ℝ) ≤ (cNat n : ℝ) := Nat.le_ceil _
    linarith
  have hcnt : B + 1 < Nat.count IsTerm (cNat n) := by
    rw [count_IsTerm_cNat hn2]
    have : B + 2 ≤ cNat n - n := by
      have hle : (B : ℝ) + 2 < ((cNat n - n : ℕ) : ℝ) := by
        have hge : n ≤ cNat n := by
          have : (n : ℝ) ≤ (cNat n : ℝ) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))]
          exact_mod_cast this
        rw [Nat.cast_sub hge]
        exact hcn
      have : (B + 1 : ℕ) < cNat n - n := by
        exact_mod_cast (show ((B + 1 : ℕ) : ℝ) < ((cNat n - n : ℕ) : ℝ) by push_cast; linarith)
      omega
    omega
  -- If all IsTerm elements were <= B, then count IsTerm (cNat n) <= B + 1
  by_contra hno
  push_neg at hno
  have hsub : (Finset.range (cNat n)).filter IsTerm ⊆ Finset.range (B + 1) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hno m hm.2))
  have hle : Nat.count IsTerm (cNat n) ≤ B + 1 := by
    rw [Nat.count_eq_card_filter_range]
    simpa [Finset.card_range] using Finset.card_le_card hsub
  omega

private lemma a_lt_cNat_of_le {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (h : k ≤ cNat n - n) :
    a k < cNat n := by
  unfold a
  have hinf := IsTerm_infinite
  have hcnt : k - 1 < Nat.count IsTerm (cNat n) := by
    rw [count_IsTerm_cNat hn]
    omega
  by_contra hge
  push_neg at hge
  have hle := Nat.count_monotone IsTerm hge
  rw [Nat.count_nth_of_infinite hinf] at hle
  omega

private lemma cNat_lt_a_of_lt {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (h : cNat n - n < k) :
    cNat n < a k := by
  unfold a
  have hinf := IsTerm_infinite
  have hcnt : Nat.count IsTerm (cNat n) ≤ k - 1 := by
    rw [count_IsTerm_cNat hn]
    omega
  have hne : cNat n ≠ Nat.nth IsTerm (k - 1) := by
    intro heq
    have hterm : IsTerm (cNat n) := heq ▸ Nat.nth_mem_of_infinite hinf (k - 1)
    exact hterm.2 (Or.inr ⟨n, hn, rfl⟩)
  by_contra hge
  push_neg at hge
  have hlt : Nat.nth IsTerm (k - 1) < cNat n := lt_of_le_of_ne hge hne.symm
  have hle : Nat.count IsTerm (Nat.nth IsTerm (k - 1) + 1) ≤ Nat.count IsTerm (cNat n) :=
    Nat.count_monotone IsTerm hlt
  rw [Nat.count_succ, if_pos (Nat.nth_mem_of_infinite hinf (k - 1)),
    Nat.count_nth_of_infinite hinf] at hle
  omega

-- Step 5: Asymptotic equivalence a k ~ exp (k - 1)

private lemma main_proof :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.exp ((n : ℝ) - 1)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun n => (Real.exp_pos _).ne')]
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick δ in (0, 1/2) such that 1 - exp(-δ) < ε / 2
  set δ : ℝ := min (1 / 2) (ε / 4)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδeps : δ ≤ ε / 4 := min_le_right _ _
  -- Lower ratio bound: exp(-δ) >= 1 - δ >= 1 - ε/4
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  -- Choose K large enough that exp(K - 2) >= max (100000 / δ^2) (1000 / ε) and K >= 10
  have hK_exists : ∃ K : ℕ, 10 ≤ K ∧
      1000 ≤ Real.exp ((K : ℝ) - 2) ∧
      (100 : ℝ) / Real.sqrt (Real.exp ((K : ℝ) - 2) - 1) ≤ δ ∧
      ((K : ℝ) + 10) / Real.exp ((K : ℝ) - 1) ≤ ε / 2 ∧
      (1 : ℝ) / Real.exp ((K : ℝ) - 1) ≤ ε / 4 := by
    have ht1 : Tendsto (fun k : ℕ => Real.exp ((k : ℝ) - 2)) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    have ht2 : Tendsto (fun k : ℕ => (100 : ℝ) / Real.sqrt (Real.exp ((k : ℝ) - 2) - 1)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k : ℕ => Real.exp ((k : ℝ) - 2) - 1) atTop atTop :=
        ht1.atTop_add tendsto_const_nhds
      have hsq : Tendsto (fun k : ℕ => Real.sqrt (Real.exp ((k : ℝ) - 2) - 1)) atTop atTop :=
        (tendsto_atTop_atTop.mpr fun b => ⟨b ^ 2, fun x hx => by
          have := Real.sqrt_le_sqrt hx
          by_cases hb : 0 ≤ b
          · rwa [Real.sqrt_sq hb] at this
          · linarith [Real.sqrt_nonneg x]⟩).comp hsub
      exact tendsto_const_nhds.div_atTop hsq
    have ht3 : Tendsto (fun k : ℕ => ((k : ℝ) + 10) / Real.exp ((k : ℝ) - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) / Real.exp (k : ℝ)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.exp_neg, div_eq_mul_inv] using
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun k : ℕ => (1 : ℝ) / Real.exp (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
      have h3 : Tendsto (fun k : ℕ => Real.exp 1 * ((k : ℝ) / Real.exp (k : ℝ)) +
          10 * Real.exp 1 * ((1 : ℝ) / Real.exp (k : ℝ))) atTop (𝓝 0) := by
        simpa using (h1.const_mul (Real.exp 1)).add (h2.const_mul (10 * Real.exp 1))
      refine h3.congr fun k => ?_
      have hexp : Real.exp ((k : ℝ) - 1) = Real.exp (k : ℝ) / Real.exp 1 := by
        rw [Real.exp_sub]
      rw [hexp]
      field_simp
    have ht4 : Tendsto (fun k : ℕ => (1 : ℝ) / Real.exp ((k : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hev : ∀ᶠ k : ℕ in atTop,
        10 ≤ k ∧
        1000 ≤ Real.exp ((k : ℝ) - 2) ∧
        (100 : ℝ) / Real.sqrt (Real.exp ((k : ℝ) - 2) - 1) ≤ δ ∧
        ((k : ℝ) + 10) / Real.exp ((k : ℝ) - 1) ≤ ε / 2 ∧
        (1 : ℝ) / Real.exp ((k : ℝ) - 1) ≤ ε / 4 := by
      refine (eventually_ge_atTop 10).and ?_
      refine (ht1.eventually (eventually_ge_atTop 1000)).and ?_
      refine (ht2.eventually (Iic_mem_nhds hδ0)).and ?_
      refine (ht3.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).and ?_
      exact ht4.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
    obtain ⟨K, hK⟩ := hev.exists
    exact ⟨K, hK⟩
  obtain ⟨K, hK10, hKexp, hKsqrt, hKerr, hKinv⟩ := hK_exists
  refine ⟨K, fun k hk => ?_⟩
  have hk10 : 10 ≤ k := le_trans hK10 hk
  have hkR : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp_ge : 1000 ≤ Real.exp ((k : ℝ) - 2) :=
    hKexp.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp_pos : 0 < Real.exp ((k : ℝ) - 1) := Real.exp_pos _
  -- Upper bound: set n2 = ⌊exp(k - 1)⌋ + 1
  set n2 : ℕ := ⌊Real.exp ((k : ℝ) - 1)⌋₊ + 1
  have hn2_gt : Real.exp ((k : ℝ) - 1) < (n2 : ℝ) := by
    simpa [n2, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.exp ((k : ℝ) - 1))
  have hn2_le : (n2 : ℝ) ≤ Real.exp ((k : ℝ) - 1) + 1 := by
    have hfl : (⌊Real.exp ((k : ℝ) - 1)⌋₊ : ℝ) ≤ Real.exp ((k : ℝ) - 1) :=
      Nat.floor_le (le_of_lt hexp_pos)
    push_cast [n2]
    linarith
  have hn2_ge100 : (100 : ℝ) ≤ (n2 : ℝ) := by
    have : Real.exp ((k : ℝ) - 2) ≤ Real.exp ((k : ℝ) - 1) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hn2_ge2 : 2 ≤ n2 := by
    exact_mod_cast (show (2 : ℝ) ≤ (n2 : ℝ) by linarith)
  have hlog_n2 : (k : ℝ) - 1 < Real.log (n2 : ℝ) := by
    have := Real.log_lt_log hexp_pos hn2_gt
    rwa [Real.log_exp] at this
  have hfn2_gt : (n2 : ℝ) + ((k : ℝ) - 1) < fReal (n2 : ℝ) := by
    linarith [log_le_fReal_sub (x := (n2 : ℝ)) (by linarith)]
  have hcn2_ge : k ≤ cNat n2 - n2 := by
    have h1 : (n2 : ℝ) + ((k : ℝ) - 1) < (cNat n2 : ℝ) :=
      lt_of_lt_of_le hfn2_gt (Nat.le_ceil _)
    have h2 : n2 + k - 1 < cNat n2 := by
      have : ((n2 + k - 1 : ℕ) : ℝ) < (cNat n2 : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        linarith
      exact_mod_cast this
    omega
  have ha_lt : a k < cNat n2 := a_lt_cNat_of_le (by omega) hn2_ge2 hcn2_ge
  have hcn2_lt : (cNat n2 : ℝ) < (n2 : ℝ) + Real.log (n2 : ℝ) + 100 / Real.sqrt (n2 : ℝ) + 1 := by
    have hceil_lt : (cNat n2 : ℝ) < fReal (n2 : ℝ) + 1 := by
      have hnn : 0 ≤ fReal (n2 : ℝ) := by
        rw [fReal_eq_mul_exp (by linarith)]
        positivity
      exact Nat.ceil_lt_add_one hnn
    linarith [fReal_sub_le hn2_ge100]
  have hlog_n2_le : Real.log (n2 : ℝ) ≤ (k : ℝ) := by
    have hlt : (n2 : ℝ) ≤ Real.exp (k : ℝ) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp_k : Real.exp (k : ℝ) = Real.exp 1 * Real.exp ((k : ℝ) - 1) := by
        rw [← Real.exp_add]; congr 1; ring
      have : (1 : ℝ) ≤ Real.exp ((k : ℝ) - 1) := by
        have : Real.exp ((k : ℝ) - 2) ≤ Real.exp ((k : ℝ) - 1) := Real.exp_le_exp.mpr (by linarith)
        linarith
      nlinarith
    have := Real.log_le_log (by linarith) hlt
    rwa [Real.log_exp] at this
  have hsqrt_n2 : (100 : ℝ) / Real.sqrt (n2 : ℝ) ≤ 8 := by
    have hsq : (10 : ℝ) ≤ Real.sqrt (n2 : ℝ) := by
      rw [show (10 : ℝ) = Real.sqrt 100 by norm_num]
      exact Real.sqrt_le_sqrt hn2_ge100
    -- Wait: 100 / 10 = 10; actually n2 >= 1000 so sqrt n2 >= 31, 100/31 < 8!
    have hge400 : (400 : ℝ) ≤ (n2 : ℝ) := by
      have : Real.exp ((k : ℝ) - 2) ≤ Real.exp ((k : ℝ) - 1) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hsq20 : (20 : ℝ) ≤ Real.sqrt (n2 : ℝ) := by
      rw [show (20 : ℝ) = Real.sqrt 400 by norm_num]
      exact Real.sqrt_le_sqrt hge400
    rw [div_le_iff₀ (by linarith)]
    linarith
  have ha_upper : (a k : ℝ) ≤ Real.exp ((k : ℝ) - 1) + ((k : ℝ) + 10) := by
    have hltR : (a k : ℝ) < (cNat n2 : ℝ) := by exact_mod_cast ha_lt
    linarith
  have hratio_upper : (a k : ℝ) / Real.exp ((k : ℝ) - 1) ≤ 1 + ε / 2 := by
    have h1 : (a k : ℝ) / Real.exp ((k : ℝ) - 1) ≤
        1 + ((k : ℝ) + 10) / Real.exp ((k : ℝ) - 1) := by
      rw [div_le_iff₀ hexp_pos]
      have : (1 + ((k : ℝ) + 10) / Real.exp ((k : ℝ) - 1)) * Real.exp ((k : ℝ) - 1) =
          Real.exp ((k : ℝ) - 1) + ((k : ℝ) + 10) := by field_simp
      linarith
    have hmono_err : ((k : ℝ) + 10) / Real.exp ((k : ℝ) - 1) ≤
        ((K : ℝ) + 10) / Real.exp ((K : ℝ) - 1) := by
      rw [div_le_div_iff₀ hexp_pos (Real.exp_pos _)]
      have hdiff : Real.exp ((k : ℝ) - 1) = Real.exp ((k : ℝ) - (K : ℝ)) * Real.exp ((K : ℝ) - 1) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hdiff]
      have hlin : (1 : ℝ) + ((k : ℝ) - (K : ℝ)) ≤ Real.exp ((k : ℝ) - (K : ℝ)) := by
        linarith [Real.add_one_le_exp ((k : ℝ) - (K : ℝ))]
      have hposK : 0 < Real.exp ((K : ℝ) - 1) := Real.exp_pos _
      have h1 : (k : ℝ) + 10 ≤ ((K : ℝ) + 10) * (1 + ((k : ℝ) - (K : ℝ))) := by
        nlinarith [show (10 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK10]
      have h2 : (k : ℝ) + 10 ≤ ((K : ℝ) + 10) * Real.exp ((k : ℝ) - (K : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_left hlin (by positivity))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (le_of_lt hposK)
    linarith
  -- Lower bound: set n1 = ⌊exp(k - 1 - δ)⌋
  set n1 : ℕ := ⌊Real.exp ((k : ℝ) - 1 - δ)⌋₊
  have hexp_d_ge : Real.exp ((k : ℝ) - 2) ≤ Real.exp ((k : ℝ) - 1 - δ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hn1_gt : Real.exp ((k : ℝ) - 1 - δ) - 1 < (n1 : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp ((k : ℝ) - 1 - δ))
    linarith
  have hn1_le : (n1 : ℝ) ≤ Real.exp ((k : ℝ) - 1 - δ) :=
    Nat.floor_le (le_of_lt (Real.exp_pos _))
  have hn1_ge_expK : Real.exp ((K : ℝ) - 2) - 1 ≤ (n1 : ℝ) := by
    have : Real.exp ((K : ℝ) - 2) ≤ Real.exp ((k : ℝ) - 2) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hn1_ge100 : (100 : ℝ) ≤ (n1 : ℝ) := by linarith
  have hn1_ge2 : 2 ≤ n1 := by
    exact_mod_cast (show (2 : ℝ) ≤ (n1 : ℝ) by linarith)
  have hlog_n1 : Real.log (n1 : ℝ) ≤ (k : ℝ) - 1 - δ := by
    have := Real.log_le_log (by linarith) hn1_le
    rwa [Real.log_exp] at this
  have hsqrt_n1 : (100 : ℝ) / Real.sqrt (n1 : ℝ) ≤ δ := by
    have hsq : Real.sqrt (Real.exp ((K : ℝ) - 2) - 1) ≤ Real.sqrt (n1 : ℝ) :=
      Real.sqrt_le_sqrt hn1_ge_expK
    have hpos_sq : 0 < Real.sqrt (Real.exp ((K : ℝ) - 2) - 1) :=
      Real.sqrt_pos.mpr (by linarith)
    have hdiv : (100 : ℝ) / Real.sqrt (n1 : ℝ) ≤ (100 : ℝ) / Real.sqrt (Real.exp ((K : ℝ) - 2) - 1) :=
      div_le_div_of_nonneg_left (by norm_num) hpos_sq hsq
    exact hdiv.trans hKsqrt
  have hfn1_le : fReal (n1 : ℝ) ≤ (n1 : ℝ) + ((k : ℝ) - 1) := by
    linarith [fReal_sub_le hn1_ge100]
  have hcn1_lt : cNat n1 - n1 < k := by
    have hceil_le : cNat n1 ≤ n1 + k - 1 := by
      unfold cNat
      rw [Nat.ceil_le]
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith
    omega
  have ha_gt : cNat n1 < a k := cNat_lt_a_of_lt (by omega) hn1_ge2 hcn1_lt
  have hcn1_ge : (n1 : ℝ) ≤ (cNat n1 : ℝ) := by
    have h1 : (n1 : ℝ) ≤ fReal (n1 : ℝ) := by
      linarith [log_le_fReal_sub (x := (n1 : ℝ)) (by linarith),
        Real.log_nonneg (show (1 : ℝ) ≤ (n1 : ℝ) by linarith)]
    exact h1.trans (Nat.le_ceil _)
  have ha_lower : Real.exp ((k : ℝ) - 1 - δ) - 1 < (a k : ℝ) := by
    have hgtR : (cNat n1 : ℝ) < (a k : ℝ) := by exact_mod_cast ha_gt
    linarith
  have hratio_lower : 1 - ε / 2 ≤ (a k : ℝ) / Real.exp ((k : ℝ) - 1) := by
    have hexp_split : Real.exp ((k : ℝ) - 1 - δ) = Real.exp (-δ) * Real.exp ((k : ℝ) - 1) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (-δ) - 1 / Real.exp ((k : ℝ) - 1) < (a k : ℝ) / Real.exp ((k : ℝ) - 1) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hexp_pos]
      rw [← hexp_split]
      linarith
    have hinv_k : 1 / Real.exp ((k : ℝ) - 1) ≤ ε / 4 := by
      have : Real.exp ((K : ℝ) - 1) ≤ Real.exp ((k : ℝ) - 1) := Real.exp_le_exp.mpr (by linarith)
      exact (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) this).trans hKinv
    linarith
  rw [Pi.div_apply, Real.dist_eq, abs_lt]
  constructor <;> linarith

end A382131Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a382131.main :=
  A382131Proof.main_proof

import OMAStatements.S_oeis_a046960

namespace OMA.S_oeis_a046960

open Real Filter Topology

section BesselODE

private noncomputable def besselJ0' (x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * (x / 2) ^ (2 * m + 1) /
    ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ))

private lemma summable_besselJ0 (x : ℝ) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)) := by
  have hdom : Summable (fun k : ℕ => ((x / 2) ^ 2) ^ k / (Nat.factorial k : ℝ)) :=
    Real.summable_pow_div_factorial ((x / 2) ^ 2)
  refine Summable.of_norm_bounded hdom fun k => ?_
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial k : ℝ))]
  rw [← abs_div]
  have hpow : |x / 2| ^ (2 * k) = ((x / 2) ^ 2) ^ k := by
    rw [pow_mul, sq_abs]
  rw [hpow]
  have hfact : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfact

private lemma summable_besselJ0' (x : ℝ) :
    Summable (fun m : ℕ => (-1 : ℝ) ^ (m + 1) * (x / 2) ^ (2 * m + 1) /
      ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ))) := by
  have hdom : Summable (fun m : ℕ => |x / 2| * (((x / 2) ^ 2) ^ m / (Nat.factorial m : ℝ))) :=
    (Real.summable_pow_div_factorial ((x / 2) ^ 2)).mul_left |x / 2|
  refine Summable.of_norm_bounded hdom fun m => ?_
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial m : ℝ)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial (m + 1) : ℝ))]
  rw [← abs_div]
  have hpow : |x / 2| ^ (2 * m + 1) = |x / 2| * ((x / 2) ^ 2) ^ m := by
    rw [pow_succ, pow_mul, sq_abs]; ring
  rw [hpow, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hfact : (Nat.factorial m : ℝ) ≤ (Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
    have h2 : (0 : ℝ) ≤ (Nat.factorial m : ℝ) := by positivity
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfact

private lemma hasDerivAt_besselJ0 (x : ℝ) : HasDerivAt besselJ0 (besselJ0' x) x := by
  set R : ℝ := |x| + 1
  have hR1 : 1 ≤ R := by linarith [abs_nonneg x]
  have hR0 : 0 < R := by linarith
  let g : ℕ → ℝ → ℝ := fun k y => (-1 : ℝ) ^ k * (y / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)
  let g' : ℕ → ℝ → ℝ := fun k y =>
    if k = 0 then 0
    else (-1 : ℝ) ^ k * (y / 2) ^ (2 * k - 1) / ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial k : ℝ))
  let u : ℕ → ℝ := fun k => (R ^ 2) ^ k / (Nat.factorial k : ℝ)
  have hu : Summable u := Real.summable_pow_div_factorial (R ^ 2)
  have hg : ∀ k y, y ∈ Set.Ioo (-R) R → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero =>
      simp only [g, g', pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one,
        mul_one, ↓reduceIte]
      exact hasDerivAt_const y (1 : ℝ)
    | succ m =>
      simp only [g, g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) y := by
        simpa using (hasDerivAt_id y).div_const (2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => (t / 2) ^ (2 * (m + 1)))
          (((2 * (m + 1) : ℕ) : ℝ) * (y / 2) ^ (2 * (m + 1) - 1) * (1 / 2)) y :=
        h1.fun_pow (2 * (m + 1))
      have h3 := (h2.const_mul ((-1 : ℝ) ^ (m + 1))).div_const ((Nat.factorial (m + 1) : ℝ) ^ 2)
      have heq : (-1 : ℝ) ^ (m + 1) * (((2 * (m + 1) : ℕ) : ℝ) * (y / 2) ^ (2 * (m + 1) - 1) * (1 / 2)) /
          ((Nat.factorial (m + 1) : ℝ) ^ 2) =
          (-1 : ℝ) ^ (m + 1) * (y / 2) ^ (2 * (m + 1) - 1) /
          ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) := by
        have hfact : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        rw [Nat.cast_mul, Nat.cast_ofNat]
        conv_lhs => rw [sq, hfact]
        field_simp
        rw [hfact]; ring
      rwa [heq] at h3
  have hg' : ∀ k y, y ∈ Set.Ioo (-R) R → ‖g' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero =>
      simp only [g', u, ↓reduceIte, norm_zero]
      positivity
    | succ m =>
      simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial m : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial (m + 1) : ℝ))]
      rw [← abs_div]
      have hyR : |y / 2| ≤ R := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hy_abs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        linarith
      have hpow1 : |y / 2| ^ (2 * (m + 1) - 1) ≤ R ^ (2 * (m + 1) - 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hyR _
      have hpow2 : R ^ (2 * (m + 1) - 1) ≤ R ^ (2 * (m + 1)) :=
        pow_le_pow_right₀ hR1 (by omega)
      have hpow3 : R ^ (2 * (m + 1)) = (R ^ 2) ^ (m + 1) := by rw [pow_mul]
      have hfact : (Nat.factorial (m + 1) : ℝ) ≤ (Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ) := by
        have h1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
        have h2 : (0 : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) := by positivity
        nlinarith
      calc |y / 2| ^ (2 * (m + 1) - 1) / ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ))
          ≤ (R ^ 2) ^ (m + 1) / ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) :=
            div_le_div_of_nonneg_right (hpow1.trans (hpow2.trans hpow3.le)) (by positivity)
        _ ≤ (R ^ 2) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfact
  have hx_mem : x ∈ Set.Ioo (-R) R := by
    have := neg_abs_le x; have := le_abs_self x
    exact ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, by linarith⟩
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    hg hg' h0_mem (summable_besselJ0 0) hx_mem
  have htsum_eq : (∑' k : ℕ, g' k x) = besselJ0' x := by
    have hsum_g' : Summable (fun k => g' k x) :=
      Summable.of_norm_bounded hu fun k => hg' k x hx_mem
    rw [hsum_g'.tsum_eq_zero_add]
    simp only [g', ↓reduceIte, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel, besselJ0']
    congr 1
  rw [htsum_eq] at hderiv
  exact hderiv

private lemma hasDerivAt_mul_besselJ0' (x : ℝ) :
    HasDerivAt (fun t : ℝ => t * besselJ0' t) (-x * besselJ0 x) x := by
  set R : ℝ := |x| + 1
  have hR1 : 1 ≤ R := by linarith [abs_nonneg x]
  have hR0 : 0 < R := by linarith
  let g : ℕ → ℝ → ℝ := fun m y =>
    (-1 : ℝ) ^ (m + 1) * 2 * (y / 2) ^ (2 * m + 2) /
      ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ))
  let g' : ℕ → ℝ → ℝ := fun m y =>
    -y * ((-1 : ℝ) ^ m * (y / 2) ^ (2 * m) / ((Nat.factorial m : ℝ) ^ 2))
  let u : ℕ → ℝ := fun m => R * ((R ^ 2) ^ m / (Nat.factorial m : ℝ))
  have hu : Summable u := (Real.summable_pow_div_factorial (R ^ 2)).mul_left R
  have hfun : (fun t : ℝ => t * besselJ0' t) = fun t => ∑' m : ℕ, g m t := by
    ext t
    simp only [besselJ0', ← tsum_mul_left, g]
    congr 1; ext m
    rw [pow_succ]
    ring
  rw [hfun]
  have hg : ∀ m y, y ∈ Set.Ioo (-R) R → HasDerivAt (g m) (g' m y) y := by
    intro m y _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) y := by
      simpa using (hasDerivAt_id y).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => (t / 2) ^ (2 * m + 2))
        (((2 * m + 2 : ℕ) : ℝ) * (y / 2) ^ (2 * m + 1) * (1 / 2)) y := by
      simpa using h1.fun_pow (2 * m + 2)
    have h3 := (h2.const_mul ((-1 : ℝ) ^ (m + 1) * 2)).div_const
      ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ))
    have heq : (-1 : ℝ) ^ (m + 1) * 2 * (((2 * m + 2 : ℕ) : ℝ) * (y / 2) ^ (2 * m + 1) * (1 / 2)) /
        ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) = g' m y := by
      dsimp only [g']
      have hfact : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h2m2 : ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h2m2, hfact, pow_succ (-1 : ℝ) m, pow_succ (y / 2) (2 * m)]
      field_simp
    rwa [heq] at h3
  have hg' : ∀ m y, y ∈ Set.Ioo (-R) R → ‖g' m y‖ ≤ u m := by
    intro m y hy
    dsimp only [g', u]
    simp only [norm_mul, norm_neg, norm_div, norm_pow, norm_one, one_pow, one_mul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial m : ℝ))]
    rw [← abs_div]
    have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    have hy2R : |y / 2| ≤ R := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hpow : |y / 2| ^ (2 * m) ≤ (R ^ 2) ^ m := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) hy2R _
    have hfact : (Nat.factorial m : ℝ) ≤ (Nat.factorial m : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
      nlinarith
    exact mul_le_mul hyR
      ((div_le_div_of_nonneg_right hpow (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hfact))
      (by positivity) hR0.le
  have hx_mem : x ∈ Set.Ioo (-R) R := by
    have := neg_abs_le x; have := le_abs_self x
    exact ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, by linarith⟩
  have hg0 : Summable (fun m => g m 0) := by
    have hzero : (fun m => g m 0) = fun _ => (0 : ℝ) := by
      ext m; simp [g]
    rw [hzero]; exact summable_zero
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    hg hg' h0_mem hg0 hx_mem
  have htsum_eq : (∑' m : ℕ, g' m x) = -x * besselJ0 x := by
    simp only [g', tsum_mul_left, besselJ0]
  rw [htsum_eq] at hderiv
  exact hderiv

private lemma hasDerivAt_besselJ0' {x : ℝ} (hx : 0 < x) :
    HasDerivAt besselJ0' (-besselJ0 x - besselJ0' x / x) x := by
  have hfun : besselJ0' =ᶠ[𝓝 x] fun t => (t * besselJ0' t) / t := by
    filter_upwards [eventually_ne_nhds hx.ne'] with t ht
    rw [mul_div_cancel_left₀ _ ht]
  have hd : HasDerivAt (fun t : ℝ => (t * besselJ0' t) / t)
      (((-x * besselJ0 x) * x - (x * besselJ0' x) * 1) / x ^ 2) x :=
    (hasDerivAt_mul_besselJ0' x).fun_div (hasDerivAt_id x) hx.ne'
  have heq : ((-x * besselJ0 x) * x - (x * besselJ0' x) * 1) / x ^ 2 =
      -besselJ0 x - besselJ0' x / x := by
    have hx0 : x ≠ 0 := hx.ne'
    field_simp
  rw [heq] at hd
  exact hd.congr_of_eventuallyEq hfun

private lemma besselJ0_one_pos : (1 / 2 : ℝ) ≤ besselJ0 1 := by
  have hsum := summable_besselJ0 1
  rw [besselJ0, hsum.tsum_eq_zero_add]
  have h0 : (-1 : ℝ) ^ 0 * ((1 : ℝ) / 2) ^ (2 * 0) / ((Nat.factorial 0 : ℝ) ^ 2) = 1 := by norm_num
  rw [h0]
  have htail_sum : Summable (fun k : ℕ =>
      (-1 : ℝ) ^ (k + 1) * ((1 : ℝ) / 2) ^ (2 * (k + 1)) / ((Nat.factorial (k + 1) : ℝ) ^ 2)) :=
    hsum.comp_injective (add_left_injective 1)
  have hgeo : Summable (fun k : ℕ => (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4)
  have hnorm_le : ∀ k : ℕ,
      ‖(-1 : ℝ) ^ (k + 1) * ((1 : ℝ) / 2) ^ (2 * (k + 1)) / ((Nat.factorial (k + 1) : ℝ) ^ 2)‖ ≤
        (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
    intro k
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ))]
    have hpow : (1 / 2 : ℝ) ^ (2 * (k + 1)) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
      rw [pow_mul, pow_succ']; norm_num
    rw [hpow]
    have hfact1 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      nlinarith
    exact div_le_self (by positivity) hfact1
  have hnorm_sum : Summable (fun k : ℕ =>
      ‖(-1 : ℝ) ^ (k + 1) * ((1 : ℝ) / 2) ^ (2 * (k + 1)) / ((Nat.factorial (k + 1) : ℝ) ^ 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hgeo
  have hle : |∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * ((1 : ℝ) / 2) ^ (2 * (k + 1)) /
      ((Nat.factorial (k + 1) : ℝ) ^ 2)| ≤ 1 / 3 := by
    calc |∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * ((1 : ℝ) / 2) ^ (2 * (k + 1)) /
            ((Nat.factorial (k + 1) : ℝ) ^ 2)|
        ≤ ∑' k : ℕ, ‖(-1 : ℝ) ^ (k + 1) * ((1 : ℝ) / 2) ^ (2 * (k + 1)) /
            ((Nat.factorial (k + 1) : ℝ) ^ 2)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k :=
          hnorm_sum.tsum_le_tsum hnorm_le hgeo
      _ = (1 / 4 : ℝ) * (1 - 1 / 4)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 1 / 3 := by norm_num
  linarith [(abs_le.mp hle).1]

end BesselODE

section Asymptotic

private noncomputable def u (x : ℝ) : ℝ := Real.sqrt x * besselJ0 x

private noncomputable def u' (x : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt x)) * besselJ0 x + Real.sqrt x * besselJ0' x

private noncomputable def energy (x : ℝ) : ℝ := u x ^ 2 + u' x ^ 2

private noncomputable def ampA (x : ℝ) : ℝ := u x * Real.cos x - u' x * Real.sin x

private noncomputable def ampB (x : ℝ) : ℝ := u x * Real.sin x + u' x * Real.cos x

private lemma hasDerivAt_u {x : ℝ} (hx : 0 < x) : HasDerivAt u (u' x) x := by
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.ne'
  have h2 : HasDerivAt besselJ0 (besselJ0' x) x := hasDerivAt_besselJ0 x
  exact h1.fun_mul h2

private lemma hasDerivAt_u' {x : ℝ} (hx : 0 < x) :
    HasDerivAt u' (-(1 + 1 / (4 * x ^ 2)) * u x) x := by
  have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hx0 : x ≠ 0 := hx.ne'
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx0
  have hcoeff : HasDerivAt (fun t : ℝ => 1 / (2 * Real.sqrt t))
      (-(2 * (1 / (2 * Real.sqrt x))) / (2 * Real.sqrt x) ^ 2) x := by
    have h2sq : HasDerivAt (fun t : ℝ => 2 * Real.sqrt t) (2 * (1 / (2 * Real.sqrt x))) x :=
      hsqrt.const_mul 2
    have hinv := h2sq.fun_inv (by positivity)
    simpa [one_div] using hinv
  have hp1 := hcoeff.fun_mul (hasDerivAt_besselJ0 x)
  have hp2 := hsqrt.fun_mul (hasDerivAt_besselJ0' hx)
  have hsum := hp1.fun_add hp2
  have heq : -(2 * (1 / (2 * Real.sqrt x))) / (2 * Real.sqrt x) ^ 2 * besselJ0 x +
      1 / (2 * Real.sqrt x) * besselJ0' x +
      (1 / (2 * Real.sqrt x) * besselJ0' x +
        Real.sqrt x * (-besselJ0 x - besselJ0' x / x)) =
      -(1 + 1 / (4 * x ^ 2)) * u x := by
    dsimp only [u]
    have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have hsq4 : Real.sqrt x ^ 4 = x ^ 2 := by
      calc Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 := by ring
        _ = x ^ 2 := by rw [hsq2]
    field_simp
    rw [hsq4, hsq2]
    ring
  rwa [heq] at hsum

private lemma hasDerivAt_energy {x : ℝ} (hx : 0 < x) :
    HasDerivAt energy (-(1 / (2 * x ^ 2)) * u x * u' x) x := by
  have h1 : HasDerivAt (fun t => u t ^ 2) (2 * u x * u' x) x := by
    simpa [pow_one, mul_comm, mul_assoc] using (hasDerivAt_u hx).fun_pow 2
  have h2 : HasDerivAt (fun t => u' t ^ 2) (2 * u' x * (-(1 + 1 / (4 * x ^ 2)) * u x)) x := by
    simpa [pow_one, mul_comm, mul_assoc] using (hasDerivAt_u' hx).fun_pow 2
  have hsum := h1.fun_add h2
  have heq : 2 * u x * u' x + 2 * u' x * (-(1 + 1 / (4 * x ^ 2)) * u x) =
      -(1 / (2 * x ^ 2)) * u x * u' x := by ring
  rwa [heq] at hsum

private lemma energy_bounds {x : ℝ} (hx : 1 ≤ x) :
    energy 1 * Real.exp (-1 / 4) ≤ energy x ∧ energy x ≤ energy 1 * Real.exp (1 / 4) := by
  have h1_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < t := fun t ht => lt_of_lt_of_le zero_lt_one ht
  constructor
  · have hmono : MonotoneOn (fun t : ℝ => energy t * Real.exp (-1 / (4 * t))) (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · intro t ht
        have htp := h1_pos t ht
        have hdE := (hasDerivAt_energy htp).continuousAt
        have hdexp : ContinuousAt (fun s : ℝ => Real.exp (-1 / (4 * s))) t :=
          Real.continuous_exp.continuousAt.comp
            (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity))
        exact (hdE.mul hdexp).continuousWithinAt
      · intro t ht
        have htp : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
        have hdE := hasDerivAt_energy htp
        have harg : HasDerivAt (fun s : ℝ => -1 / (4 * s)) (1 / (4 * t ^ 2)) t := by
          have h1 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
            simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
          have h2 := (h1.fun_inv (by positivity)).const_mul (-1 : ℝ)
          have heq : (-1 : ℝ) * (-(4 : ℝ) / (4 * t) ^ 2) = 1 / (4 * t ^ 2) := by
            have ht0 : t ≠ 0 := htp.ne'
            field_simp
          have hfun : (fun s : ℝ => (-1 : ℝ) * (4 * s)⁻¹) = fun s => -1 / (4 * s) := by
            ext s; ring
          rw [hfun, heq] at h2
          exact h2
        exact (hdE.fun_mul (Real.hasDerivAt_exp _ |>.comp t harg)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htp : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
        have hdE := hasDerivAt_energy htp
        have harg : HasDerivAt (fun s : ℝ => -1 / (4 * s)) (1 / (4 * t ^ 2)) t := by
          have h1 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
            simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
          have h2 := (h1.fun_inv (by positivity)).const_mul (-1 : ℝ)
          have heq : (-1 : ℝ) * (-(4 : ℝ) / (4 * t) ^ 2) = 1 / (4 * t ^ 2) := by
            have ht0 : t ≠ 0 := htp.ne'
            field_simp
          have hfun : (fun s : ℝ => (-1 : ℝ) * (4 * s)⁻¹) = fun s => -1 / (4 * s) := by
            ext s; ring
          rw [hfun, heq] at h2
          exact h2
        have hd : HasDerivAt (fun s : ℝ => energy s * Real.exp (-1 / (4 * s)))
            (-(1 / (2 * t ^ 2)) * u t * u' t * Real.exp (-1 / (4 * t)) +
              energy t * (Real.exp (-1 / (4 * t)) * (1 / (4 * t ^ 2)))) t :=
          hdE.fun_mul (Real.hasDerivAt_exp _ |>.comp t harg)
        rw [hd.deriv]
        have hfac : -(1 / (2 * t ^ 2)) * u t * u' t * Real.exp (-1 / (4 * t)) +
            energy t * (Real.exp (-1 / (4 * t)) * (1 / (4 * t ^ 2))) =
            (Real.exp (-1 / (4 * t)) / (4 * t ^ 2)) * (u t - u' t) ^ 2 := by
          dsimp only [energy]; ring
        rw [hfac]
        positivity
    have h := hmono (by simp : (1 : ℝ) ∈ Set.Ici 1) hx hx
    dsimp only at h
    have hexp_le : Real.exp (-1 / (4 * x)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) < 4 * x := by linarith
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le
    have hE_nonneg : 0 ≤ energy x := by dsimp only [energy]; positivity
    have h41 : (-1 : ℝ) / (4 * 1) = -1 / 4 := by norm_num
    rw [h41] at h
    calc energy 1 * Real.exp (-1 / 4)
        ≤ energy x * Real.exp (-1 / (4 * x)) := h
      _ ≤ energy x * 1 := mul_le_mul_of_nonneg_left hexp_le hE_nonneg
      _ = energy x := mul_one _
  · have hanti : AntitoneOn (fun t : ℝ => energy t * Real.exp (1 / (4 * t))) (Set.Ici 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
      · intro t ht
        have htp := h1_pos t ht
        have hdE := (hasDerivAt_energy htp).continuousAt
        have hdexp : ContinuousAt (fun s : ℝ => Real.exp (1 / (4 * s))) t :=
          Real.continuous_exp.continuousAt.comp
            (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity))
        exact (hdE.mul hdexp).continuousWithinAt
      · intro t ht
        have htp : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
        have hdE := hasDerivAt_energy htp
        have harg : HasDerivAt (fun s : ℝ => 1 / (4 * s)) (-(1 / (4 * t ^ 2))) t := by
          have h1 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
            simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
          have h2 := h1.fun_inv (by positivity)
          have heq : -(4 : ℝ) / (4 * t) ^ 2 = -(1 / (4 * t ^ 2)) := by
            have ht0 : t ≠ 0 := htp.ne'
            field_simp
          have hfun : (fun s : ℝ => (4 * s)⁻¹) = fun s => 1 / (4 * s) := by
            ext s; simp [one_div]
          rw [hfun, heq] at h2
          exact h2
        exact (hdE.fun_mul (Real.hasDerivAt_exp _ |>.comp t harg)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htp : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
        have hdE := hasDerivAt_energy htp
        have harg : HasDerivAt (fun s : ℝ => 1 / (4 * s)) (-(1 / (4 * t ^ 2))) t := by
          have h1 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
            simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
          have h2 := h1.fun_inv (by positivity)
          have heq : -(4 : ℝ) / (4 * t) ^ 2 = -(1 / (4 * t ^ 2)) := by
            have ht0 : t ≠ 0 := htp.ne'
            field_simp
          have hfun : (fun s : ℝ => (4 * s)⁻¹) = fun s => 1 / (4 * s) := by
            ext s; simp [one_div]
          rw [hfun, heq] at h2
          exact h2
        have hd : HasDerivAt (fun s : ℝ => energy s * Real.exp (1 / (4 * s)))
            (-(1 / (2 * t ^ 2)) * u t * u' t * Real.exp (1 / (4 * t)) +
              energy t * (Real.exp (1 / (4 * t)) * -(1 / (4 * t ^ 2)))) t :=
          hdE.fun_mul (Real.hasDerivAt_exp _ |>.comp t harg)
        rw [hd.deriv]
        have hfac : -(1 / (2 * t ^ 2)) * u t * u' t * Real.exp (1 / (4 * t)) +
            energy t * (Real.exp (1 / (4 * t)) * -(1 / (4 * t ^ 2))) =
            -((Real.exp (1 / (4 * t)) / (4 * t ^ 2)) * (u t + u' t) ^ 2) := by
          dsimp only [energy]; ring
        rw [hfac]
        exact neg_nonpos.mpr (by positivity)
    have h := hanti (by simp : (1 : ℝ) ∈ Set.Ici 1) hx hx
    dsimp only at h
    have hexp_ge : 1 ≤ Real.exp (1 / (4 * x)) := by
      rw [Real.one_le_exp_iff]
      positivity
    have hE_nonneg : 0 ≤ energy x := by dsimp only [energy]; positivity
    have h41 : (1 : ℝ) / (4 * 1) = 1 / 4 := by norm_num
    rw [h41] at h
    calc energy x
        = energy x * 1 := (mul_one _).symm
      _ ≤ energy x * Real.exp (1 / (4 * x)) := mul_le_mul_of_nonneg_left hexp_ge hE_nonneg
      _ ≤ energy 1 * Real.exp (1 / 4) := h

private lemma hasDerivAt_ampA {x : ℝ} (hx : 0 < x) :
    HasDerivAt ampA ((1 / (4 * x ^ 2)) * u x * Real.sin x) x := by
  have h1 := (hasDerivAt_u hx).fun_mul (Real.hasDerivAt_cos x)
  have h2 := (hasDerivAt_u' hx).fun_mul (Real.hasDerivAt_sin x)
  have hd := h1.fun_sub h2
  have heq : (u' x * Real.cos x + u x * -Real.sin x) -
      (-(1 + 1 / (4 * x ^ 2)) * u x * Real.sin x + u' x * Real.cos x) =
      (1 / (4 * x ^ 2)) * u x * Real.sin x := by ring
  rwa [heq] at hd

private lemma hasDerivAt_ampB {x : ℝ} (hx : 0 < x) :
    HasDerivAt ampB (-(1 / (4 * x ^ 2)) * u x * Real.cos x) x := by
  have h1 := (hasDerivAt_u hx).fun_mul (Real.hasDerivAt_sin x)
  have h2 := (hasDerivAt_u' hx).fun_mul (Real.hasDerivAt_cos x)
  have hd := h1.fun_add h2
  have heq : (u' x * Real.sin x + u x * Real.cos x) +
      (-(1 + 1 / (4 * x ^ 2)) * u x * Real.cos x + u' x * -Real.sin x) =
      -(1 / (4 * x ^ 2)) * u x * Real.cos x := by ring
  rwa [heq] at hd

private lemma exists_limit_of_deriv_le_inv_sq {f f' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ x : ℝ, 1 ≤ x → HasDerivAt f (f' x) x)
    (hbound : ∀ x : ℝ, 1 ≤ x → |f' x| ≤ C / x ^ 2) :
    ∃ L : ℝ, ∀ x : ℝ, 1 ≤ x → |f x - L| ≤ C / x := by
  let g₁ : ℝ → ℝ := fun t => f t - C / t
  let g₂ : ℝ → ℝ := fun t => f t + C / t
  have hd_inv : ∀ t : ℝ, 1 ≤ t → HasDerivAt (fun s : ℝ => C / s) (-(C / t ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have h1 := ((hasDerivAt_id t).fun_inv ht0).const_mul C
    have hfun : (fun s : ℝ => C * (id s)⁻¹) = fun s => C / s := by ext s; simp [div_eq_mul_inv]
    have heq : C * (-(1 : ℝ) / (id t) ^ 2) = -(C / t ^ 2) := by simp; ring
    rw [hfun, heq] at h1
    exact h1
  have hmono : MonotoneOn g₁ (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht
      exact ((hderiv t ht).continuousAt.sub (hd_inv t ht).continuousAt).continuousWithinAt
    · intro t ht
      have ht1 : 1 ≤ t := interior_subset ht
      exact ((hderiv t ht1).fun_sub (hd_inv t ht1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht1 : 1 ≤ t := interior_subset ht
      rw [((hderiv t ht1).fun_sub (hd_inv t ht1)).deriv]
      have := (abs_le.mp (hbound t ht1)).1
      linarith
  have hanti : AntitoneOn g₂ (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · intro t ht
      exact ((hderiv t ht).continuousAt.add (hd_inv t ht).continuousAt).continuousWithinAt
    · intro t ht
      have ht1 : 1 ≤ t := interior_subset ht
      exact ((hderiv t ht1).fun_add (hd_inv t ht1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht1 : 1 ≤ t := interior_subset ht
      rw [((hderiv t ht1).fun_add (hd_inv t ht1)).deriv]
      have := (abs_le.mp (hbound t ht1)).2
      linarith
  have hle_cross : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → g₁ x ≤ g₂ y := by
    intro x y hx hy
    set z := max x y
    have hxz : x ≤ z := le_max_left x y
    have hyz : y ≤ z := le_max_right x y
    have hz1 : 1 ≤ z := hx.trans hxz
    have h1 : g₁ x ≤ g₁ z := hmono hx hz1 hxz
    have h2 : g₂ z ≤ g₂ y := hanti hy hz1 hyz
    have h3 : g₁ z ≤ g₂ z := by
      dsimp only [g₁, g₂]
      have : 0 ≤ C / z := div_nonneg hC (by linarith)
      linarith
    linarith
  let S : Set ℝ := g₁ '' Set.Ici 1
  have hS_ne : S.Nonempty := ⟨g₁ 1, 1, by simp, rfl⟩
  have hS_bdd : BddAbove S := ⟨g₂ 1, by rintro _ ⟨x, hx, rfl⟩; exact hle_cross x 1 hx le_rfl⟩
  refine ⟨sSup S, fun x hx => ?_⟩
  have h1 : g₁ x ≤ sSup S := le_csSup hS_bdd ⟨x, hx, rfl⟩
  have h2 : sSup S ≤ g₂ x := csSup_le hS_ne (by rintro _ ⟨y, hy, rfl⟩; exact hle_cross y x hy hx)
  dsimp only [g₁, g₂] at h1 h2
  rw [abs_le]
  constructor <;> linarith

private lemma besselJ0_asymptotic :
    ∃ r φ C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ x : ℝ, 1 ≤ x → |Real.sqrt x * besselJ0 x - r * Real.cos (x - φ)| ≤ C / x := by
  set M : ℝ := Real.sqrt (energy 1 * Real.exp (1 / 4))
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hu_le : ∀ x : ℝ, 1 ≤ x → |u x| ≤ M := by
    intro x hx
    have hE := (energy_bounds hx).2
    have hsq : u x ^ 2 ≤ energy 1 * Real.exp (1 / 4) := by
      change u x ^ 2 + u' x ^ 2 ≤ energy 1 * Real.exp (1 / 4) at hE
      nlinarith [sq_nonneg (u' x)]
    have hM2 : M ^ 2 = energy 1 * Real.exp (1 / 4) := by
      apply Real.sq_sqrt
      have : 0 ≤ energy 1 := by dsimp only [energy]; positivity
      positivity
    rw [← hM2] at hsq
    have := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hM0] at this
  obtain ⟨A_inf, hA⟩ := exists_limit_of_deriv_le_inv_sq (C := M / 4) (by positivity)
    (fun x hx => hasDerivAt_ampA (by linarith))
    (fun x hx => by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * x ^ 2))]
      calc 1 / (4 * x ^ 2) * |u x| * |Real.sin x|
          ≤ 1 / (4 * x ^ 2) * M * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hu_le x hx) (by positivity))
              (Real.abs_sin_le_one x) (abs_nonneg _) (by positivity)
        _ = M / 4 / x ^ 2 := by ring)
  obtain ⟨B_inf, hB⟩ := exists_limit_of_deriv_le_inv_sq (C := M / 4) (by positivity)
    (fun x hx => hasDerivAt_ampB (by linarith))
    (fun x hx => by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * x ^ 2))]
      calc 1 / (4 * x ^ 2) * |u x| * |Real.cos x|
          ≤ 1 / (4 * x ^ 2) * M * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hu_le x hx) (by positivity))
              (Real.abs_cos_le_one x) (abs_nonneg _) (by positivity)
        _ = M / 4 / x ^ 2 := by ring)
  have hE1_pos : 0 < energy 1 := by
    have hb1 := besselJ0_one_pos
    have hu1 : u 1 = besselJ0 1 := by simp [u]
    dsimp only [energy]
    rw [hu1]
    nlinarith [sq_nonneg (u' 1)]
  have hAB_pos : 0 < A_inf ^ 2 + B_inf ^ 2 := by
    have hE_lo : 0 < energy 1 * Real.exp (-1 / 4) := by positivity
    by_contra hle
    push Not at hle
    have hA0 : A_inf = 0 := by nlinarith [sq_nonneg A_inf, sq_nonneg B_inf]
    have hB0 : B_inf = 0 := by nlinarith [sq_nonneg A_inf, sq_nonneg B_inf]
    set X : ℝ := max 1 (M + 1 + (M + 1) / Real.sqrt (energy 1 * Real.exp (-1 / 4)))
    have hX1 : 1 ≤ X := le_max_left _ _
    have hX_pos : 0 < X := by linarith
    have hAX : |ampA X| ≤ M / 4 / X := by simpa [hA0] using hA X hX1
    have hBX : |ampB X| ≤ M / 4 / X := by simpa [hB0] using hB X hX1
    have hEX : ampA X ^ 2 + ampB X ^ 2 = energy X := by
      dsimp only [ampA, ampB, energy]
      have hsc := Real.sin_sq_add_cos_sq X
      nlinarith
    have hEX_lo : energy 1 * Real.exp (-1 / 4) ≤ energy X := (energy_bounds hX1).1
    have hsqA : ampA X ^ 2 ≤ (M / 4 / X) ^ 2 := by
      have := abs_le.mp hAX; nlinarith
    have hsqB : ampB X ^ 2 ≤ (M / 4 / X) ^ 2 := by
      have := abs_le.mp hBX; nlinarith
    have hX_big : (M + 1) / Real.sqrt (energy 1 * Real.exp (-1 / 4)) ≤ X := by
      have : M + 1 + (M + 1) / Real.sqrt (energy 1 * Real.exp (-1 / 4)) ≤ X := le_max_right _ _
      linarith
    have hrt_pos : 0 < Real.sqrt (energy 1 * Real.exp (-1 / 4)) := Real.sqrt_pos.mpr hE_lo
    have hM_lt : M / 4 / X < Real.sqrt (energy 1 * Real.exp (-1 / 4)) / 2 := by
      rw [div_lt_div_iff₀ hX_pos (by norm_num)]
      have h1 : (M + 1) ≤ X * Real.sqrt (energy 1 * Real.exp (-1 / 4)) :=
        (div_le_iff₀ hrt_pos).mp hX_big
      nlinarith
    have hsq_lt : (M / 4 / X) ^ 2 < (energy 1 * Real.exp (-1 / 4)) / 4 := by
      have h1 : (M / 4 / X) ^ 2 < (Real.sqrt (energy 1 * Real.exp (-1 / 4)) / 2) ^ 2 := by
        nlinarith [show 0 ≤ M / 4 / X by positivity]
      have h2 : (Real.sqrt (energy 1 * Real.exp (-1 / 4)) / 2) ^ 2 =
          (energy 1 * Real.exp (-1 / 4)) / 4 := by
        rw [div_pow, Real.sq_sqrt hE_lo.le]; norm_num
      linarith
    linarith
  let z_inf : ℂ := ⟨A_inf, B_inf⟩
  let r : ℝ := ‖z_inf‖
  let φ : ℝ := Complex.arg z_inf
  have hr_pos : 0 < r := by
    have hz_ne : z_inf ≠ 0 := by
      intro h0
      have h1 : A_inf = 0 := congr_arg Complex.re h0
      have h2 : B_inf = 0 := congr_arg Complex.im h0
      rw [h1, h2] at hAB_pos
      norm_num at hAB_pos
    exact norm_pos_iff.mpr hz_ne
  refine ⟨r, φ, M / 2, hr_pos, by positivity, fun x hx => ?_⟩
  have hA_eq : r * Real.cos φ = A_inf := Complex.norm_mul_cos_arg z_inf
  have hB_eq : r * Real.sin φ = B_inf := Complex.norm_mul_sin_arg z_inf
  have hu_id : Real.sqrt x * besselJ0 x = ampA x * Real.cos x + ampB x * Real.sin x := by
    dsimp only [ampA, ampB, u]
    have hsc := Real.sin_sq_add_cos_sq x
    calc Real.sqrt x * besselJ0 x
        = (Real.sqrt x * besselJ0 x) * (Real.sin x ^ 2 + Real.cos x ^ 2) := by rw [hsc, mul_one]
      _ = (Real.sqrt x * besselJ0 x * Real.cos x - u' x * Real.sin x) * Real.cos x +
          (Real.sqrt x * besselJ0 x * Real.sin x + u' x * Real.cos x) * Real.sin x := by ring
  have hcos_id : r * Real.cos (x - φ) = A_inf * Real.cos x + B_inf * Real.sin x := by
    rw [Real.cos_sub, mul_add]
    rw [← hA_eq, ← hB_eq]
    ring
  rw [hu_id, hcos_id]
  have hsub : (ampA x * Real.cos x + ampB x * Real.sin x) -
      (A_inf * Real.cos x + B_inf * Real.sin x) =
      (ampA x - A_inf) * Real.cos x + (ampB x - B_inf) * Real.sin x := by ring
  rw [hsub]
  calc |(ampA x - A_inf) * Real.cos x + (ampB x - B_inf) * Real.sin x|
      ≤ |(ampA x - A_inf) * Real.cos x| + |(ampB x - B_inf) * Real.sin x| := abs_add_le _ _
    _ = |ampA x - A_inf| * |Real.cos x| + |ampB x - B_inf| * |Real.sin x| := by
        rw [abs_mul, abs_mul]
    _ ≤ (M / 4 / x) * 1 + (M / 4 / x) * 1 := by
        refine add_le_add
          (mul_le_mul (hA x hx) (Real.abs_cos_le_one x) (abs_nonneg _) (by positivity))
          (mul_le_mul (hB x hx) (Real.abs_sin_le_one x) (abs_nonneg _) (by positivity))
    _ = M / 2 / x := by ring

end Asymptotic

section Kronecker

private lemma irrational_nat_div_two_pi {d : ℕ} (hd : 0 < d) :
    Irrational ((d : ℝ) / (2 * π)) := by
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1 : Irrational (2 * π) := irrational_pi.ratCast_mul (show (2 : ℚ) ≠ 0 by norm_num)
  have h2 : Irrational ((2 * π)⁻¹) := h1.inv
  have h3 : Irrational ((d : ℚ) * (2 * π)⁻¹) := h2.ratCast_mul hdq
  simpa [div_eq_mul_inv] using h3

private lemma exists_small_step_of_irrational {α : ℝ} (hα : Irrational α) {N : ℕ} (hN : 0 < N) :
    ∃ q : ℕ, 0 < q ∧ ∃ s : ℝ, ∃ m : ℤ, (q : ℝ) * α - (m : ℝ) = s ∧ 0 < |s| ∧ |s| < 1 / (N : ℝ) := by
  let f : Fin (N + 1) → Fin N := fun i =>
    ⟨Nat.floor ((N : ℝ) * Int.fract ((i : ℕ) * α)), by
      have h1 : (0 : ℝ) ≤ (N : ℝ) * Int.fract ((i : ℕ) * α) :=
        mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _)
      have h2 : (N : ℝ) * Int.fract ((i : ℕ) * α) < (N : ℝ) := by
        calc (N : ℝ) * Int.fract ((i : ℕ) * α) < (N : ℝ) * 1 :=
              mul_lt_mul_of_pos_left (Int.fract_lt_one _) (Nat.cast_pos.mpr hN)
          _ = (N : ℝ) := mul_one _
      exact (Nat.floor_lt h1).mpr h2⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hne
  wlog hij : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hne.symm heq.symm hval.symm (lt_of_le_of_ne (not_lt.mp hij) hval.symm)
  set q : ℕ := (j : ℕ) - (i : ℕ)
  have hq : 0 < q := Nat.sub_pos_of_lt hij
  have hfloor_eq : Nat.floor ((N : ℝ) * Int.fract ((i : ℕ) * α)) =
      Nat.floor ((N : ℝ) * Int.fract ((j : ℕ) * α)) :=
    congr_arg Fin.val heq
  set k : ℕ := Nat.floor ((N : ℝ) * Int.fract ((i : ℕ) * α))
  have hi_lo : (k : ℝ) ≤ (N : ℝ) * Int.fract ((i : ℕ) * α) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
  have hi_hi : (N : ℝ) * Int.fract ((i : ℕ) * α) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_lo : (k : ℝ) ≤ (N : ℝ) * Int.fract ((j : ℕ) * α) := by
    rw [hfloor_eq]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
  have hj_hi : (N : ℝ) * Int.fract ((j : ℕ) * α) < (k : ℝ) + 1 := by
    rw [hfloor_eq]; exact Nat.lt_floor_add_one _
  have hdiff_lt : |Int.fract ((j : ℕ) * α) - Int.fract ((i : ℕ) * α)| < 1 / (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [abs_lt]
    constructor
    · have h2 : -1 / (N : ℝ) < Int.fract ((j : ℕ) * α) - Int.fract ((i : ℕ) * α) :=
        (div_lt_iff₀ hNpos).mpr (by linarith)
      rw [neg_div] at h2
      linarith
    · exact (lt_div_iff₀ hNpos).mpr (by linarith)
  set m : ℤ := ⌊(j : ℕ) * α⌋ - ⌊(i : ℕ) * α⌋
  set s : ℝ := Int.fract ((j : ℕ) * α) - Int.fract ((i : ℕ) * α)
  have hqm : (q : ℝ) * α - (m : ℝ) = s := by
    have hqcast : (q : ℝ) = ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := Nat.cast_sub hij.le
    dsimp only [m, s, Int.fract]
    rw [hqcast]
    push_cast
    ring
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, sub_eq_zero] at hqm
    have hrat : α = ((m : ℚ) / (q : ℚ) : ℝ) := by
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      push_cast
      field_simp
      linarith
    have hrat' : (↑((m : ℚ) / (q : ℚ)) : ℝ) = α := by
      push_cast at hrat ⊢; linarith
    exact hα ⟨(m : ℚ) / (q : ℚ), hrat'⟩
  exact ⟨q, hq, s, m, hqm, abs_pos.mpr hs_ne, hdiff_lt⟩

private lemma exists_arith_prog_cos_near {d : ℕ} (hd : 0 < d) (a₀ : ℕ) (φ τ : ℝ) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ |Real.cos (((a₀ + k * d : ℕ) : ℝ) - φ) - Real.cos τ| < 1 / 4 := by
  have hα : Irrational ((d : ℝ) / (2 * π)) := irrational_nat_div_two_pi hd
  obtain ⟨q, hq, s, m, hqm, hs_pos, hs_lt⟩ := exists_small_step_of_irrational hα (N := 30) (by norm_num)
  have h2pi : 0 < 2 * π := by linarith [Real.pi_pos]
  let base : ℝ := (((a₀ + K * d : ℕ) : ℝ) - φ - τ) / (2 * π)
  let r : ℝ := Int.fract (-base)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hex_t : ∃ t : ℕ, ∃ z : ℤ, |(base + (t : ℝ) * s) - (z : ℝ)| < 1 / 30 := by
    rcases lt_or_gt_of_ne (abs_pos.mp hs_pos) with hneg | hpos
    · have hs_neg : 0 < -s := neg_pos.mpr hneg
      have hs_lt' : -s < 1 / 30 := by rw [abs_of_neg hneg] at hs_lt; exact hs_lt
      let r' : ℝ := Int.fract base
      have hr'0 : 0 ≤ r' := Int.fract_nonneg _
      let t : ℕ := Nat.floor (r' / (-s))
      have ht_lo : (t : ℝ) ≤ r' / (-s) := Nat.floor_le (div_nonneg hr'0 hs_neg.le)
      have ht_hi : r' / (-s) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (t : ℝ) * (-s) ≤ r' := (le_div_iff₀ hs_neg).mp ht_lo
      have h2 : r' < ((t : ℝ) + 1) * (-s) := (div_lt_iff₀ hs_neg).mp ht_hi
      refine ⟨t, ⌊base⌋, ?_⟩
      have heq : base + (t : ℝ) * s - (⌊base⌋ : ℝ) = r' - (t : ℝ) * (-s) := by
        dsimp only [r', Int.fract]; ring
      rw [heq, abs_of_nonneg (by linarith)]
      linarith
    · have hs_lt' : s < 1 / 30 := by rw [abs_of_pos hpos] at hs_lt; exact hs_lt
      let t : ℕ := Nat.floor (r / s)
      have ht_lo : (t : ℝ) ≤ r / s := Nat.floor_le (div_nonneg hr0 hpos.le)
      have ht_hi : r / s < (t : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (t : ℝ) * s ≤ r := (le_div_iff₀ hpos).mp ht_lo
      have h2 : r < ((t : ℝ) + 1) * s := (div_lt_iff₀ hpos).mp ht_hi
      refine ⟨t, -⌊-base⌋, ?_⟩
      have heq : base + (t : ℝ) * s - ((-⌊-base⌋ : ℤ) : ℝ) = (t : ℝ) * s - r := by
        dsimp only [r, Int.fract]; push_cast; ring
      rw [heq, abs_of_nonpos (by linarith)]
      linarith
  obtain ⟨t, z, hz⟩ := hex_t
  refine ⟨K + t * q, Nat.le_add_right K (t * q), ?_⟩
  let z' : ℤ := z + (t : ℤ) * m
  have hangle : (((a₀ + (K + t * q) * d : ℕ) : ℝ) - φ) - (τ + (z' : ℝ) * (2 * π)) =
      (2 * π) * ((base + (t : ℝ) * s) - (z : ℝ)) := by
    have hcast : ((a₀ + (K + t * q) * d : ℕ) : ℝ) =
        ((a₀ + K * d : ℕ) : ℝ) + (t : ℝ) * ((q : ℝ) * (d : ℝ)) := by push_cast; ring
    have hqmul : (q : ℝ) * (d : ℝ) = (2 * π) * (s + (m : ℝ)) := by
      have h2pi0 : 2 * π ≠ 0 := h2pi.ne'
      have h1 : (q : ℝ) * ((d : ℝ) / (2 * π)) = s + (m : ℝ) := by linarith
      calc (q : ℝ) * (d : ℝ) = (2 * π) * ((q : ℝ) * ((d : ℝ) / (2 * π))) := by field_simp
        _ = (2 * π) * (s + (m : ℝ)) := by rw [h1]
    dsimp only [base, z']
    rw [hcast, hqmul]
    have h2pi0 : 2 * π ≠ 0 := h2pi.ne'
    push_cast
    field_simp
    ring
  have hcos_per : Real.cos (τ + (z' : ℝ) * (2 * π)) = Real.cos τ :=
    Real.cos_add_int_mul_two_pi τ z'
  rw [← hcos_per]
  have hlip : |Real.cos (((a₀ + (K + t * q) * d : ℕ) : ℝ) - φ) - Real.cos (τ + (z' : ℝ) * (2 * π))| ≤
      |(((a₀ + (K + t * q) * d : ℕ) : ℝ) - φ) - (τ + (z' : ℝ) * (2 * π))| := by
    have h := Real.lipschitzWith_cos.dist_le_mul
      (((a₀ + (K + t * q) * d : ℕ) : ℝ) - φ) (τ + (z' : ℝ) * (2 * π))
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    exact h
  rw [hangle, abs_mul, abs_of_pos h2pi] at hlip
  have hpi : π < 3.15 := Real.pi_lt_d2
  calc |Real.cos (((a₀ + (K + t * q) * d : ℕ) : ℝ) - φ) - Real.cos (τ + (z' : ℝ) * (2 * π))|
      ≤ (2 * π) * |(base + (t : ℝ) * s) - (z : ℝ)| := hlip
    _ < (2 * π) * (1 / 30) := mul_lt_mul_of_pos_left hz h2pi
    _ < 1 / 4 := by linarith

end Kronecker

section Disproof

private lemma exists_besselJ0_pos_lt (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, M < m ∧ 0 < besselJ0 m ∧ besselJ0 m < ε := by
  obtain ⟨r, φ, C, hr, hC, hasymp⟩ := besselJ0_asymptotic
  set K : ℕ := max (M + 1) (max (Nat.ceil (4 * C / r) + 1) (Nat.ceil (((r + C) / ε) ^ 2) + 1))
  obtain ⟨k, hk, hcos⟩ := exists_arith_prog_cos_near (d := 1) one_pos 0 φ 0 K
  simp only [zero_add, mul_one, Real.cos_zero] at hcos
  refine ⟨k, ?_, ?_, ?_⟩
  · have hM1 : M + 1 ≤ K := le_max_left _ _
    omega
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ K := le_trans (Nat.succ_le_succ (Nat.zero_le M)) (le_max_left _ _)
      exact_mod_cast le_trans this hk
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have ha := (abs_le.mp (hasymp k hk1)).1
    have hcos_gt : (3 / 4 : ℝ) < Real.cos ((k : ℝ) - φ) := by linarith [(abs_lt.mp hcos).1]
    have hk_big : 4 * C / r < (k : ℝ) := by
      have h1 : Nat.ceil (4 * C / r) + 1 ≤ K :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : (Nat.ceil (4 * C / r) : ℝ) < (k : ℝ) := by exact_mod_cast (show Nat.ceil (4 * C / r) < k by omega)
      exact (Nat.le_ceil _).trans_lt h2
    have hCk : C / (k : ℝ) < r / 4 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      have := (div_lt_iff₀ hr).mp hk_big
      linarith
    have hprod_pos : 0 < Real.sqrt (k : ℝ) * besselJ0 k := by
      have hrcos : r * (3 / 4 : ℝ) < r * Real.cos ((k : ℝ) - φ) :=
        mul_lt_mul_of_pos_left hcos_gt hr
      linarith
    exact (mul_pos_iff_of_pos_left hsqrt_pos).mp hprod_pos
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ K := le_trans (Nat.succ_le_succ (Nat.zero_le M)) (le_max_left _ _)
      exact_mod_cast le_trans this hk
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have ha := (abs_le.mp (hasymp k hk1)).2
    have hcos_le : Real.cos ((k : ℝ) - φ) ≤ 1 := Real.cos_le_one _
    have hCk : C / (k : ℝ) ≤ C := div_le_self hC hk1
    have hprod_le : Real.sqrt (k : ℝ) * besselJ0 k ≤ r + C := by
      have : r * Real.cos ((k : ℝ) - φ) ≤ r * 1 := mul_le_mul_of_nonneg_left hcos_le hr.le
      linarith
    have hk_big : ((r + C) / ε) ^ 2 < (k : ℝ) := by
      have h1 : Nat.ceil (((r + C) / ε) ^ 2) + 1 ≤ K :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 : (Nat.ceil (((r + C) / ε) ^ 2) : ℝ) < (k : ℝ) := by
        exact_mod_cast (show Nat.ceil (((r + C) / ε) ^ 2) < k by omega)
      exact (Nat.le_ceil _).trans_lt h2
    have hsqrt_big : (r + C) / ε < Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (r + C) / ε)]
      exact Real.sqrt_lt_sqrt (by positivity) hk_big
    have hrC_lt : r + C < Real.sqrt (k : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hsqrt_big
      linarith
    have hmul_lt : Real.sqrt (k : ℝ) * besselJ0 k < Real.sqrt (k : ℝ) * ε := by linarith
    exact lt_of_mul_lt_mul_left hmul_lt hsqrt_pos.le

private lemma exists_besselJ0_neg_on_arith_prog (a₀ : ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ k : ℕ, besselJ0 ((a₀ + k * d : ℕ) : ℝ) < 0 := by
  obtain ⟨r, φ, C, hr, hC, hasymp⟩ := besselJ0_asymptotic
  set K : ℕ := Nat.ceil (4 * C / r) + 2
  obtain ⟨k, hk, hcos⟩ := exists_arith_prog_cos_near hd a₀ φ π K
  rw [Real.cos_pi] at hcos
  refine ⟨k, ?_⟩
  have hx_ge : (k : ℝ) ≤ ((a₀ + k * d : ℕ) : ℝ) := by
    have : k ≤ a₀ + k * d := le_trans (Nat.le_mul_of_pos_right k hd) (Nat.le_add_left _ _)
    exact_mod_cast this
  have hx1 : (1 : ℝ) ≤ ((a₀ + k * d : ℕ) : ℝ) := by
    have : 1 ≤ k := le_trans (by omega : 1 ≤ K) hk
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((a₀ + k * d : ℕ) : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have ha := (abs_le.mp (hasymp _ hx1)).2
  have hcos_lt : Real.cos (((a₀ + k * d : ℕ) : ℝ) - φ) < -(3 / 4 : ℝ) := by
    linarith [(abs_lt.mp hcos).2]
  have hx_big : 4 * C / r < ((a₀ + k * d : ℕ) : ℝ) := by
    have h2 : (Nat.ceil (4 * C / r) : ℝ) < (k : ℝ) := by
      exact_mod_cast (show Nat.ceil (4 * C / r) < k by omega)
    exact ((Nat.le_ceil _).trans_lt h2).trans_le hx_ge
  have hCx : C / ((a₀ + k * d : ℕ) : ℝ) < r / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    have := (div_lt_iff₀ hr).mp hx_big
    linarith
  have hprod_neg : Real.sqrt ((a₀ + k * d : ℕ) : ℝ) * besselJ0 ((a₀ + k * d : ℕ) : ℝ) < 0 := by
    have hrcos : r * Real.cos (((a₀ + k * d : ℕ) : ℝ) - φ) < r * -(3 / 4 : ℝ) :=
      mul_lt_mul_of_pos_left hcos_lt hr
    linarith
  by_contra hge
  push Not at hge
  have : 0 ≤ Real.sqrt ((a₀ + k * d : ℕ) : ℝ) * besselJ0 ((a₀ + k * d : ℕ) : ℝ) :=
    mul_nonneg hsqrt_pos.le hge
  linarith

private lemma a046960_pos_and_strictMono :
    ∀ n : ℕ, 0 < besselJ0 (a046960 n) ∧ a046960 n < a046960 (n + 1) := by
  have hpos : ∀ n : ℕ, 0 < besselJ0 (a046960 n) := by
    intro n
    induction n with
    | zero =>
      simp only [a046960, Nat.cast_one]
      linarith [besselJ0_one_pos]
    | succ k ih =>
      have hne : {m : ℕ | a046960 k < m ∧ 0 < besselJ0 m ∧ besselJ0 m < besselJ0 (a046960 k)}.Nonempty := by
        obtain ⟨m, hm1, hm2, hm3⟩ := exists_besselJ0_pos_lt (a046960 k) ih
        exact ⟨m, hm1, hm2, hm3⟩
      exact (Nat.sInf_mem hne).2.1
  intro n
  refine ⟨hpos n, ?_⟩
  have hne : {m : ℕ | a046960 n < m ∧ 0 < besselJ0 m ∧ besselJ0 m < besselJ0 (a046960 n)}.Nonempty := by
    obtain ⟨m, hm1, hm2, hm3⟩ := exists_besselJ0_pos_lt (a046960 n) (hpos n)
    exact ⟨m, hm1, hm2, hm3⟩
  exact (Nat.sInf_mem hne).1

end Disproof

end OMA.S_oeis_a046960

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a046960.main) := by
  intro hmain
  have hstep := OMA.S_oeis_a046960.a046960_pos_and_strictMono
  set a₀ := OMA.S_oeis_a046960.a046960 9
  set d := OMA.S_oeis_a046960.a046960 10 - OMA.S_oeis_a046960.a046960 9
  have hd : 0 < d := Nat.sub_pos_of_lt (hstep 9).2
  have hap : ∀ k : ℕ, OMA.S_oeis_a046960.a046960 (9 + k) = a₀ + k * d := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [a₀]
      | 1 =>
        have h910 : OMA.S_oeis_a046960.a046960 9 < OMA.S_oeis_a046960.a046960 10 := (hstep 9).2
        change OMA.S_oeis_a046960.a046960 10 = a₀ + 1 * d
        dsimp only [a₀, d]
        omega
      | m + 2 =>
        have hrec := hmain (9 + (m + 2)) (by omega)
        have h1 : 9 + (m + 2) - 2 = 9 + m := by omega
        have h2 : 9 + (m + 2) - 1 = 9 + (m + 1) := by omega
        rw [h1, h2] at hrec
        have ihm := ih m (by omega)
        have ihm1 := ih (m + 1) (by omega)
        rw [ihm, ihm1] at hrec
        have : (m + 2) * d = (m + 1) * d + d := by ring
        have : 2 * (a₀ + (m + 1) * d) = (a₀ + m * d) + (a₀ + (m + 2) * d) := by ring
        omega
  obtain ⟨k, hneg⟩ := OMA.S_oeis_a046960.exists_besselJ0_neg_on_arith_prog a₀ hd
  have hpos := (hstep (9 + k)).1
  rw [hap k] at hpos
  linarith

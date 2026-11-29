import OMAStatements.S_oeis_a215041
import Mathlib

namespace OMAP_oeis_a215041

open Polynomial BigOperators

private noncomputable abbrev minC := OMA.S_oeis_a215041.C
private noncomputable abbrev δ := OMA.S_oeis_a215041.δ
private noncomputable abbrev r := OMA.S_oeis_a215041.r
private noncomputable abbrev disc := OMA.S_oeis_a215041.disc
private noncomputable abbrev a := OMA.S_oeis_a215041.a

/-! ### Part 1: Primitive roots of unity indexed by `(ZMod m)ˣ` -/

private noncomputable def ζ (m k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))

private noncomputable def ζu {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) : ℂ :=
  ζ m (u : ZMod m).val

private lemma ζ_eq_pow (m k : ℕ) : ζ m k = (ζ m 1) ^ k := by
  unfold ζ
  rw [← Complex.exp_nat_mul]
  congr 1
  simp only [Nat.cast_one, mul_one]
  ring

private lemma isPrimitiveRoot_ζ1 {m : ℕ} (hm : m ≠ 0) : IsPrimitiveRoot (ζ m 1) m := by
  have h : ζ m 1 = Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) := by
    unfold ζ; simp
  rw [h]
  exact Complex.isPrimitiveRoot_exp m hm

private lemma ζ_mod (m k : ℕ) (hm : m ≠ 0) : ζ m (k % m) = ζ m k := by
  rw [ζ_eq_pow m (k % m), ζ_eq_pow m k]
  have h1 := isPrimitiveRoot_ζ1 hm
  have hpow := h1.pow_eq_one
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, hpow, one_pow, one_mul]

private lemma ζu_isPrimitiveRoot {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) :
    IsPrimitiveRoot (ζu u) m := by
  have hm : m ≠ 0 := NeZero.ne m
  unfold ζu
  rw [ζ_eq_pow]
  have hcop : Nat.Coprime (u : ZMod m).val m := ZMod.val_coe_unit_coprime u
  exact (isPrimitiveRoot_ζ1 hm).pow_of_coprime (u : ZMod m).val hcop

private lemma ζu_injective {m : ℕ} [NeZero m] : Function.Injective (@ζu m _) := by
  intro u v huv
  have hm : m ≠ 0 := NeZero.ne m
  unfold ζu at huv
  rw [ζ_eq_pow m (u : ZMod m).val, ζ_eq_pow m (v : ZMod m).val] at huv
  have h1 := isPrimitiveRoot_ζ1 hm
  have heq : (u : ZMod m).val = (v : ZMod m).val :=
    h1.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _))) huv
  ext
  exact (ZMod.val_injective m) heq

private lemma ζu_ne_zero {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) : ζu u ≠ 0 :=
  Complex.exp_ne_zero _

private lemma ζu_neg {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) : ζu (-u) = (ζu u)⁻¹ := by
  have hm : m ≠ 0 := NeZero.ne m
  have hmul : ζu u * ζu (-u) = 1 := by
    unfold ζu
    rw [ζ_eq_pow m (u : ZMod m).val, ζ_eq_pow m ((-u : (ZMod m)ˣ) : ZMod m).val,
      ← pow_add, ← ζ_eq_pow, ← ζ_mod m _ hm]
    have hval : ((u : ZMod m).val + ((-u : (ZMod m)ˣ) : ZMod m).val) % m = 0 := by
      have hcast : (((u : ZMod m).val + ((-u : (ZMod m)ˣ) : ZMod m).val : ℕ) : ZMod m) = 0 := by
        push_cast
        simp
      rwa [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at hcast
    rw [hval]
    unfold ζ
    simp
  exact eq_inv_of_mul_eq_one_right hmul

private lemma cyclotomic_eq_prod_units (m : ℕ) [NeZero m] :
    cyclotomic m ℂ = ∏ u : (ZMod m)ˣ, (X - C (ζu u)) := by
  have hm : m ≠ 0 := NeZero.ne m
  have hmon1 : (cyclotomic m ℂ).Monic := cyclotomic.monic m ℂ
  have hmon2 : (∏ u : (ZMod m)ˣ, (X - C (ζu u))).Monic :=
    monic_prod_of_monic _ _ fun u _ => monic_X_sub_C _
  have hdeg1 : (cyclotomic m ℂ).natDegree = m.totient := natDegree_cyclotomic m ℂ
  have hdeg2 : (∏ u : (ZMod m)ˣ, (X - C (ζu u))).natDegree = m.totient := by
    rw [natDegree_prod_of_monic _ _ fun u _ => monic_X_sub_C _]
    simp [ZMod.card_units_eq_totient]
  have hdvd : (∏ u : (ZMod m)ˣ, (X - C (ζu u))) ∣ cyclotomic m ℂ := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro u _ v _ huv
      exact pairwise_coprime_X_sub_C ζu_injective huv
    · intro u _
      rw [dvd_iff_isRoot]
      exact (ζu_isPrimitiveRoot u).isRoot_cyclotomic (Nat.pos_of_ne_zero hm)
  exact eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdvd (by omega)

private lemma zmod_unit_val_pos {m : ℕ} [NeZero m] (hm : 2 ≤ m) (u : (ZMod m)ˣ) :
    0 < (u : ZMod m).val := by
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  by_contra h0
  have hu0 : (u : ZMod m).val = 0 := by omega
  have : (u : ZMod m) = 0 := by
    rw [← ZMod.natCast_zmod_val (u : ZMod m), hu0]; simp
  exact u.ne_zero this

private lemma zmod_neg_unit_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (u : (ZMod m)ˣ) :
    ((-u : (ZMod m)ˣ) : ZMod m).val = m - (u : ZMod m).val := by
  have hpos := zmod_unit_val_pos hm u
  have hlt := ZMod.val_lt (u : ZMod m)
  have hcast : ((m - (u : ZMod m).val : ℕ) : ZMod m) = ((-u : (ZMod m)ˣ) : ZMod m) := by
    rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub,
      ZMod.natCast_zmod_val, Units.val_neg]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma prod_ζu_eq_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    ∏ u : (ZMod m)ˣ, ζu u = 1 := by
  have hm2 : 2 ≤ m := by omega
  have hneg_ne : ∀ u : (ZMod m)ˣ, u ≠ -u := by
    intro u heq
    have h2 : (2 : ZMod m) * (u : ZMod m) = 0 := by
      have : (u : ZMod m) + (u : ZMod m) = 0 := by
        calc (u : ZMod m) + (u : ZMod m)
            = (u : ZMod m) + ((-u : (ZMod m)ˣ) : ZMod m) := by rw [← heq]
          _ = 0 := by simp
      simpa [two_mul] using this
    have h20 : (2 : ZMod m) = 0 := by
      have := congrArg (· * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) h2
      simpa [mul_assoc] using this
    have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h20)
    have : m ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  set half : Finset (ZMod m)ˣ := Finset.univ.filter fun u => (u : ZMod m).val < m - (u : ZMod m).val
  have hdisj : Disjoint half (half.image fun u => -u) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [half, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hu1 hu2
    rcases hu2 with ⟨v, hv, rfl⟩
    have hvlt := ZMod.val_lt (v : ZMod m)
    rw [zmod_neg_unit_val hm2 v] at hu1
    omega
  have hunion : half ∪ half.image (fun u => -u) = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true, half,
      Finset.mem_filter, true_and]
    have hult := ZMod.val_lt (u : ZMod m)
    have hne : (u : ZMod m).val ≠ m - (u : ZMod m).val := by
      intro heq
      have : ((-u : (ZMod m)ˣ) : ZMod m).val = (u : ZMod m).val := by
        rw [zmod_neg_unit_val hm2 u]; omega
      exact hneg_ne u (Units.ext (ZMod.val_injective m this.symm))
    by_cases hlt : (u : ZMod m).val < m - (u : ZMod m).val
    · exact Or.inl hlt
    · right
      refine ⟨-u, ?_, neg_neg u⟩
      rw [zmod_neg_unit_val hm2 u]
      omega
  rw [← hunion, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => neg_inj.mp h),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun u _ => ?_
  rw [ζu_neg, mul_inv_cancel₀ (ζu_ne_zero u)]

/-! ### Part 2: Palindromicity of `cyclotomic m ℚ` and palindromic reduction -/

private lemma cyclotomic_palindromic {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    ∀ k ≤ m.totient, (cyclotomic m ℚ).coeff (m.totient - k) = (cyclotomic m ℚ).coeff k := by
  have heven : Even m.totient := Nat.totient_even hm
  have hfun : ∀ z : ℂ, z ≠ 0 →
      z ^ m.totient * (cyclotomic m ℂ).eval z⁻¹ = (cyclotomic m ℂ).eval z := by
    intro z hz
    rw [cyclotomic_eq_prod_units m, eval_prod, eval_prod]
    have hcard : (Finset.univ : Finset (ZMod m)ˣ).card = m.totient := ZMod.card_units_eq_totient m
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    have hterm : ∀ u : (ZMod m)ˣ,
        z * eval z⁻¹ (X - C (ζu u)) = (-ζu u) * eval z (X - C (ζu (-u))) := by
      intro u
      simp only [eval_sub, eval_X, eval_C, ζu_neg]
      have hne := ζu_ne_zero u
      field_simp
      ring
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib]
    have hprod_neg : ∏ u : (ZMod m)ˣ, (-ζu u) = 1 := by
      rw [Finset.prod_neg, hcard, heven.neg_one_pow, one_mul, prod_ζu_eq_one hm]
    rw [hprod_neg, one_mul]
    exact Fintype.prod_equiv (Equiv.neg (ZMod m)ˣ) _ _ fun _ => rfl
  set P : Polynomial ℂ := cyclotomic m ℂ
  set R : Polynomial ℂ := ∑ k ∈ Finset.range (m.totient + 1), C (P.coeff (m.totient - k)) * X ^ k
  have hRP : R = P := by
    have hzero : R - P = 0 := by
      by_contra hne
      have hinf : ∀ j : ℕ, (R - P).IsRoot ((j + 1 : ℕ) : ℂ) := by
        intro j
        have hz : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        rw [IsRoot.def, eval_sub, sub_eq_zero]
        have hR : R.eval ((j + 1 : ℕ) : ℂ) =
            ((j + 1 : ℕ) : ℂ) ^ m.totient * P.eval (((j + 1 : ℕ) : ℂ))⁻¹ := by
          simp only [R, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
          rw [P.eval_eq_sum_range' (lt_of_eq_of_lt (natDegree_cyclotomic m ℂ) (Nat.lt_succ_self _)),
            Finset.mul_sum]
          refine Finset.sum_bij (fun k _ => m.totient - k) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
          · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_range] at hk1 hk2; omega
          · intro b hb; simp only [Finset.mem_range] at hb
            exact ⟨m.totient - b, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k hk
            simp only [Finset.mem_range] at hk
            have hpow : ((j + 1 : ℕ) : ℂ) ^ m.totient * (((j + 1 : ℕ) : ℂ)⁻¹) ^ (m.totient - k) =
                ((j + 1 : ℕ) : ℂ) ^ k := by
              rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hz), ← pow_add]
              congr 1; omega
            rw [← mul_assoc, mul_comm (((j + 1 : ℕ) : ℂ) ^ m.totient), mul_assoc, hpow]
        rw [hR, hfun _ hz]
      have hcard : ((Finset.range ((R - P).natDegree + 1)).image (fun j : ℕ => ((j + 1 : ℕ) : ℂ))).card ≤
          (R - P).roots.card := by
        have hsub : ((Finset.range ((R - P).natDegree + 1)).image (fun j : ℕ => ((j + 1 : ℕ) : ℂ))).val ⊆
            (R - P).roots := by
          intro z hz
          rw [Finset.mem_val, Finset.mem_image] at hz
          rcases hz with ⟨j, _, rfl⟩
          exact (mem_roots hne).mpr (hinf j)
        have hnodup := ((Finset.range ((R - P).natDegree + 1)).image (fun j : ℕ => ((j + 1 : ℕ) : ℂ))).nodup
        exact Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr hsub)
      have hcard_eq : ((Finset.range ((R - P).natDegree + 1)).image (fun j : ℕ => ((j + 1 : ℕ) : ℂ))).card =
          (R - P).natDegree + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have : a + 1 = b + 1 := Nat.cast_injective h; omega), Finset.card_range]
      have hle := card_roots' (R - P)
      omega
    exact sub_eq_zero.mp hzero
  intro k hk
  have hmap : (cyclotomic m ℚ).map (algebraMap ℚ ℂ) = cyclotomic m ℂ := map_cyclotomic m (algebraMap ℚ ℂ)
  apply (algebraMap ℚ ℂ).injective
  have hc1 : algebraMap ℚ ℂ ((cyclotomic m ℚ).coeff (m.totient - k)) = P.coeff (m.totient - k) := by
    rw [← coeff_map, hmap]
  have hc2 : algebraMap ℚ ℂ ((cyclotomic m ℚ).coeff k) = P.coeff k := by
    rw [← coeff_map, hmap]
  rw [hc1, hc2]
  conv_rhs => rw [← hRP]
  simp only [R, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro hk'; exact absurd (Finset.mem_range.mpr (by omega)) hk'

private lemma X_sq_add_one_pow_palindromic (d : ℕ) :
    ((X ^ 2 + 1 : Polynomial ℚ) ^ d).natDegree = 2 * d ∧
    ((X ^ 2 + 1 : Polynomial ℚ) ^ d).coeff 0 = 1 ∧
    ((X ^ 2 + 1 : Polynomial ℚ) ^ d).coeff (2 * d) = 1 ∧
    ∀ k ≤ 2 * d, ((X ^ 2 + 1 : Polynomial ℚ) ^ d).coeff (2 * d - k) =
      ((X ^ 2 + 1 : Polynomial ℚ) ^ d).coeff k := by
  have hmon : (X ^ 2 + 1 : Polynomial ℚ).Monic := by
    simpa using (monic_X_pow_add (p := (1 : Polynomial ℚ)) (n := 2) (by
      rw [degree_one]; norm_cast))
  have hdeg1 : (X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · simp
  have hdeg : ((X ^ 2 + 1 : Polynomial ℚ) ^ d).natDegree = 2 * d := by
    rw [hmon.natDegree_pow, hdeg1]; ring
  have hcoeff0 : ((X ^ 2 + 1 : Polynomial ℚ) ^ d).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_pow, eval_X, eval_one]; simp
  have hcoeff2d : ((X ^ 2 + 1 : Polynomial ℚ) ^ d).coeff (2 * d) = 1 := by
    rw [← hdeg]; exact (hmon.pow d).leadingCoeff
  refine ⟨hdeg, hcoeff0, hcoeff2d, ?_⟩
  intro k hk
  have hexp : (X ^ 2 + 1 : Polynomial ℚ) ^ d =
      ∑ j ∈ Finset.range (d + 1), C (Nat.choose d j : ℚ) * X ^ (2 * j) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm, C_eq_natCast]
  rw [hexp, finsetSum_coeff, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_range] at hj1 hj2; omega
  · intro b hb; simp only [Finset.mem_range] at hb
    exact ⟨d - b, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    simp only [Finset.mem_range] at hj
    have hiff : 2 * d - k = 2 * j ↔ k = 2 * (d - j) := by omega
    by_cases h : k = 2 * (d - j)
    · rw [if_pos (hiff.mpr h), if_pos h, Nat.choose_symm (by omega)]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private lemma palindromic_decomp : ∀ (d : ℕ) (P : Polynomial ℚ),
    P.natDegree ≤ 2 * d →
    (∀ k ≤ 2 * d, P.coeff (2 * d - k) = P.coeff k) →
    ∃ Q : Polynomial ℚ, Q.natDegree ≤ d ∧
      P = ∑ j ∈ Finset.range (d + 1), C (Q.coeff j) * X ^ (d - j) * (X ^ 2 + 1) ^ j := by
  intro d
  induction d with
  | zero =>
    intro P hdeg _
    refine ⟨C (P.coeff 0), by simp, ?_⟩
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, coeff_C_zero,
      Nat.sub_zero, pow_zero, mul_one]
    exact eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
  | succ d ih =>
    intro P hdeg hpal
    set c : ℚ := P.coeff 0
    set D : Polynomial ℚ := P - C c * (X ^ 2 + 1) ^ (d + 1)
    have hX := X_sq_add_one_pow_palindromic (d + 1)
    have hD_deg : D.natDegree ≤ 2 * (d + 1) := by
      refine le_trans (natDegree_sub_le _ _) (max_le hdeg ?_)
      refine le_trans (natDegree_C_mul_le c _) ?_
      exact le_of_eq hX.1
    have hD_pal : ∀ k ≤ 2 * (d + 1), D.coeff (2 * (d + 1) - k) = D.coeff k := by
      intro k hk
      simp only [D, coeff_sub, coeff_C_mul]
      rw [hpal k hk, hX.2.2.2 k hk]
    have hD0 : D.coeff 0 = 0 := by
      simp only [D, coeff_sub, coeff_C_mul, hX.2.1, mul_one, c, sub_self]
    have hDtop : D.coeff (2 * (d + 1)) = 0 := by
      have := hD_pal 0 (Nat.zero_le _)
      simpa [hD0] using this
    set P1 : Polynomial ℚ := D.divX
    have hDP1 : D = X * P1 := by
      have h := D.X_mul_divX_add
      rw [hD0, map_zero, add_zero] at h
      exact h.symm
    have hP1_deg : P1.natDegree ≤ 2 * d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [P1, coeff_divX]
      by_cases hk2 : k + 1 = 2 * (d + 1)
      · rw [hk2]; exact hDtop
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hP1_pal : ∀ k ≤ 2 * d, P1.coeff (2 * d - k) = P1.coeff k := by
      intro k hk
      simp only [P1, coeff_divX]
      have h1 : 2 * d - k + 1 = 2 * (d + 1) - (k + 1) := by omega
      rw [h1]
      exact hD_pal (k + 1) (by omega)
    obtain ⟨Q1, hQ1_deg, hP1_eq⟩ := ih P1 hP1_deg hP1_pal
    set Q : Polynomial ℚ := Q1 + C c * X ^ (d + 1)
    have hQ_deg : Q.natDegree ≤ d + 1 := by
      refine le_trans (natDegree_add_le _ _) (max_le (le_trans hQ1_deg (Nat.le_succ d)) ?_)
      exact le_trans (natDegree_C_mul_le c _) (natDegree_X_pow_le (d + 1))
    refine ⟨Q, hQ_deg, ?_⟩
    have hQ_coeff_lt : ∀ j ≤ d, Q.coeff j = Q1.coeff j := by
      intro j hj
      simp only [Q, coeff_add, coeff_C_mul_X_pow, if_neg (by omega : j ≠ d + 1), add_zero]
    have hQ_coeff_top : Q.coeff (d + 1) = c := by
      simp only [Q, coeff_add, coeff_C_mul_X_pow]
      rw [coeff_eq_zero_of_natDegree_lt (by omega : Q1.natDegree < d + 1)]
      simp
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hQ_coeff_top]
    have hsum_eq : ∑ j ∈ Finset.range (d + 1), C (Q.coeff j) * X ^ (d + 1 - j) * (X ^ 2 + 1) ^ j =
        X * P1 := by
      rw [hP1_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [hQ_coeff_lt j (by omega)]
      have hpow : (X : Polynomial ℚ) ^ (d + 1 - j) = X * X ^ (d - j) := by
        have : d + 1 - j = (d - j) + 1 := by omega
        rw [this, pow_succ']
      rw [hpow]; ring
    rw [hsum_eq, ← hDP1]
    simp [D]

/-! ### Part 3: Identifying `δ n`, `minC n`, and the roots of `minC n` -/

private lemma cos_root_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ((2 * Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ) =
      ζ (2 * n) k + (ζ (2 * n) k)⁻¹ := by
  unfold ζ
  rw [← Complex.exp_neg]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((2 * n : ℕ) : ℂ) =
      ((k : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I := by
    push_cast
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [harg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring

private lemma minC_eq_minpoly_complex {n : ℕ} (hn : 2 ≤ n) :
    minC n = minpoly ℚ (ζ (2 * n) 1 + (ζ (2 * n) 1)⁻¹) := by
  change OMA.S_oeis_a215041.C n = _
  unfold OMA.S_oeis_a215041.C
  have h := minpoly.algebraMap_eq (A := ℚ) (B := ℝ) (B' := ℂ) Complex.ofReal_injective
    (2 * Real.cos (Real.pi / (n : ℝ)))
  have harg : algebraMap ℝ ℂ (2 * Real.cos (Real.pi / (n : ℝ))) =
      ζ (2 * n) 1 + (ζ (2 * n) 1)⁻¹ := by
    have := cos_root_eq hn 1
    simpa using this
  rw [← harg]
  exact h.symm

private lemma isIntegral_cos_root {n : ℕ} (hn : 2 ≤ n) :
    IsIntegral ℚ (ζ (2 * n) 1 + (ζ (2 * n) 1)⁻¹) := by
  have h1 : IsPrimitiveRoot (ζ (2 * n) 1) (2 * n) := isPrimitiveRoot_ζ1 (by omega)
  exact ((h1.isIntegral (by omega)).add (h1.inv.isIntegral (by omega))).tower_top

private lemma delta_and_cyclotomic_eq {n : ℕ} (hn : 2 ≤ n) :
    δ n = (2 * n).totient / 2 ∧
    cyclotomic (2 * n) ℚ =
      ∑ j ∈ Finset.range (δ n + 1),
        C ((minC n).coeff j) * X ^ (δ n - j) * (X ^ 2 + 1) ^ j := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have h2n3 : 3 ≤ 2 * n := by omega
  have heven : Even (2 * n).totient := Nat.totient_even h2n3
  set d : ℕ := (2 * n).totient / 2
  have h2d : 2 * d = (2 * n).totient := by
    rcases heven with ⟨k, hk⟩
    omega
  have hζ1 : IsPrimitiveRoot (ζ (2 * n) 1) (2 * n) := isPrimitiveRoot_ζ1 (by omega)
  have hminζ : minpoly ℚ (ζ (2 * n) 1) = cyclotomic (2 * n) ℚ :=
    (cyclotomic_eq_minpoly_rat hζ1 (by omega)).symm
  have hCint : IsIntegral ℚ (ζ (2 * n) 1 + (ζ (2 * n) 1)⁻¹) := isIntegral_cos_root hn
  have hCmon : (minC n).Monic := by
    rw [minC_eq_minpoly_complex hn]; exact minpoly.monic hCint
  -- Step 1: Lower bound d ≤ δ n via R
  set R : Polynomial ℚ :=
    ∑ j ∈ Finset.range (δ n + 1), C ((minC n).coeff j) * X ^ (δ n - j) * (X ^ 2 + 1) ^ j
  have hR_eval : ∀ z : ℂ, z ≠ 0 →
      aeval z R = z ^ δ n * aeval (z + z⁻¹) (minC n) := by
    intro z hz
    simp only [R, map_sum, map_mul, map_pow, map_add, map_one, aeval_C, aeval_X]
    rw [aeval_eq_sum_range' (lt_of_eq_of_lt rfl (Nat.lt_succ_self (δ n))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hpow : z ^ (δ n - j) * (z ^ 2 + 1) ^ j = z ^ δ n * (z + z⁻¹) ^ j := by
      have hz2 : z ^ 2 + 1 = z * (z + z⁻¹) := by field_simp
      rw [hz2, mul_pow, ← mul_assoc, ← pow_add]
      congr 2; omega
    simp only [Algebra.smul_def]
    calc
      (algebraMap ℚ ℂ) ((minC n).coeff j) * z ^ (δ n - j) * (z ^ 2 + 1) ^ j
        = (algebraMap ℚ ℂ) ((minC n).coeff j) * (z ^ (δ n - j) * (z ^ 2 + 1) ^ j) := by ring
      _ = (algebraMap ℚ ℂ) ((minC n).coeff j) * (z ^ δ n * (z + z⁻¹) ^ j) := by rw [hpow]
      _ = z ^ δ n * ((algebraMap ℚ ℂ) ((minC n).coeff j) * (z + z⁻¹) ^ j) := by ring
  have hR_root : aeval (ζ (2 * n) 1) R = 0 := by
    rw [hR_eval (ζ (2 * n) 1) (Complex.exp_ne_zero _), minC_eq_minpoly_complex hn,
      minpoly.aeval, mul_zero]
  have hdvdR : cyclotomic (2 * n) ℚ ∣ R := by
    rw [← hminζ]; exact minpoly.dvd ℚ (ζ (2 * n) 1) hR_root
  have hR_mon_deg : R.Monic ∧ R.natDegree = 2 * δ n := by
    rw [show R = (∑ j ∈ Finset.range (δ n), C ((minC n).coeff j) * X ^ (δ n - j) * (X ^ 2 + 1) ^ j) +
        (X ^ 2 + 1) ^ δ n by
      simp only [R, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      have hlc : (minC n).coeff (δ n) = 1 := hCmon.leadingCoeff
      rw [hlc, map_one, one_mul]]
    have htop_mon : ((X ^ 2 + 1 : Polynomial ℚ) ^ δ n).Monic := by
      have h1 : (X ^ 2 + 1 : Polynomial ℚ).Monic := by
        simpa using (monic_X_pow_add (p := (1 : Polynomial ℚ)) (n := 2) (by
          rw [degree_one]; norm_cast))
      exact h1.pow (δ n)
    have htop_deg : ((X ^ 2 + 1 : Polynomial ℚ) ^ δ n).natDegree = 2 * δ n :=
      (X_sq_add_one_pow_palindromic (δ n)).1
    have hlt : (∑ j ∈ Finset.range (δ n),
        C ((minC n).coeff j) * X ^ (δ n - j) * (X ^ 2 + 1) ^ j).degree <
        ((X ^ 2 + 1 : Polynomial ℚ) ^ δ n).degree := by
      rw [degree_eq_natDegree htop_mon.ne_zero, htop_deg]
      refine (degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro j hj
      rw [Finset.mem_range] at hj
      refine (degree_mul_le _ _).trans_lt ?_
      refine (add_le_add (degree_mul_le _ _) le_rfl).trans_lt ?_
      refine (add_le_add (add_le_add degree_C_le (degree_X_pow_le (δ n - j)))
        (le_trans degree_le_natDegree (by rw [(X_sq_add_one_pow_palindromic j).1]))).trans_lt ?_
      norm_cast
      omega
    exact ⟨htop_mon.add_of_right hlt, by
      rw [natDegree_add_eq_right_of_degree_lt hlt, htop_deg]⟩
  have hd_le : d ≤ δ n := by
    have hle := natDegree_le_of_dvd hdvdR hR_mon_deg.1.ne_zero
    rw [natDegree_cyclotomic, hR_mon_deg.2] at hle
    omega
  -- Step 2: Upper bound δ n ≤ d via palindromic_decomp
  have hpal : ∀ k ≤ 2 * d, (cyclotomic (2 * n) ℚ).coeff (2 * d - k) = (cyclotomic (2 * n) ℚ).coeff k := by
    intro k hk
    rw [h2d]
    exact cyclotomic_palindromic h2n3 k (by omega)
  have hdeg_cyc : (cyclotomic (2 * n) ℚ).natDegree ≤ 2 * d := by
    rw [natDegree_cyclotomic, h2d]
  obtain ⟨Q, hQ_deg, hQ_eq⟩ := palindromic_decomp d (cyclotomic (2 * n) ℚ) hdeg_cyc hpal
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hcyc0 : cyclotomic (2 * n) ℚ = 0 := by
      rw [hQ_eq]; simp [h0]
    exact (cyclotomic.monic (2 * n) ℚ).ne_zero hcyc0
  have hQ_root : aeval (ζ (2 * n) 1 + (ζ (2 * n) 1)⁻¹) Q = 0 := by
    have hcyc_root : aeval (ζ (2 * n) 1) (cyclotomic (2 * n) ℚ) = 0 := by
      rw [← hminζ]; exact minpoly.aeval ℚ (ζ (2 * n) 1)
    have hQ_eval : aeval (ζ (2 * n) 1) (cyclotomic (2 * n) ℚ) =
        (ζ (2 * n) 1) ^ d * aeval (ζ (2 * n) 1 + (ζ (2 * n) 1)⁻¹) Q := by
      conv_lhs => rw [hQ_eq]
      simp only [map_sum, map_mul, map_pow, map_add, map_one, aeval_C, aeval_X]
      rw [aeval_eq_sum_range' (lt_of_le_of_lt hQ_deg (Nat.lt_succ_self d)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hz : ζ (2 * n) 1 ≠ 0 := Complex.exp_ne_zero _
      have hpow : (ζ (2 * n) 1) ^ (d - j) * ((ζ (2 * n) 1) ^ 2 + 1) ^ j =
          (ζ (2 * n) 1) ^ d * (ζ (2 * n) 1 + (ζ (2 * n) 1)⁻¹) ^ j := by
        have hz2 : (ζ (2 * n) 1) ^ 2 + 1 = ζ (2 * n) 1 * (ζ (2 * n) 1 + (ζ (2 * n) 1)⁻¹) := by
          field_simp
        rw [hz2, mul_pow, ← mul_assoc, ← pow_add]
        congr 2; omega
      simp only [Algebra.smul_def]
      calc
        (algebraMap ℚ ℂ) (Q.coeff j) * (ζ (2 * n) 1) ^ (d - j) * ((ζ (2 * n) 1) ^ 2 + 1) ^ j
          = (algebraMap ℚ ℂ) (Q.coeff j) * ((ζ (2 * n) 1) ^ (d - j) * ((ζ (2 * n) 1) ^ 2 + 1) ^ j) := by ring
        _ = (algebraMap ℚ ℂ) (Q.coeff j) * ((ζ (2 * n) 1) ^ d * (ζ (2 * n) 1 + (ζ (2 * n) 1)⁻¹) ^ j) := by rw [hpow]
        _ = (ζ (2 * n) 1) ^ d * ((algebraMap ℚ ℂ) (Q.coeff j) * (ζ (2 * n) 1 + (ζ (2 * n) 1)⁻¹) ^ j) := by ring
    rw [hQ_eval] at hcyc_root
    exact (mul_eq_zero.mp hcyc_root).resolve_left (pow_ne_zero d (Complex.exp_ne_zero _))
  have hC_dvd_Q : minC n ∣ Q := by
    rw [minC_eq_minpoly_complex hn]
    exact minpoly.dvd ℚ _ hQ_root
  have hδ_le : δ n ≤ d := le_trans (natDegree_le_of_dvd hC_dvd_Q hQ_ne) hQ_deg
  have hδ_eq : δ n = d := le_antisymm hδ_le hd_le
  have hR_eq : cyclotomic (2 * n) ℚ = R :=
    (eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic (2 * n) ℚ) hR_mon_deg.1 hdvdR
      (by rw [natDegree_cyclotomic, hR_mon_deg.2, hδ_eq, h2d])).symm
  exact ⟨hδ_eq, hR_eq⟩

private lemma cyclotomic_eval_eq_C_eval {n : ℕ} (hn : 2 ≤ n) (z : ℂ) (hz : z ≠ 0) :
    (cyclotomic (2 * n) ℂ).eval z =
      z ^ δ n * ((minC n).map (algebraMap ℚ ℂ)).eval (z + z⁻¹) := by
  have hR := (delta_and_cyclotomic_eq hn).2
  have hmap : cyclotomic (2 * n) ℂ = (cyclotomic (2 * n) ℚ).map (algebraMap ℚ ℂ) :=
    (map_cyclotomic (2 * n) (algebraMap ℚ ℂ)).symm
  rw [hmap, hR, eval_map, ← aeval_def]
  simp only [map_sum, map_mul, map_pow, map_add, map_one, aeval_C, aeval_X]
  rw [eval_map, ← aeval_def, aeval_eq_sum_range' (Nat.lt_succ_self (δ n)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hpow : z ^ (δ n - j) * (z ^ 2 + 1) ^ j = z ^ δ n * (z + z⁻¹) ^ j := by
    have hz2 : z ^ 2 + 1 = z * (z + z⁻¹) := by field_simp
    rw [hz2, mul_pow, ← mul_assoc, ← pow_add]
    congr 2; omega
  simp only [Algebra.smul_def]
  calc
    (algebraMap ℚ ℂ) ((minC n).coeff j) * z ^ (δ n - j) * (z ^ 2 + 1) ^ j
      = (algebraMap ℚ ℂ) ((minC n).coeff j) * (z ^ (δ n - j) * (z ^ 2 + 1) ^ j) := by ring
    _ = (algebraMap ℚ ℂ) ((minC n).coeff j) * (z ^ δ n * (z + z⁻¹) ^ j) := by rw [hpow]
    _ = z ^ δ n * ((algebraMap ℚ ℂ) ((minC n).coeff j) * (z + z⁻¹) ^ j) := by ring

/-! ### Part 4: Identifying the roots `r n` and relating `disc n` to `C'` -/

private def Spos (n : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 n).filter fun k => Nat.Coprime k (2 * n)

private noncomputable def xreal (n k : ℕ) : ℝ :=
  2 * Real.cos ((k : ℝ) * Real.pi / (n : ℝ))

private lemma Spos_card {n : ℕ} (hn : 2 ≤ n) : (Spos n).card = δ n := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hδ := (delta_and_cyclotomic_eq hn).1
  rw [hδ]
  set Sneg : Finset ℕ := (Spos n).image fun k => 2 * n - k
  have hdisj : Disjoint (Spos n) Sneg := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image] at hk1 hk2
    rcases hk2 with ⟨j, ⟨⟨_, hj⟩, _⟩, rfl⟩
    omega
  have hunion : Spos n ∪ Sneg = (Finset.range (2 * n)).filter fun k => Nat.Coprime k (2 * n) := by
    ext k
    simp only [Finset.mem_union, Spos, Sneg, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro (⟨⟨_, hk⟩, hcop⟩ | ⟨j, ⟨⟨hj0, hjn⟩, hcop⟩, rfl⟩)
      · exact ⟨by omega, hcop⟩
      · refine ⟨by omega, ?_⟩
        exact (Nat.coprime_self_sub_left (by omega : j ≤ 2 * n)).mpr hcop
    · rintro ⟨hk, hcop⟩
      have hk0 : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        subst this
        simp only [Nat.coprime_zero_left] at hcop
        omega
      have hkn : k ≠ n := by
        intro heq
        rw [heq] at hcop
        have hd : n ∣ Nat.gcd n (2 * n) := Nat.dvd_gcd dvd_rfl (dvd_mul_left n 2)
        rw [hcop.gcd_eq_one] at hd
        have := Nat.le_of_dvd one_pos hd; omega
      by_cases hlt : k < n
      · exact Or.inl ⟨⟨hk0, hlt⟩, hcop⟩
      · right
        refine ⟨2 * n - k, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        exact (Nat.coprime_self_sub_left (by omega : k ≤ 2 * n)).mpr hcop
  have hcard_tot : ((Finset.range (2 * n)).filter fun k => Nat.Coprime k (2 * n)).card =
      (2 * n).totient := by
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun k _ => k) (fun k hk => ?_) (fun _ _ _ _ h => h) (fun k hk => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact ⟨hk.1, hk.2.symm⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact ⟨k, ⟨hk.1, hk.2.symm⟩, rfl⟩
  have hcard_neg : Sneg.card = (Spos n).card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    simp only [Spos, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_coe] at ha hb
    omega
  have h2 : (Spos n).card + (Spos n).card = (2 * n).totient := by
    rw [← hcard_tot, ← hunion, Finset.card_union_of_disjoint hdisj, hcard_neg]
  omega

private lemma xreal_injOn {n : ℕ} (hn : 2 ≤ n) : Set.InjOn (xreal n) (Spos n) := by
  intro a ha b hb hab
  simp only [Spos, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at ha hb
  have hcos : Real.cos ((a : ℝ) * Real.pi / (n : ℝ)) = Real.cos ((b : ℝ) * Real.pi / (n : ℝ)) := by
    unfold xreal at hab; linarith
  have ha_mem : (a : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    have : (a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt ha.1.2)
    nlinarith [Real.pi_pos]
  have hb_mem : (b : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    have : (b : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt hb.1.2)
    nlinarith [Real.pi_pos]
  have heq := Real.strictAntiOn_cos.injOn ha_mem hb_mem hcos
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hab' : (a : ℝ) = (b : ℝ) := by
    have := congrArg (· * (n : ℝ) / Real.pi) heq
    field_simp at this
    linarith
  exact Nat.cast_injective hab'

private lemma C_map_eq_prod {n : ℕ} (hn : 2 ≤ n) :
    (minC n).map (algebraMap ℚ ℂ) = ∏ k ∈ Spos n, (X - C ((xreal n k : ℂ))) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hCint : IsIntegral ℚ (ζ (2 * n) 1 + (ζ (2 * n) 1)⁻¹) := isIntegral_cos_root hn
  have hCmon : (minC n).Monic := by
    rw [minC_eq_minpoly_complex hn]; exact minpoly.monic hCint
  have hmon1 : ((minC n).map (algebraMap ℚ ℂ)).Monic := hCmon.map _
  have hmon2 : (∏ k ∈ Spos n, (X - C ((xreal n k : ℂ)))).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdeg1 : ((minC n).map (algebraMap ℚ ℂ)).natDegree = δ n := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]; rfl
  have hdeg2 : (∏ k ∈ Spos n, (X - C ((xreal n k : ℂ)))).natDegree = δ n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [Spos_card hn]
  have hdvd : (∏ k ∈ Spos n, (X - C ((xreal n k : ℂ)))) ∣ (minC n).map (algebraMap ℚ ℂ) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      refine isCoprime_X_sub_C_of_isUnit_sub ?_
      rw [isUnit_iff_ne_zero, sub_ne_zero]
      intro heq
      exact hab (xreal_injOn hn ha hb (Complex.ofReal_injective heq))
    · intro k hk
      rw [dvd_iff_isRoot, IsRoot.def, show (xreal n k : ℂ) = ζ (2 * n) k + (ζ (2 * n) k)⁻¹ from cos_root_eq hn k]
      have hprim : IsPrimitiveRoot (ζ (2 * n) k) (2 * n) := by
        rw [ζ_eq_pow]
        simp only [Spos, Finset.mem_filter] at hk
        exact (isPrimitiveRoot_ζ1 (by omega)).pow_of_coprime k hk.2
      have hcyc0 : (cyclotomic (2 * n) ℂ).eval (ζ (2 * n) k) = 0 :=
        hprim.isRoot_cyclotomic (by omega)
      rw [cyclotomic_eval_eq_C_eval hn (ζ (2 * n) k) (Complex.exp_ne_zero _)] at hcyc0
      exact (mul_eq_zero.mp hcyc0).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
  exact eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdvd (by omega)

private lemma disc_pos_and_sq_eq {n : ℕ} (hn : 2 ≤ n) :
    (∃ D : ℝ, 0 < D ∧ disc n = (D : ℂ)) ∧
    (disc n) ^ 2 =
      (∏ k ∈ Spos n, (derivative ((minC n).map (algebraMap ℚ ℂ))).eval (xreal n k : ℂ)) ^ 2 := by
  have hmap := C_map_eq_prod hn
  have hroots : (minC n).aroots ℂ = (Spos n).val.map (fun k => (xreal n k : ℂ)) := by
    change ((minC n).map (algebraMap ℚ ℂ)).roots = _
    rw [hmap, roots_prod (fun k => X - C ((xreal n k : ℂ))) (Spos n)
      (Finset.prod_ne_zero_iff.mpr fun k _ => X_sub_C_ne_zero _)]
    simp [roots_X_sub_C]
  have hnodup : ((minC n).aroots ℂ).Nodup := by
    rw [hroots]
    exact (Spos n).nodup.map_on fun a ha b hb h =>
      xreal_injOn hn ha hb (Complex.ofReal_injective h)
  have hlen : ((minC n).aroots ℂ).toList.length = δ n := by
    rw [Multiset.length_toList, hroots, Multiset.card_map]
    exact Spos_card hn
  have hr_eq : ∀ i : Fin (δ n), r n i = ((minC n).aroots ℂ).toList.get ⟨i.val, by omega⟩ := by
    intro i
    change ((minC n).aroots ℂ).toList.getD i.val 0 = _
    rw [List.getD_eq_getElem _ _ (by omega)]
    rfl
  have hr_inj : Function.Injective (r n) := by
    intro i j hij
    rw [hr_eq i, hr_eq j] at hij
    have hnd : ((minC n).aroots ℂ).toList.Nodup :=
      Multiset.coe_nodup.mp (by rwa [Multiset.coe_toList])
    have hval := (List.nodup_iff_injective_get.mp hnd) hij
    exact Fin.ext (by simpa using congrArg Fin.val hval)
  have hr_mem : ∀ i : Fin (δ n), ∃ k ∈ Spos n, r n i = (xreal n k : ℂ) := by
    intro i
    have hmem : r n i ∈ ((minC n).aroots ℂ).toList := by
      rw [hr_eq i]; exact List.get_mem _ _
    rw [Multiset.mem_toList, hroots, Multiset.mem_map] at hmem
    rcases hmem with ⟨k, hk, hEq⟩
    exact ⟨k, hk, hEq.symm⟩
  have hr_real : ∃ v : Fin (δ n) → ℝ, Function.Injective v ∧ ∀ i, r n i = (v i : ℂ) := by
    choose k hk hkeq using hr_mem
    refine ⟨fun i => xreal n (k i), ?_, hkeq⟩
    intro i j hij
    apply hr_inj
    rw [hkeq i, hkeq j]
    exact congrArg Complex.ofReal hij
  rcases hr_real with ⟨v, hv_inj, hv_eq⟩
  have hdisc_pos : ∃ D : ℝ, 0 < D ∧ disc n = (D : ℂ) := by
    have hvdet : (Matrix.vandermonde (r n)).det = ((Matrix.vandermonde v).det : ℂ) := by
      rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
      push_cast
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      rw [hv_eq i, hv_eq j]
    have hvne : (Matrix.vandermonde v).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
    refine ⟨(Matrix.vandermonde v).det ^ 2, sq_pos_of_ne_zero hvne, ?_⟩
    change (Matrix.vandermonde (r n)).det ^ 2 = _
    rw [hvdet]
    push_cast
    rfl
  -- Multiset equality between Fin (δ n) mapped by r n and Spos n mapped by xreal
  have heq_ms : (Finset.univ : Finset (Fin (δ n))).val.map (r n) =
      (Spos n).val.map (fun k => (xreal n k : ℂ)) := by
    rw [← hroots]
    have hto : (((minC n).aroots ℂ).toList : Multiset ℂ) = (minC n).aroots ℂ := Multiset.coe_toList _
    rw [← hto]
    have hlist : List.ofFn (r n) = ((minC n).aroots ℂ).toList := by
      apply List.ext_get (by simp [hlen])
      intro i h1 h2
      have hget := hr_eq ⟨i, by omega⟩
      simpa using hget
    rw [← hlist]
    exact Fin.univ_val_map (r n)
  have hC_prod_fin : (minC n).map (algebraMap ℚ ℂ) = ∏ j : Fin (δ n), (X - C (r n j)) := by
    rw [hmap]
    have h1 : ∏ k ∈ Spos n, (X - C ((xreal n k : ℂ))) =
        (((Spos n).val.map (fun k => (xreal n k : ℂ))).map fun a => X - C a).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have h2 : ∏ j : Fin (δ n), (X - C (r n j)) =
        (((Finset.univ : Finset (Fin (δ n))).val.map (r n)).map fun a => X - C a).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [h1, h2, heq_ms]
  have hderiv_at : ∀ i : Fin (δ n),
      (derivative ((minC n).map (algebraMap ℚ ℂ))).eval (r n i) =
        ∏ j ∈ Finset.univ.erase i, (r n i - r n j) := by
    intro i
    rw [hC_prod_fin, derivative_prod_finset, eval_finsetSum]
    rw [Finset.sum_eq_single i]
    · simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod,
        eval_sub, eval_X, eval_C]
    · intro j _ hji
      rw [eval_mul, eval_prod]
      have h0 : ∏ x ∈ Finset.univ.erase j, eval (r n i) (X - C (r n x)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) ?_
        simp
      rw [h0, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hprod_deriv : ∏ i : Fin (δ n), (derivative ((minC n).map (algebraMap ℚ ℂ))).eval (r n i) =
      ∏ i : Fin (δ n), ∏ j ∈ Finset.univ.erase i, (r n i - r n j) :=
    Finset.prod_congr rfl fun i _ => hderiv_at i
  have hprod_eq_Spos : ∏ k ∈ Spos n, (derivative ((minC n).map (algebraMap ℚ ℂ))).eval (xreal n k : ℂ) =
      ∏ i : Fin (δ n), (derivative ((minC n).map (algebraMap ℚ ℂ))).eval (r n i) := by
    set g : ℂ → ℂ := fun z => (derivative ((minC n).map (algebraMap ℚ ℂ))).eval z
    have h1 : ∏ k ∈ Spos n, g (xreal n k : ℂ) =
        (((Spos n).val.map (fun k => (xreal n k : ℂ))).map g).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have h2 : ∏ i : Fin (δ n), g (r n i) =
        (((Finset.univ : Finset (Fin (δ n))).val.map (r n)).map g).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [h1, h2, heq_ms]
  have hsq : (disc n) ^ 2 =
      (∏ i : Fin (δ n), ∏ j ∈ Finset.univ.erase i, (r n i - r n j)) ^ 2 := by
    change ((Matrix.vandermonde (r n)).det ^ 2) ^ 2 = _
    rw [Matrix.det_vandermonde]
    set P1 : ℂ := ∏ i : Fin (δ n), ∏ j ∈ Finset.Ioi i, (r n j - r n i)
    set P2 : ℂ := ∏ i : Fin (δ n), ∏ j ∈ Finset.Iio i, (r n i - r n j)
    have hP12 : P1 = P2 := by
      simp only [P1, P2]
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio, true_and] at hp ⊢
        exact hp
      · intro p1 _ p2 _ h
        cases p1; cases p2; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Sigma.ext h.2 (heq_of_eq h.1)
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hq
        exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
      · intro _ _; rfl
    have hsplit : ∀ i : Fin (δ n),
        ∏ j ∈ Finset.univ.erase i, (r n i - r n j) =
          (∏ j ∈ Finset.Iio i, (r n i - r n j)) * ∏ j ∈ Finset.Ioi i, (r n i - r n j) := by
      intro i
      have hu : Finset.Iio i ∪ Finset.Ioi i = Finset.univ.erase i := by
        ext j
        simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
          Finset.mem_univ, and_true, ne_iff_lt_or_gt]
      have hd : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Iio, Finset.mem_Ioi] at hj1 hj2
        exact lt_asymm hj1 hj2
      rw [← hu, Finset.prod_union hd]
    have hprod_all : (∏ i : Fin (δ n), ∏ j ∈ Finset.univ.erase i, (r n i - r n j)) ^ 2 =
        (P1 ^ 2) ^ 2 := by
      simp_rw [hsplit]
      rw [Finset.prod_mul_distrib]
      have hneg_sq : (∏ i : Fin (δ n), ∏ j ∈ Finset.Ioi i, (r n i - r n j)) ^ 2 = P1 ^ 2 := by
        have hflip : ∀ i : Fin (δ n),
            ∏ j ∈ Finset.Ioi i, (r n i - r n j) =
              (-1 : ℂ) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (r n j - r n i) := by
          intro i
          rw [← Finset.prod_neg]
          refine Finset.prod_congr rfl fun j _ => by ring
        simp_rw [hflip]
        rw [Finset.prod_mul_distrib, mul_pow, ← Finset.prod_pow]
        have h1 : ∏ i : Fin (δ n), ((-1 : ℂ) ^ (Finset.Ioi i).card) ^ 2 = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        rw [h1, one_mul]
      rw [mul_pow, hneg_sq]
      change P2 ^ 2 * P1 ^ 2 = (P1 ^ 2) ^ 2
      rw [← hP12]
      ring
    exact hprod_all.symm
  exact ⟨hdisc_pos, by rw [hprod_eq_Spos, hprod_deriv, hsq]⟩

/-! ### Part 5: Differentiating `Φ_{2n}(z) = z^δ C_n(z + z⁻¹)` -/

private lemma prod_deriv_cyclotomic_eq_disc_sq {n : ℕ} [NeZero (2 * n)] (hn : 2 ≤ n) :
    ∏ u : (ZMod (2 * n))ˣ, (derivative (cyclotomic (2 * n) ℂ)).eval (ζu u) =
      (cyclotomic (2 * n) ℂ).eval 1 * (cyclotomic (2 * n) ℂ).eval (-1) * (disc n) ^ 2 := by
  have h2n3 : 3 ≤ 2 * n := by omega
  have h2n2 : 2 ≤ 2 * n := by omega
  have hδpos : 1 ≤ δ n := by
    rw [(delta_and_cyclotomic_eq hn).1]
    have htot := Nat.totient_pos.mpr (by omega : 0 < 2 * n)
    have hev := Nat.totient_even h2n3
    rcases hev with ⟨k, hk⟩
    omega
  have hderiv_at : ∀ u : (ZMod (2 * n))ˣ,
      (derivative (cyclotomic (2 * n) ℂ)).eval (ζu u) =
        (ζu u) ^ (δ n - 1) * (ζu u - (ζu u)⁻¹) *
          (derivative ((minC n).map (algebraMap ℚ ℂ))).eval (ζu u + (ζu u)⁻¹) := by
    intro u
    set z0 : ℂ := ζu u
    have hz0 : z0 ≠ 0 := ζu_ne_zero u
    set P : Polynomial ℂ := cyclotomic (2 * n) ℂ
    set Q : Polynomial ℂ := (minC n).map (algebraMap ℚ ℂ)
    have hQ0 : Q.eval (z0 + z0⁻¹) = 0 := by
      have hP0 : P.eval z0 = 0 := (ζu_isPrimitiveRoot u).isRoot_cyclotomic (by omega)
      rw [cyclotomic_eval_eq_C_eval hn z0 hz0] at hP0
      exact (mul_eq_zero.mp hP0).resolve_left (pow_ne_zero _ hz0)
    have hd1 : HasDerivAt (fun z : ℂ => P.eval z) ((derivative P).eval z0) z0 :=
      (P.hasStrictDerivAt z0).hasDerivAt
    have hd_inv : HasDerivAt (fun z : ℂ => z + z⁻¹) (1 - (z0 ^ 2)⁻¹) z0 := by
      have h := (hasDerivAt_id z0).add (hasDerivAt_inv hz0)
      simpa [Pi.add_def, sub_eq_add_neg] using h
    have hd_Q : HasDerivAt (fun z : ℂ => Q.eval (z + z⁻¹))
        ((derivative Q).eval (z0 + z0⁻¹) * (1 - (z0 ^ 2)⁻¹)) z0 := by
      have hc := ((Q.hasStrictDerivAt (z0 + z0⁻¹)).hasDerivAt).comp z0 hd_inv
      simpa [Function.comp_def] using hc
    have hd_prod : HasDerivAt (fun z : ℂ => z ^ δ n * Q.eval (z + z⁻¹))
        (((δ n : ℂ) * z0 ^ (δ n - 1)) * Q.eval (z0 + z0⁻¹) +
          z0 ^ δ n * ((derivative Q).eval (z0 + z0⁻¹) * (1 - (z0 ^ 2)⁻¹))) z0 :=
      (hasDerivAt_pow (δ n) z0).mul hd_Q
    have hfeq : (fun z : ℂ => P.eval z) =ᶠ[nhds z0] (fun z : ℂ => z ^ δ n * Q.eval (z + z⁻¹)) := by
      filter_upwards [eventually_ne_nhds hz0] with z hz
      exact cyclotomic_eval_eq_C_eval hn z hz
    have heq := (hd1.congr_of_eventuallyEq hfeq.symm).unique hd_prod
    rw [hQ0, mul_zero, zero_add] at heq
    rw [heq]
    have hpow : z0 ^ δ n = z0 ^ (δ n - 1) * z0 := by
      conv_lhs => rw [show δ n = (δ n - 1) + 1 by omega]
      rw [pow_succ]
    rw [hpow]
    field_simp
  have hpair : ∀ k ∈ Spos n, ∃ u : (ZMod (2 * n))ˣ, (u : ZMod (2 * n)).val = k := by
    intro k hk
    simp only [Spos, Finset.mem_filter, Finset.mem_Ioo] at hk
    refine ⟨ZMod.unitOfCoprime k hk.2, ?_⟩
    simp [ZMod.unitOfCoprime, ZMod.val_natCast_of_lt (by omega : k < 2 * n)]
  set Upos : Finset (ZMod (2 * n))ˣ := Finset.univ.filter fun u => (u : ZMod (2 * n)).val < n
  have hdisj : Disjoint Upos (Upos.image fun u => -u) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Upos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hu1 hu2
    rcases hu2 with ⟨v, hv, rfl⟩
    rw [zmod_neg_unit_val h2n2 v] at hu1
    omega
  have hunion : Upos ∪ Upos.image (fun u => -u) = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true, Upos,
      Finset.mem_filter, true_and]
    have hne : (u : ZMod (2 * n)).val ≠ n := by
      intro heq
      have hcop := ZMod.val_coe_unit_coprime u
      rw [heq] at hcop
      have hd : n ∣ Nat.gcd n (2 * n) := Nat.dvd_gcd dvd_rfl (dvd_mul_left n 2)
      rw [hcop.gcd_eq_one] at hd
      have := Nat.le_of_dvd one_pos hd; omega
    by_cases hlt : (u : ZMod (2 * n)).val < n
    · exact Or.inl hlt
    · right
      refine ⟨-u, ?_, neg_neg u⟩
      rw [zmod_neg_unit_val h2n2 u]
      have hlt2n := ZMod.val_lt (u : ZMod (2 * n))
      omega
  have hprod_split :
      ∏ u : (ZMod (2 * n))ˣ, (derivative (cyclotomic (2 * n) ℂ)).eval (ζu u) =
      (∏ u ∈ Upos, (-(ζu u - (ζu u)⁻¹) ^ 2)) *
        (∏ u ∈ Upos, (derivative ((minC n).map (algebraMap ℚ ℂ))).eval (ζu u + (ζu u)⁻¹)) ^ 2 := by
    rw [← hunion, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => neg_inj.mp h),
      ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [hderiv_at u, hderiv_at (-u), ζu_neg, inv_inv, add_comm (ζu u)⁻¹ (ζu u)]
    have hne := ζu_ne_zero u
    have hpow : (ζu u) ^ (δ n - 1) * ((ζu u)⁻¹) ^ (δ n - 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
    calc
      (ζu u) ^ (δ n - 1) * (ζu u - (ζu u)⁻¹) *
          eval (ζu u + (ζu u)⁻¹) (derivative (map (algebraMap ℚ ℂ) (minC n))) *
        (((ζu u)⁻¹) ^ (δ n - 1) * ((ζu u)⁻¹ - ζu u) *
          eval (ζu u + (ζu u)⁻¹) (derivative (map (algebraMap ℚ ℂ) (minC n))))
        = ((ζu u) ^ (δ n - 1) * ((ζu u)⁻¹) ^ (δ n - 1)) *
            (-(ζu u - (ζu u)⁻¹) ^ 2) *
            (eval (ζu u + (ζu u)⁻¹) (derivative (map (algebraMap ℚ ℂ) (minC n)))) ^ 2 := by ring
      _ = -(ζu u - (ζu u)⁻¹) ^ 2 *
            (eval (ζu u + (ζu u)⁻¹) (derivative (map (algebraMap ℚ ℂ) (minC n)))) ^ 2 := by
            rw [hpow, one_mul]
  have hfactor1 : ∏ u ∈ Upos, (-(ζu u - (ζu u)⁻¹) ^ 2) =
      (cyclotomic (2 * n) ℂ).eval 1 * (cyclotomic (2 * n) ℂ).eval (-1) := by
    have hfull : ∏ u : (ZMod (2 * n))ˣ, (ζu u - (ζu u)⁻¹) =
        ∏ u ∈ Upos, (-(ζu u - (ζu u)⁻¹) ^ 2) := by
      rw [← hunion, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => neg_inj.mp h),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [ζu_neg, inv_inv]; ring
    rw [← hfull, cyclotomic_eq_prod_units (2 * n), eval_prod, eval_prod, ← Finset.prod_mul_distrib]
    have hrew : ∀ u : (ZMod (2 * n))ˣ,
        eval 1 (X - C (ζu u)) * eval (-1) (X - C (ζu u)) = (ζu u) * (ζu u - (ζu u)⁻¹) := by
      intro u
      simp only [eval_sub, eval_X, eval_C]
      have hne := ζu_ne_zero u
      field_simp
      ring
    simp_rw [hrew]
    rw [Finset.prod_mul_distrib, prod_ζu_eq_one h2n3, one_mul]
  have hfactor2 :
      (∏ u ∈ Upos, (derivative ((minC n).map (algebraMap ℚ ℂ))).eval (ζu u + (ζu u)⁻¹)) ^ 2 =
        (disc n) ^ 2 := by
    rw [(disc_pos_and_sq_eq hn).2]
    congr 1
    refine Finset.prod_bij (fun u _ => (u : ZMod (2 * n)).val) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Upos, Spos, Finset.mem_filter, Finset.mem_univ, Finset.mem_Ioo, true_and] at hu ⊢
      exact ⟨⟨zmod_unit_val_pos h2n2 u, hu⟩, ZMod.val_coe_unit_coprime u⟩
    · intro u1 _ u2 _ h
      exact Units.ext (ZMod.val_injective (2 * n) h)
    · intro k hk
      obtain ⟨u, hu⟩ := hpair k hk
      simp only [Spos, Finset.mem_filter, Finset.mem_Ioo] at hk
      exact ⟨u, by simp [Upos, hu, hk.1.2], hu⟩
    · intro u _
      unfold ζu
      rw [← cos_root_eq hn (u : ZMod (2 * n)).val]
      rfl
  rw [hprod_split, hfactor1, hfactor2]

/-! ### Part 6: Norm of `∏ u, Φ'_m(ζu u)` via Möbius inversion and `ZMod.unitsMap` -/

private lemma eval_cyclotomic_complex_ofReal (m : ℕ) (x : ℝ) :
    (cyclotomic m ℂ).eval (x : ℂ) = Complex.ofReal ((cyclotomic m ℝ).eval x) := by
  have hm : cyclotomic m ℂ = (cyclotomic m ℝ).map (algebraMap ℝ ℂ) :=
    (map_cyclotomic m (algebraMap ℝ ℂ)).symm
  rw [hm, eval_map]
  change eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ x) (cyclotomic m ℝ) =
    algebraMap ℝ ℂ (eval x (cyclotomic m ℝ))
  exact eval₂_at_apply (algebraMap ℝ ℂ) x

private lemma prod_norm_ζu_pow_sub_one {m d : ℕ} [NeZero m] (hd : d ∣ m) (hdlt : d < m) :
    ∏ u : (ZMod m)ˣ, ‖(ζu u) ^ d - 1‖ =
      |(cyclotomic (m / d) ℝ).eval 1| ^ (m.totient / (m / d).totient) := by
  have hm : m ≠ 0 := NeZero.ne m
  set q : ℕ := m / d
  have hq_pos : 0 < q := Nat.div_pos (le_of_lt hdlt) (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm))
  have : NeZero q := ⟨ne_of_gt hq_pos⟩
  have hqm : q ∣ m := Nat.div_dvd_of_dvd hd
  have hdq : d * q = m := Nat.mul_div_cancel' hd
  set φ : (ZMod m)ˣ →* (ZMod q)ˣ := ZMod.unitsMap hqm
  have hsurj : Function.Surjective φ := ZMod.unitsMap_surjective hqm
  have hpow_eq : ∀ u : (ZMod m)ˣ, (ζu u) ^ d = ζu (φ u) := by
    intro u
    unfold ζu ζ
    rw [← Complex.exp_nat_mul]
    have hval : (u : ZMod m).val % q = ((φ u : (ZMod q)ˣ) : ZMod q).val := by
      have h1 : ((u : ZMod m).val : ZMod q) = ((φ u : (ZMod q)ˣ) : ZMod q) := by
        simp [φ, ZMod.unitsMap_val, ZMod.castHom_apply]
      rw [← h1, ZMod.val_natCast]
    have hdiv : ((d : ℂ) * (2 * Real.pi * Complex.I * ((u : ZMod m).val : ℂ) / (m : ℂ))) =
        2 * Real.pi * Complex.I * ((u : ZMod m).val : ℂ) / (q : ℂ) := by
      have hm_eq : (m : ℂ) = (d : ℂ) * (q : ℂ) := by exact_mod_cast hdq.symm
      have hd0 : (d : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm)))
      rw [hm_eq]; field_simp
    rw [hdiv]
    have hmod := ζ_mod q (u : ZMod m).val (ne_of_gt hq_pos)
    unfold ζ at hmod
    rw [← hmod, hval]
  simp_rw [hpow_eq]
  have hfiber_card : ∀ v : (ZMod q)ˣ,
      (Finset.univ.filter fun u : (ZMod m)ˣ => φ u = v).card = Fintype.card φ.ker := by
    intro v
    obtain ⟨u0, rfl⟩ := hsurj v
    refine Finset.card_bij
      (fun u hu => ⟨u0⁻¹ * u, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [MonoidHom.mem_ker, map_mul, map_inv, hu]⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u1 _ u2 _ h => mul_left_cancel (congrArg Subtype.val h))
      (fun ⟨k, hk⟩ _ => ⟨u0 * k, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_mul, MonoidHom.mem_ker.mp hk, mul_one], by
        apply Subtype.ext; simp⟩)
  have hker_card : Fintype.card φ.ker = m.totient / q.totient := by
    have hmul : Fintype.card (ZMod m)ˣ = Fintype.card φ.ker * Fintype.card (ZMod q)ˣ := by
      have := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simp_rw [hfiber_card] at this
      simpa [Finset.sum_const, mul_comm] using this
    rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at hmul
    have hq_tot_pos : 0 < q.totient := Nat.totient_pos.mpr hq_pos
    exact (Nat.div_eq_of_eq_mul_left hq_tot_pos hmul).symm
  have hprod_fib : ∏ u : (ZMod m)ˣ, ‖ζu (φ u) - 1‖ =
      (∏ v : (ZMod q)ˣ, ‖ζu v - 1‖) ^ (m.totient / q.totient) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hcongr : ∏ x ∈ Finset.univ.filter (fun u => φ u = v), ‖ζu (φ x) - 1‖ =
        ∏ _x ∈ Finset.univ.filter (fun u => φ u = v), ‖ζu v - 1‖ :=
      Finset.prod_congr rfl fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.prod_const, hfiber_card v, hker_card]
  rw [hprod_fib]
  congr 1
  have hnorm_prod : ∏ v : (ZMod q)ˣ, ‖ζu v - 1‖ = ‖(cyclotomic q ℂ).eval 1‖ := by
    rw [cyclotomic_eq_prod_units q, eval_prod, norm_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [eval_sub, eval_X, eval_C]
    rw [norm_sub_rev]
  rw [hnorm_prod, ← Complex.ofReal_one, eval_cyclotomic_complex_ofReal, Complex.norm_real,
    Real.norm_eq_abs]

private lemma prod_norm_deriv_cyclotomic {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ∏ u : (ZMod m)ˣ, ‖(derivative (cyclotomic m ℂ)).eval (ζu u)‖ =
      (m : ℝ) ^ m.totient /
        ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.totient / (p - 1)) := by
  have hm0 : 0 < m := by omega
  have hfactor : ∀ u : (ZMod m)ˣ,
      (m : ℝ) = ‖(derivative (cyclotomic m ℂ)).eval (ζu u)‖ *
        ∏ e ∈ m.divisors.erase m, ‖(cyclotomic e ℂ).eval (ζu u)‖ := by
    intro u
    have hX : X ^ m - 1 = cyclotomic m ℂ * ∏ e ∈ m.divisors.erase m, cyclotomic e ℂ := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one hm0 ℂ,
        ← Finset.mul_prod_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)]
    have hderiv := congrArg derivative hX
    simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul] at hderiv
    have heval := congrArg (eval (ζu u)) hderiv
    simp only [eval_mul, eval_C, eval_natCast, eval_pow, eval_X, eval_add] at heval
    have hroot : (cyclotomic m ℂ).eval (ζu u) = 0 := (ζu_isPrimitiveRoot u).isRoot_cyclotomic hm0
    rw [hroot, zero_mul, add_zero] at heval
    have hnorm := congrArg norm heval
    simp only [norm_mul, norm_pow, Complex.norm_natCast, eval_prod, norm_prod] at hnorm
    have hζnorm : ‖ζu u‖ = 1 := by
      unfold ζu ζ
      have harg : (2 * Real.pi * Complex.I * ((u : ZMod m).val : ℂ) / (m : ℂ)) =
          ((2 * Real.pi * ((u : ZMod m).val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hζnorm, one_pow, mul_one] at hnorm
    exact hnorm
  have hpow_ne : ∀ (u : (ZMod m)ˣ) {d : ℕ}, d ∣ m → d < m → (ζu u) ^ d - 1 ≠ 0 := by
    intro u d hd hdlt h0
    have h1 : (ζu u) ^ d = 1 := sub_eq_zero.mp h0
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm0
    have hmd := (ζu_isPrimitiveRoot u).dvd_of_pow_eq_one d h1
    have := Nat.le_of_dvd hd_pos hmd
    omega
  have hcyc_ne : ∀ (u : (ZMod m)ˣ) {e : ℕ}, e ∣ m → e < m → (cyclotomic e ℂ).eval (ζu u) ≠ 0 := by
    intro u e he helt
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he hm0
    have hX := prod_cyclotomic_eq_X_pow_sub_one he_pos ℂ
    have heval := congrArg (eval (ζu u)) hX
    simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at heval
    have hne := hpow_ne u he helt
    rw [← heval] at hne
    exact (Finset.prod_ne_zero_iff.mp hne) e (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)
  have hderiv_ne : ∀ u : (ZMod m)ˣ, (derivative (cyclotomic m ℂ)).eval (ζu u) ≠ 0 := by
    intro u h0
    have h := hfactor u
    rw [h0, norm_zero, zero_mul] at h
    exact (by positivity : (m : ℝ) ≠ 0) h
  have hlog_u : ∀ u : (ZMod m)ˣ,
      Real.log (m : ℝ) - Real.log ‖(derivative (cyclotomic m ℂ)).eval (ζu u)‖ =
        -∑ d ∈ m.divisors.erase m,
          ((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) * Real.log ‖(ζu u) ^ d - 1‖ := by
    intro u
    set f : ℕ → ℝ := fun e =>
      if e = m then 0 else if e ∣ m then Real.log ‖(cyclotomic e ℂ).eval (ζu u)‖ else 0
    set g : ℕ → ℝ := fun d => ∑ e ∈ d.divisors, f e
    have hmob := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (f := f) (g := g)).mp
      (fun _ _ => rfl) m hm0
    have hfm : f m = 0 := by simp [f]
    have hgm : g m = Real.log (m : ℝ) - Real.log ‖(derivative (cyclotomic m ℂ)).eval (ζu u)‖ := by
      have hmul := hfactor u
      have hlog := congrArg Real.log hmul
      rw [Real.log_mul (norm_ne_zero_iff.mpr (hderiv_ne u))
        (Finset.prod_ne_zero_iff.mpr fun e he => norm_ne_zero_iff.mpr
          (hcyc_ne u (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase he))
            (lt_of_le_of_ne (Nat.le_of_dvd hm0 (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase he)))
              (Finset.ne_of_mem_erase he)))),
        Real.log_prod fun e he => norm_ne_zero_iff.mpr
          (hcyc_ne u (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase he))
            (lt_of_le_of_ne (Nat.le_of_dvd hm0 (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase he)))
              (Finset.ne_of_mem_erase he)))] at hlog
      have hgm_eq : g m = ∑ e ∈ m.divisors.erase m, Real.log ‖(cyclotomic e ℂ).eval (ζu u)‖ := by
        simp only [g]
        rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩), hfm, zero_add]
        refine Finset.sum_congr rfl fun e he => ?_
        have hne : e ≠ m := Finset.ne_of_mem_erase he
        have hdvd : e ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase he)
        simp [f, hne, hdvd]
      linarith
    have hgd : ∀ d ∈ m.divisors.erase m, g d = Real.log ‖(ζu u) ^ d - 1‖ := by
      intro d hd
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
      have hdlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm0 hdvd) (Finset.ne_of_mem_erase hd)
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm0
      have hX := congrArg (fun p => ‖eval (ζu u) p‖) (prod_cyclotomic_eq_X_pow_sub_one hdpos ℂ)
      simp only [eval_prod, norm_prod, eval_sub, eval_pow, eval_X, eval_one] at hX
      rw [← hX, Real.log_prod fun e he => norm_ne_zero_iff.mpr
        (hcyc_ne u (dvd_trans (Nat.dvd_of_mem_divisors he) hdvd)
          (lt_of_le_of_lt (Nat.le_of_dvd hdpos (Nat.dvd_of_mem_divisors he)) hdlt))]
      simp only [g]
      refine Finset.sum_congr rfl fun e he => ?_
      have hed : e ∣ d := Nat.dvd_of_mem_divisors he
      have hem : e ∣ m := dvd_trans hed hdvd
      have helt : e < m := lt_of_le_of_lt (Nat.le_of_dvd hdpos hed) hdlt
      simp [f, ne_of_lt helt, hem]
    have hmob' : f m = ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) * g d := by
      rw [← hmob]
      rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => ArithmeticFunction.moebius a • g b)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [zsmul_eq_mul]
    rw [hfm, ← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩),
      Nat.div_self hm0, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, hgm] at hmob'
    have hsum_d : ∑ d ∈ m.divisors.erase m, ((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) * g d =
        ∑ d ∈ m.divisors.erase m, ((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) *
          Real.log ‖(ζu u) ^ d - 1‖ :=
      Finset.sum_congr rfl fun d hd => by rw [hgd d hd]
    linarith
  have hsum_all :
      (m.totient : ℝ) * Real.log (m : ℝ) -
        Real.log (∏ u : (ZMod m)ˣ, ‖(derivative (cyclotomic m ℂ)).eval (ζu u)‖) =
      ∑ p ∈ m.primeFactors, ((m.totient / (p - 1) : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have h1 := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun u _ => hlog_u u
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, ← Real.log_prod (fun u _ => norm_ne_zero_iff.mpr (hderiv_ne u))] at h1
    rw [h1, Finset.sum_neg_distrib, Finset.sum_comm]
    have hinner : ∀ d ∈ m.divisors.erase m,
        ∑ u : (ZMod m)ˣ, ((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) *
          Real.log ‖(ζu u) ^ d - 1‖ =
        ((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) *
          ((m.totient / (m / d).totient : ℕ) : ℝ) *
          Real.log |(cyclotomic (m / d) ℝ).eval 1| := by
      intro d hd
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
      have hdlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm0 hdvd) (Finset.ne_of_mem_erase hd)
      rw [← Finset.mul_sum, ← Real.log_prod (fun u _ => norm_ne_zero_iff.mpr (hpow_ne u hdvd hdlt)),
        prod_norm_ζu_pow_sub_one hdvd hdlt, Real.log_pow]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij_ne_zero (fun d _ _ => m / d) ?_ ?_ ?_ ?_
    · intro d hd hne
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
      have hdlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm0 hdvd) (Finset.ne_of_mem_erase hd)
      set q := m / d
      have hq1 : 1 < q := by
        have hmul : d * q = m := Nat.mul_div_cancel' hdvd
        nlinarith
      have hqm : q ∣ m := Nat.div_dvd_of_dvd hdvd
      have hq_prime : q.Prime := by
        by_contra hnp
        apply hne
        by_cases hpp : IsPrimePow q
        · rw [ArithmeticFunction.moebius_apply_isPrimePow_not_prime hpp hnp]
          simp
        · have hnot : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ q := by
            intro p hp k hpk
            rcases Nat.eq_zero_or_pos k with rfl | hk0
            · simp at hpk; omega
            · exact hpp ⟨p, k, hp.prime, hk0, hpk⟩
          rw [eval_one_cyclotomic_not_prime_pow hnot]
          simp
      exact Nat.mem_primeFactors.mpr ⟨hq_prime, hqm, by omega⟩
    · intro d1 hd1 _ d2 hd2 _ heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd1))
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd2))
      have hqpos : 0 < m / d1 :=
        Nat.div_pos (Nat.le_of_dvd hm0 (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd1)))
          (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd1)) hm0)
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by omega) (h1.trans h2.symm)
    · intro p hp _
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      refine ⟨m / p, Finset.mem_erase.mpr ⟨ne_of_lt (Nat.div_lt_self hm0 hp_prime.one_lt),
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hpm, by omega⟩⟩, ?_, Nat.div_div_self hpm (by omega)⟩
      have hdiv : m / (m / p) = p := Nat.div_div_self hpm (by omega)
      rw [hdiv, ArithmeticFunction.moebius_apply_prime hp_prime]
      have : Fact p.Prime := ⟨hp_prime⟩
      rw [eval_one_cyclotomic_prime, abs_of_pos (by exact_mod_cast hp_prime.pos : (0 : ℝ) < p),
        Nat.totient_prime hp_prime]
      have htot_dvd : p - 1 ∣ m.totient := by
        have := Nat.totient_dvd_of_dvd hpm
        rwa [Nat.totient_prime hp_prime] at this
      have hdiv_pos : 0 < m.totient / (p - 1) :=
        Nat.div_pos (Nat.le_of_dvd (Nat.totient_pos.mpr hm0) htot_dvd) (by have := hp_prime.two_le; omega)
      have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg]
      positivity
    · intro d hd hne
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
      have hdlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm0 hdvd) (Finset.ne_of_mem_erase hd)
      set q := m / d
      have hq1 : 1 < q := by
        have hmul : d * q = m := Nat.mul_div_cancel' hdvd
        nlinarith
      have hq_prime : q.Prime := by
        by_contra hnp
        apply hne
        by_cases hpp : IsPrimePow q
        · rw [ArithmeticFunction.moebius_apply_isPrimePow_not_prime hpp hnp]; simp
        · have hnot : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ q := by
            intro p hp k hpk
            rcases Nat.eq_zero_or_pos k with rfl | hk0
            · simp at hpk; omega
            · exact hpp ⟨p, k, hp.prime, hk0, hpk⟩
          rw [eval_one_cyclotomic_not_prime_pow hnot]; simp
      have : Fact q.Prime := ⟨hq_prime⟩
      rw [ArithmeticFunction.moebius_apply_prime hq_prime, eval_one_cyclotomic_prime,
        abs_of_pos (by exact_mod_cast hq_prime.pos : (0 : ℝ) < q), Nat.totient_prime hq_prime]
      simp
  have hpos_lhs : 0 < ∏ u : (ZMod m)ˣ, ‖(derivative (cyclotomic m ℂ)).eval (ζu u)‖ :=
    Finset.prod_pos fun u _ => norm_pos_iff.mpr (hderiv_ne u)
  have hpos_den : 0 < ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.totient / (p - 1)) :=
    Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _
  have hlog_eq :
      Real.log (∏ u : (ZMod m)ˣ, ‖(derivative (cyclotomic m ℂ)).eval (ζu u)‖) =
      Real.log ((m : ℝ) ^ m.totient / ∏ p ∈ m.primeFactors, (p : ℝ) ^ (m.totient / (p - 1))) := by
    rw [Real.log_div (by positivity) (ne_of_gt hpos_den), Real.log_pow,
      Real.log_prod fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    simp_rw [Real.log_pow]
    linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr hpos_lhs)
    (Set.mem_Ioi.mpr (div_pos (by positivity) hpos_den)) hlog_eq

/-! ### Part 7: Evaluating `Φ_{2n}(1)` and `Φ_{2n}(-1)` and concluding all three cases -/

private lemma eval_neg_one_cyclotomic_two_mul_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (cyclotomic (2 * n) ℝ).eval (-1) = (cyclotomic (2 * n) ℝ).eval 1 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  apply Complex.ofReal_injective
  rw [← eval_cyclotomic_complex_ofReal, ← eval_cyclotomic_complex_ofReal,
    Complex.ofReal_neg, Complex.ofReal_one,
    cyclotomic_eq_prod_units (2 * n), eval_prod, eval_prod]
  have hcop : Nat.Coprime (n + 1) (2 * n) := by
    rcases heven with ⟨k, rfl⟩
    have h1 : Nat.Coprime (2 * k + 1) 2 := by
      rw [Nat.coprime_comm]; exact Nat.coprime_two_left.mpr ⟨k, rfl⟩
    have h2 : Nat.Coprime (2 * k + 1) (2 * k) := by
      have := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (2 * k))
      simpa [add_comm] using this
    rw [show k + k = 2 * k by ring]
    exact h1.mul_right h2
  set s : (ZMod (2 * n))ˣ := ZMod.unitOfCoprime (n + 1) hcop
  have hneg : ∀ u : (ZMod (2 * n))ˣ, ζu (s * u) = -ζu u := by
    intro u
    unfold ζu
    have hval : ((s * u : (ZMod (2 * n))ˣ) : ZMod (2 * n)).val =
        ((n + 1) * (u : ZMod (2 * n)).val) % (2 * n) := by
      have hcast : (((n + 1) * (u : ZMod (2 * n)).val : ℕ) : ZMod (2 * n)) =
          ((s * u : (ZMod (2 * n))ˣ) : ZMod (2 * n)) := by
        push_cast; simp [s, ZMod.unitOfCoprime]
      rw [← hcast, ZMod.val_natCast]
    rw [hval, ζ_mod (2 * n) _ (by omega)]
    have hmul : (n + 1) * (u : ZMod (2 * n)).val =
        n * (u : ZMod (2 * n)).val + (u : ZMod (2 * n)).val := by ring
    rw [hmul, ζ_eq_pow, pow_add, ← ζ_eq_pow, ← ζ_eq_pow]
    have hodd : Odd (u : ZMod (2 * n)).val := by
      have hc := ZMod.val_coe_unit_coprime u
      exact Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 n) hc)
    have hζn : ζ (2 * n) n = -1 := by
      unfold ζ
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((2 * n : ℕ) : ℂ) =
          (Real.pi : ℂ) * Complex.I := by
        push_cast; have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
      rw [harg, Complex.exp_pi_mul_I]
    have hζnu : ζ (2 * n) (n * (u : ZMod (2 * n)).val) = -1 := by
      rw [ζ_eq_pow, pow_mul, ← ζ_eq_pow, hζn, hodd.neg_one_pow]
    rw [hζnu, neg_one_mul]
  have h1 : ∏ u : (ZMod (2 * n))ˣ, eval (-1) (X - C (ζu u)) =
      ∏ u : (ZMod (2 * n))ˣ, (-(1 - ζu (s * u))) := by
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [eval_sub, eval_X, eval_C, hneg u]; ring
  rw [h1, Finset.prod_neg, Finset.card_univ, ZMod.card_units_eq_totient,
    (Nat.totient_even (by omega : 3 ≤ 2 * n)).neg_one_pow, one_mul]
  refine Fintype.prod_equiv (Equiv.mulLeft s) _ _ fun u => ?_
  simp [eval_sub, eval_X, eval_C]

private lemma eval_neg_one_cyclotomic_two_mul_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cyclotomic (2 * n) ℝ).eval (-1) = (cyclotomic n ℝ).eval 1 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  apply Complex.ofReal_injective
  rw [← eval_cyclotomic_complex_ofReal, ← eval_cyclotomic_complex_ofReal,
    Complex.ofReal_neg, Complex.ofReal_one,
    cyclotomic_eq_prod_units (2 * n), cyclotomic_eq_prod_units n, eval_prod, eval_prod]
  set φ : (ZMod (2 * n))ˣ →* (ZMod n)ˣ := ZMod.unitsMap (dvd_mul_left n 2)
  have hsurj : Function.Surjective φ := ZMod.unitsMap_surjective (dvd_mul_left n 2)
  have hcard : Fintype.card (ZMod (2 * n))ˣ = Fintype.card (ZMod n)ˣ := by
    rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
    have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
    rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard⟩
  set k0 : ℕ := (n + 1) / 2
  have h2k0 : 2 * k0 = n + 1 := by rcases hodd with ⟨t, rfl⟩; omega
  have hcopk : Nat.Coprime k0 n := by
    have : 2 * k0 - n = 1 := by omega
    refine Nat.coprime_of_dvd fun p hp hpk hpn => ?_
    have h1 : p ∣ 2 * k0 := dvd_mul_of_dvd_right hpk 2
    have h2 : p ∣ 2 * k0 - n := Nat.dvd_sub h1 hpn
    rw [this] at h2
    exact hp.not_dvd_one h2
  set s : (ZMod n)ˣ := ZMod.unitOfCoprime k0 hcopk
  have hneg_eq : ∀ u : (ZMod (2 * n))ˣ, -ζu u = ζu (s * φ u) := by
    intro u
    have hsq : (ζu u) ^ 2 = ζu (φ u) := by
      unfold ζu ζ
      rw [← Complex.exp_nat_mul]
      have hval : (u : ZMod (2 * n)).val % n = ((φ u : (ZMod n)ˣ) : ZMod n).val := by
        have h1 : ((u : ZMod (2 * n)).val : ZMod n) = ((φ u : (ZMod n)ˣ) : ZMod n) := by
          simp [φ, ZMod.unitsMap_val, ZMod.castHom_apply]
        rw [← h1, ZMod.val_natCast]
      have hdiv : (((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((u : ZMod (2 * n)).val : ℂ) / ((2 * n : ℕ) : ℂ))) =
          2 * Real.pi * Complex.I * ((u : ZMod (2 * n)).val : ℂ) / (n : ℂ) := by
        push_cast; have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
      rw [hdiv]
      have hmod := ζ_mod n (u : ZMod (2 * n)).val (by omega)
      unfold ζ at hmod
      rw [← hmod, hval]
    have hζn : (ζu u) ^ n = -1 := by
      have hodd_u : Odd (u : ZMod (2 * n)).val := by
        have hc := ZMod.val_coe_unit_coprime u
        exact Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 n) hc)
      unfold ζu
      rw [ζ_eq_pow, ← pow_mul, mul_comm (u : ZMod (2 * n)).val n, pow_mul]
      have h1 : (ζ (2 * n) 1) ^ n = -1 := by
        rw [← ζ_eq_pow]; unfold ζ
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((2 * n : ℕ) : ℂ) =
            (Real.pi : ℂ) * Complex.I := by
          push_cast; have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
        rw [harg, Complex.exp_pi_mul_I]
      rw [h1, hodd_u.neg_one_pow]
    have hpow : ζu (s * φ u) = (ζu (φ u)) ^ k0 := by
      unfold ζu
      have hval : ((s * φ u : (ZMod n)ˣ) : ZMod n).val =
          (k0 * ((φ u : (ZMod n)ˣ) : ZMod n).val) % n := by
        have hcast : ((k0 * ((φ u : (ZMod n)ˣ) : ZMod n).val : ℕ) : ZMod n) =
            ((s * φ u : (ZMod n)ˣ) : ZMod n) := by
          push_cast; simp [s, ZMod.unitOfCoprime]
        rw [← hcast, ZMod.val_natCast]
      rw [hval, ζ_mod n _ (by omega), ζ_eq_pow, mul_comm, pow_mul, ← ζ_eq_pow]
    rw [hpow, ← hsq, ← pow_mul, h2k0, pow_succ, hζn]
    ring
  have h1 : ∏ u : (ZMod (2 * n))ˣ, eval (-1) (X - C (ζu u)) =
      ∏ u : (ZMod (2 * n))ˣ, (-(1 - ζu (s * φ u))) := by
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [eval_sub, eval_X, eval_C, ← hneg_eq u]; ring
  rw [h1, Finset.prod_neg, Finset.card_univ, ZMod.card_units_eq_totient,
    (Nat.totient_even (by omega : 3 ≤ 2 * n)).neg_one_pow, one_mul]
  let e : (ZMod (2 * n))ˣ ≃ (ZMod n)ˣ :=
    (Equiv.ofBijective φ hbij).trans (Equiv.mulLeft s)
  refine Fintype.prod_equiv e _ _ fun u => ?_
  simp [e, eval_sub, eval_X, eval_C]

/-! ### Part 8: Master identity for `a n` and the three cases -/

private lemma a_eq_of_sq {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T)
    (hsq : T ^ 2 = |(cyclotomic (2 * n) ℝ).eval 1| * |(cyclotomic (2 * n) ℝ).eval (-1)| *
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (p : ℝ) ^ ((2 * n).totient / (p - 1))) :
    a n = (T : ℂ) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨⟨D, hDpos, hDeq⟩, _⟩ := disc_pos_and_sq_eq hn
  have hδ := (delta_and_cyclotomic_eq hn).1
  have heven : Even (2 * n).totient := Nat.totient_even (by omega : 3 ≤ 2 * n)
  have h2δ : 2 * δ n = (2 * n).totient := by rcases heven with ⟨k, hk⟩; omega
  have hmain_eq := prod_deriv_cyclotomic_eq_disc_sq hn
  have hnorm_eq := congrArg norm hmain_eq
  rw [norm_prod, norm_mul, norm_mul, norm_pow] at hnorm_eq
  have hDnorm : ‖disc n‖ = D := by rw [hDeq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDpos]
  have h1norm : ‖(cyclotomic (2 * n) ℂ).eval 1‖ = |(cyclotomic (2 * n) ℝ).eval 1| := by
    rw [← Complex.ofReal_one, eval_cyclotomic_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hm1norm : ‖(cyclotomic (2 * n) ℂ).eval (-1)‖ = |(cyclotomic (2 * n) ℝ).eval (-1)| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, eval_cyclotomic_complex_ofReal,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hDnorm, h1norm, hm1norm, prod_norm_deriv_cyclotomic (by omega : 2 ≤ 2 * n)] at hnorm_eq
  have hpf : (2 * n).primeFactors = insert 2 (n.primeFactors.filter fun p => p ≠ 2) := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_filter, ne_eq]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · right
        have hpn : p ∣ n := (hp.dvd_mul.mp hdvd).resolve_left
          (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
        exact ⟨⟨hp, hpn, by omega⟩, hp2⟩
    · rintro (rfl | ⟨⟨hp, hpn, _⟩, _⟩)
      · exact ⟨Nat.prime_two, dvd_mul_right 2 n, by omega⟩
      · exact ⟨hp, dvd_mul_of_dvd_right hpn 2, by omega⟩
  have hnotmem2 : (2 : ℕ) ∉ n.primeFactors.filter (fun p => p ≠ 2) := by simp
  have hprod_pf :
      ∏ p ∈ (2 * n).primeFactors, (p : ℝ) ^ ((2 * n).totient / (p - 1)) =
      (2 : ℝ) ^ (2 * n).totient *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (p : ℝ) ^ ((2 * n).totient / (p - 1)) := by
    rw [hpf, Finset.prod_insert hnotmem2]
    norm_num
  rw [hprod_pf] at hnorm_eq
  have h2n_pow : ((2 * n : ℕ) : ℝ) ^ (2 * n).totient = (2 : ℝ) ^ (2 * n).totient * (n : ℝ) ^ (2 * n).totient := by
    push_cast; rw [mul_pow]
  rw [h2n_pow] at hnorm_eq
  have hodd_pos : 0 < ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (p : ℝ) ^ ((2 * n).totient / (p - 1)) :=
    Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos) _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n).totient := by positivity
  have hD_sq : (n : ℝ) ^ (2 * n).totient /
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (p : ℝ) ^ ((2 * n).totient / (p - 1)) =
      |(cyclotomic (2 * n) ℝ).eval 1| * |(cyclotomic (2 * n) ℝ).eval (-1)| * D ^ 2 := by
    rw [mul_div_mul_left _ _ (ne_of_gt h2pos)] at hnorm_eq
    exact hnorm_eq
  have hTD : (T * D) ^ 2 = ((n : ℝ) ^ δ n) ^ 2 := by
    rw [mul_pow, hsq]
    have hmul : (|(cyclotomic (2 * n) ℝ).eval 1| * |(cyclotomic (2 * n) ℝ).eval (-1)| *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (p : ℝ) ^ ((2 * n).totient / (p - 1))) * D ^ 2 =
        (|(cyclotomic (2 * n) ℝ).eval 1| * |(cyclotomic (2 * n) ℝ).eval (-1)| * D ^ 2) *
          ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (p : ℝ) ^ ((2 * n).totient / (p - 1)) := by ring
    rw [hmul, ← hD_sq, div_mul_cancel₀ _ (ne_of_gt hodd_pos), ← pow_mul, mul_comm (δ n), h2δ]
  have hTD_eq : T * D = (n : ℝ) ^ δ n := by
    have h1 : 0 ≤ T * D := le_of_lt (mul_pos hT hDpos)
    have h2 : 0 ≤ (n : ℝ) ^ δ n := by positivity
    nlinarith [sq_nonneg (T * D - (n : ℝ) ^ δ n)]
  change (n : ℂ) ^ δ n / disc n = _
  rw [hDeq, div_eq_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt hDpos))]
  rw [← Complex.ofReal_mul, hTD_eq]
  push_cast
  rfl

private lemma case_pow_two (k : ℕ) (hk : 1 ≤ k) : a (2 ^ k) = 2 := by
  have hn : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2k : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
  have hev1 : (cyclotomic (2 * 2 ^ k) ℝ).eval 1 = 2 := by
    rw [h2k]
    simpa using (eval_one_cyclotomic_prime_pow (R := ℝ) (p := 2) k)
  have hevm1 : (cyclotomic (2 * 2 ^ k) ℝ).eval (-1) = 2 := by
    rw [eval_neg_one_cyclotomic_two_mul_even hn (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))), hev1]
  have hpf_empty : ((2 ^ k).primeFactors.filter fun p => p ≠ 2) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false, not_and]
    intro ⟨hp, hdvd, _⟩ hne
    exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))
  have h := a_eq_of_sq hn (T := 2) (by norm_num) ?_
  · simpa using h
  · rw [hev1, hevm1, hpf_empty, Finset.prod_empty]; norm_num

private lemma case_odd_prime_pow (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    a (p ^ k) = ((p ^ ((p ^ (k - 1) + 1) / 2) : ℕ) : ℂ) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hn : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hpk3 : 3 ≤ p ^ k := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two hp2
  have hodd_pk : Odd (p ^ k) := hodd_p.pow
  have hnotpp : ∀ {q : ℕ}, q.Prime → ∀ r : ℕ, q ^ r ≠ 2 * p ^ k := by
    intro q hq r hqr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp at hqr; omega
    · have h2 : 2 ∣ q ^ r := hqr ▸ dvd_mul_right 2 (p ^ k)
      have hp_dvd : p ∣ q ^ r := hqr ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 2
      have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
        (Nat.prime_two.dvd_of_dvd_pow h2)).symm
      have hqp : q = p := ((Nat.prime_dvd_prime_iff_eq hp hq).mp
        (hp.dvd_of_dvd_pow hp_dvd)).symm
      exact hp2 (hqp.symm.trans hq2)
  have hev1 : (cyclotomic (2 * p ^ k) ℝ).eval 1 = 1 :=
    eval_one_cyclotomic_not_prime_pow hnotpp
  have hevm1 : (cyclotomic (2 * p ^ k) ℝ).eval (-1) = p := by
    rw [eval_neg_one_cyclotomic_two_mul_odd hpk3 hodd_pk,
      show k = (k - 1) + 1 by omega]
    exact eval_one_cyclotomic_prime_pow (R := ℝ) (p := p) (k - 1)
  have hpf : ((p ^ k).primeFactors.filter fun q => q ≠ 2) = {p} := by
    ext q
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hq, hdvd, _⟩, _⟩
      exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
    · intro hq
      rw [hq]
      exact ⟨⟨hp, dvd_pow_self p (by omega), ne_of_gt (pow_pos hp.pos k)⟩, hp2⟩
  have htot : (2 * p ^ k).totient = p ^ (k - 1) * (p - 1) := by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr hodd_pk), Nat.totient_two, one_mul,
      Nat.totient_prime_pow hp (by omega)]
  have hdiv : (2 * p ^ k).totient / (p - 1) = p ^ (k - 1) := by
    rw [htot, Nat.mul_div_cancel _ (by omega)]
  have h2exp : 2 * ((p ^ (k - 1) + 1) / 2) = p ^ (k - 1) + 1 := by
    have hodd_prev : Odd (p ^ (k - 1)) := hodd_p.pow
    rcases hodd_prev with ⟨t, ht⟩
    omega
  have h := a_eq_of_sq hn (T := ((p ^ ((p ^ (k - 1) + 1) / 2) : ℕ) : ℝ))
    (by exact_mod_cast pow_pos hp.pos _) ?_
  · simpa using h
  · rw [hev1, hevm1, hpf, Finset.prod_singleton, hdiv, abs_one, one_mul,
      abs_of_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p)]
    push_cast
    rw [← pow_mul, mul_comm _ 2, h2exp, pow_succ']

private lemma case_not_prime_pow (n : ℕ) (hn : 2 ≤ n) (hnpp : ¬ IsPrimePow n) :
    a n = (((n.primeFactors.filter (fun p => p ≠ 2)).prod
      (fun p => p ^ (δ n / (p - 1))) : ℕ) : ℂ) := by
  have hnotpp_n : ∀ {q : ℕ}, q.Prime → ∀ r : ℕ, q ^ r ≠ n := by
    intro q hq r hqr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp at hqr; omega
    · exact hnpp ⟨q, r, hq.prime, hr0, hqr⟩
  have hnotpp2n : ∀ {q : ℕ}, q.Prime → ∀ r : ℕ, q ^ r ≠ 2 * n := by
    intro q hq r hqr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp at hqr; omega
    · have h2 : 2 ∣ q ^ r := hqr ▸ dvd_mul_right 2 n
      have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
        (Nat.prime_two.dvd_of_dvd_pow h2)).symm
      subst hq2
      have hn_eq : n = 2 ^ (r - 1) := by
        have : 2 * n = 2 * 2 ^ (r - 1) := by
          rw [← hqr, ← pow_succ', Nat.sub_add_cancel hr0]
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
      have hr1 : 1 ≤ r - 1 := by
        by_contra h0
        have : r - 1 = 0 := by omega
        rw [this, pow_zero] at hn_eq
        omega
      exact hnpp ⟨2, r - 1, Nat.prime_two.prime, hr1, hn_eq.symm⟩
  have hev1 : (cyclotomic (2 * n) ℝ).eval 1 = 1 :=
    eval_one_cyclotomic_not_prime_pow hnotpp2n
  have hevm1 : (cyclotomic (2 * n) ℝ).eval (-1) = 1 := by
    rcases Nat.even_or_odd n with hev | hodd
    · rw [eval_neg_one_cyclotomic_two_mul_even hn hev, hev1]
    · have hn3 : 3 ≤ n := by
        rcases hodd with ⟨t, rfl⟩; omega
      rw [eval_neg_one_cyclotomic_two_mul_odd hn3 hodd,
        eval_one_cyclotomic_not_prime_pow hnotpp_n]
  have hδ := (delta_and_cyclotomic_eq hn).1
  have heven2n : Even (2 * n).totient := Nat.totient_even (by omega : 3 ≤ 2 * n)
  have h2δ : 2 * δ n = (2 * n).totient := by rcases heven2n with ⟨t, ht⟩; omega
  have hdvd_δ : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (p - 1) ∣ δ n := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    rcases hp with ⟨⟨hp_prime, hpn, _⟩, hp2⟩
    have h2p_dvd : 2 * (p - 1) ∣ (2 * n).totient := by
      by_cases h2n : 2 ∣ n
      · have h4 : 4 ∣ 2 * n := by
          rcases h2n with ⟨m, rfl⟩; exact ⟨m, by ring⟩
        have hcop4p : Nat.Coprime 4 p := by
          have : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp_prime.odd_of_ne_two hp2)
          exact this.pow_left 2
        have h4p : 4 * p ∣ 2 * n := hcop4p.mul_dvd_of_dvd_of_dvd h4 (dvd_mul_of_dvd_right hpn 2)
        have htot := Nat.totient_dvd_of_dvd h4p
        rw [Nat.totient_mul hcop4p, Nat.totient_prime hp_prime] at htot
        simpa [show Nat.totient 4 = 2 by decide] using htot
      · have hex : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≠ p := by
          by_contra hall
          push Not at hall
          have hpf_sub : n.primeFactors = {p} := by
            ext q
            simp only [Nat.mem_primeFactors, Finset.mem_singleton]
            exact ⟨fun ⟨hq, hqn, _⟩ => hall q hq hqn, fun h => h ▸ ⟨hp_prime, hpn, by omega⟩⟩
          have hfac : p ^ n.factorization p = n := by
            have hprod := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
            rw [Finsupp.prod, Nat.support_factorization, hpf_sub, Finset.prod_singleton] at hprod
            exact hprod
          have hk : 1 ≤ n.factorization p := by
            rw [Nat.Prime.dvd_iff_one_le_factorization hp_prime (by omega)] at hpn
            exact hpn
          exact hnpp ⟨p, n.factorization p, hp_prime.prime, hk, hfac⟩
        rcases hex with ⟨q, hq_prime, hqn, hqp⟩
        have hq2 : q ≠ 2 := fun h => h2n (h ▸ hqn)
        have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hqp.symm
        have hpq : p * q ∣ 2 * n :=
          dvd_mul_of_dvd_right (hcop_pq.mul_dvd_of_dvd_of_dvd hpn hqn) 2
        have htot := Nat.totient_dvd_of_dvd hpq
        rw [Nat.totient_mul hcop_pq, Nat.totient_prime hp_prime, Nat.totient_prime hq_prime] at htot
        have h2q : 2 ∣ q - 1 := by
          have := hq_prime.odd_of_ne_two hq2
          rcases this with ⟨t, rfl⟩; exact ⟨t, by omega⟩
        have h2pq : 2 * (p - 1) ∣ (p - 1) * (q - 1) := by
          rcases h2q with ⟨t, ht⟩
          exact ⟨t, by rw [ht]; ring⟩
        exact dvd_trans h2pq htot
    rw [← h2δ] at h2p_dvd
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h2p_dvd
  set Tnat : ℕ := (n.primeFactors.filter fun p => p ≠ 2).prod fun p => p ^ (δ n / (p - 1))
  have hTpos : 0 < (Tnat : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have h := a_eq_of_sq hn (T := (Tnat : ℝ)) hTpos ?_
  · simpa [Tnat] using h
  · rw [hev1, hevm1, abs_one, one_mul, one_mul]
    simp only [Tnat, Nat.cast_prod, Nat.cast_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul, mul_comm _ 2]
    congr 1
    have hd := hdvd_δ p hp
    have hmul : 2 * (δ n / (p - 1)) = (2 * δ n) / (p - 1) := (Nat.mul_div_assoc 2 hd).symm
    rw [hmul, h2δ]

end OMAP_oeis_a215041

theorem OMA.solution : type_of% @OMA.S_oeis_a215041.main :=
  ⟨OMAP_oeis_a215041.case_pow_two,
   OMAP_oeis_a215041.case_odd_prime_pow,
   OMAP_oeis_a215041.case_not_prime_pow⟩

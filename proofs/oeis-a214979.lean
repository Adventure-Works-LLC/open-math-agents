import OMAStatements.S_oeis_a214979
import Mathlib

namespace OMA.S_oeis_a214979_Proof

open OMA.S_oeis_a214979

private abbrev L := OMA.S_oeis_a214979.lucas

private def g (k : ℕ) : ℕ := greedyCount k (lucasWeights k)
private def z (k : ℕ) : ℕ := (Nat.zeckendorf k).length

private def W (M : ℕ) : List ℕ :=
  ((List.range M).map (fun i => L (i + 2))).reverse ++ [2, 1]

private lemma W_succ (M : ℕ) : W (M + 1) = L (M + 2) :: W M := by
  simp [W, List.range_succ, List.map_append, List.reverse_append]

private lemma fib_step (n : ℕ) : Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n := by
  rw [Nat.fib_add_two]
  omega

private lemma lucas_step (n : ℕ) : L (n + 2) = L (n + 1) + L n := rfl

private lemma lucas_eq_fib_add : ∀ m : ℕ, 1 ≤ m → L m = Nat.fib (m + 1) + Nat.fib (m - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    match m with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      have h1 := ih (k + 2) (by omega) (by omega)
      have h2 := ih (k + 1) (by omega) (by omega)
      have hL : L (k + 3) = L (k + 2) + L (k + 1) := lucas_step (k + 1)
      have hf1 : Nat.fib (k + 4) = Nat.fib (k + 3) + Nat.fib (k + 2) := fib_step (k + 2)
      have hf2 : Nat.fib (k + 2) = Nat.fib (k + 1) + Nat.fib k := fib_step k
      have h1' : L (k + 2) = Nat.fib (k + 3) + Nat.fib (k + 1) := by simpa using h1
      have h2' : L (k + 1) = Nat.fib (k + 2) + Nat.fib k := by simpa using h2
      have hsub : k + 3 - 1 = k + 2 := by omega
      have h4 : k + 3 + 1 = k + 4 := by omega
      rw [hsub, h4]
      omega

private lemma lucas_pos (m : ℕ) : 0 < L m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have hL : L (k + 2) = L (k + 1) + L k := lucas_step k
      omega

private lemma lucas_strictMono_from_one : ∀ m : ℕ, 1 ≤ m → L m < L (m + 1) := by
  intro m hm
  match m with
  | 0 => omega
  | 1 => decide
  | k + 2 =>
    have hL : L (k + 2 + 1) = L (k + 2) + L (k + 1) := lucas_step (k + 1)
    have hp := lucas_pos (k + 1)
    omega

private lemma lucas_mono_from_one {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : L a ≤ L b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := lucas_strictMono_from_one (a + r) (by omega)
    have hih := ih (by omega)
    have heq : a + (r + 1) = a + r + 1 := by omega
    rw [heq]
    omega

private lemma lt_lucas_add_two (k : ℕ) : k < L (k + 2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      have h1' : m + 1 < L (m + 3) := by simpa using h1
      have hL : L (m + 2 + 2) = L (m + 3) + L (m + 2) := lucas_step (m + 2)
      omega

private lemma greedyCount_W_eq_of_lt {x M₁ M₂ : ℕ} (h1 : x < L (M₁ + 2)) (h2 : x < L (M₂ + 2)) :
    greedyCount x (W M₁) = greedyCount x (W M₂) := by
  have hstep : ∀ M d : ℕ, x < L (M + 2) → greedyCount x (W (M + d)) = greedyCount x (W M) := by
    intro M d hx
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show M + (d + 1) = (M + d) + 1 by omega, W_succ]
      have hle : L (M + 2) ≤ L (M + d + 2) := lucas_mono_from_one (by omega) (by omega)
      have hnot : ¬ L (M + d + 2) ≤ x := by omega
      simp [greedyCount, hnot, ih]
  rcases le_total M₁ M₂ with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (hstep M₁ d h1).symm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact hstep M₂ d h2

private lemma g_eq_greedyCount_W {x M : ℕ} (hx : x < L (M + 2)) :
    g x = greedyCount x (W M) :=
  greedyCount_W_eq_of_lt (lt_lucas_add_two x) hx

private lemma g_lucas_add {m r : ℕ} (hm : 2 ≤ m) (hr : r < L (m - 1)) :
    g (L m + r) = 1 + g r := by
  have hLsucc : L (m + 1) = L m + L (m - 1) := by
    have h1 : m + 1 = (m - 1) + 2 := by omega
    have h2 : (m - 1) + 1 = m := by omega
    rw [h1, lucas_step, h2]
  have hx : L m + r < L ((m - 1) + 2) := by
    have h1 : m - 1 + 2 = m + 1 := by omega
    rw [h1, hLsucc]
    omega
  rw [g_eq_greedyCount_W hx]
  have hm1 : m - 1 = (m - 2) + 1 := by omega
  rw [hm1, W_succ]
  have hm2 : m - 2 + 2 = m := by omega
  rw [hm2]
  simp only [greedyCount, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  congr 1
  have hrlt : r < L ((m - 2) + 2) := by
    rw [hm2]
    have hlt := lucas_strictMono_from_one (m - 1) (by omega)
    have h2 : m - 1 + 1 = m := by omega
    rw [h2] at hlt
    omega
  exact (g_eq_greedyCount_W hrlt).symm

private lemma z_fib_add {k r : ℕ} (hk : 2 ≤ k) (hr : r < Nat.fib (k - 1)) :
    z (Nat.fib k + r) = 1 + z r := by
  have hFkpos : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
  have hpos : 0 < Nat.fib k + r := by omega
  have hFsucc : Nat.fib (k + 1) = Nat.fib k + Nat.fib (k - 1) := by
    have h1 : k + 1 = (k - 1) + 2 := by omega
    have h2 : (k - 1) + 1 = k := by omega
    rw [h1, fib_step, h2]
  have hgf : Nat.greatestFib (Nat.fib k + r) = k := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.greatestFib_lt.mpr (by rw [Nat.succ_eq_add_one, hFsucc]; omega))
    · exact Nat.le_greatestFib.mpr (Nat.le_add_right _ _)
  unfold z
  rw [Nat.zeckendorf_of_pos hpos, hgf, Nat.add_sub_cancel_left, List.length_cons]
  omega

private lemma z_zero : z 0 = 0 := by simp [z]

private lemma z_small_vals :
    z 0 = 0 ∧ z 1 = 1 ∧ z 2 = 1 ∧ z 3 = 1 ∧ z 4 = 2 ∧ z 5 = 1 ∧
    z 6 = 2 ∧ z 7 = 2 ∧ z 8 = 1 ∧ z 9 = 2 ∧ z 10 = 2 ∧ z 11 = 2 ∧
    z 12 = 3 ∧ z 13 = 1 ∧ z 14 = 2 ∧ z 15 = 2 ∧ z 16 = 2 ∧ z 17 = 3 := by
  have hf2 : Nat.fib 2 = 1 := by decide
  have hf3 : Nat.fib 3 = 2 := by decide
  have hf4 : Nat.fib 4 = 3 := by decide
  have hf5 : Nat.fib 5 = 5 := by decide
  have hf6 : Nat.fib 6 = 8 := by decide
  have hf7 : Nat.fib 7 = 13 := by decide
  have h0 : z 0 = 0 := z_zero
  have h1 : z 1 = 1 := by simpa [hf2, h0] using z_fib_add (k := 2) (r := 0) (by omega) (by decide)
  have h2 : z 2 = 1 := by simpa [hf3, h0] using z_fib_add (k := 3) (r := 0) (by omega) (by decide)
  have h3 : z 3 = 1 := by simpa [hf4, h0] using z_fib_add (k := 4) (r := 0) (by omega) (by decide)
  have h4 : z 4 = 2 := by simpa [hf4, h1] using z_fib_add (k := 4) (r := 1) (by omega) (by decide)
  have h5 : z 5 = 1 := by simpa [hf5, h0] using z_fib_add (k := 5) (r := 0) (by omega) (by decide)
  have h6 : z 6 = 2 := by simpa [hf5, h1] using z_fib_add (k := 5) (r := 1) (by omega) (by decide)
  have h7 : z 7 = 2 := by simpa [hf5, h2] using z_fib_add (k := 5) (r := 2) (by omega) (by decide)
  have h8 : z 8 = 1 := by simpa [hf6, h0] using z_fib_add (k := 6) (r := 0) (by omega) (by decide)
  have h9 : z 9 = 2 := by simpa [hf6, h1] using z_fib_add (k := 6) (r := 1) (by omega) (by decide)
  have h10 : z 10 = 2 := by simpa [hf6, h2] using z_fib_add (k := 6) (r := 2) (by omega) (by decide)
  have h11 : z 11 = 2 := by simpa [hf6, h3] using z_fib_add (k := 6) (r := 3) (by omega) (by decide)
  have h12 : z 12 = 3 := by simpa [hf6, h4] using z_fib_add (k := 6) (r := 4) (by omega) (by decide)
  have h13 : z 13 = 1 := by simpa [hf7, h0] using z_fib_add (k := 7) (r := 0) (by omega) (by decide)
  have h14 : z 14 = 2 := by simpa [hf7, h1] using z_fib_add (k := 7) (r := 1) (by omega) (by decide)
  have h15 : z 15 = 2 := by simpa [hf7, h2] using z_fib_add (k := 7) (r := 2) (by omega) (by decide)
  have h16 : z 16 = 2 := by simpa [hf7, h3] using z_fib_add (k := 7) (r := 3) (by omega) (by decide)
  have h17 : z 17 = 3 := by simpa [hf7, h4] using z_fib_add (k := 7) (r := 4) (by omega) (by decide)
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

private lemma lucasTotal_eq_sum (n : ℕ) :
    lucasTotal n = ∑ k ∈ Finset.range (n + 1), g k := rfl

private lemma fibonacciTotal_eq_sum (n : ℕ) :
    fibonacciTotal n = ∑ k ∈ Finset.range (n + 1), z k := rfl

private lemma Z_succ (n : ℕ) : fibonacciTotal (n + 1) = fibonacciTotal n + z (n + 1) := by
  rw [fibonacciTotal_eq_sum, fibonacciTotal_eq_sum, Finset.sum_range_succ]

private lemma Z_small_vals :
    fibonacciTotal 0 = 0 ∧ fibonacciTotal 1 = 1 ∧ fibonacciTotal 2 = 2 ∧
    fibonacciTotal 3 = 3 ∧ fibonacciTotal 4 = 5 ∧ fibonacciTotal 5 = 6 ∧
    fibonacciTotal 6 = 8 ∧ fibonacciTotal 7 = 10 ∧ fibonacciTotal 8 = 11 ∧
    fibonacciTotal 9 = 13 ∧ fibonacciTotal 10 = 15 ∧ fibonacciTotal 11 = 17 ∧
    fibonacciTotal 12 = 20 ∧ fibonacciTotal 13 = 21 ∧ fibonacciTotal 14 = 23 ∧
    fibonacciTotal 15 = 25 ∧ fibonacciTotal 16 = 27 ∧ fibonacciTotal 17 = 30 := by
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17⟩ := z_small_vals
  have h0 : fibonacciTotal 0 = 0 := by simp [fibonacciTotal_eq_sum, z0]
  have h1 : fibonacciTotal 1 = 1 := by rw [Z_succ, h0, z1]
  have h2 : fibonacciTotal 2 = 2 := by rw [Z_succ, h1, z2]
  have h3 : fibonacciTotal 3 = 3 := by rw [Z_succ, h2, z3]
  have h4 : fibonacciTotal 4 = 5 := by rw [Z_succ, h3, z4]
  have h5 : fibonacciTotal 5 = 6 := by rw [Z_succ, h4, z5]
  have h6 : fibonacciTotal 6 = 8 := by rw [Z_succ, h5, z6]
  have h7 : fibonacciTotal 7 = 10 := by rw [Z_succ, h6, z7]
  have h8 : fibonacciTotal 8 = 11 := by rw [Z_succ, h7, z8]
  have h9 : fibonacciTotal 9 = 13 := by rw [Z_succ, h8, z9]
  have h10 : fibonacciTotal 10 = 15 := by rw [Z_succ, h9, z10]
  have h11 : fibonacciTotal 11 = 17 := by rw [Z_succ, h10, z11]
  have h12 : fibonacciTotal 12 = 20 := by rw [Z_succ, h11, z12]
  have h13 : fibonacciTotal 13 = 21 := by rw [Z_succ, h12, z13]
  have h14 : fibonacciTotal 14 = 23 := by rw [Z_succ, h13, z14]
  have h15 : fibonacciTotal 15 = 25 := by rw [Z_succ, h14, z15]
  have h16 : fibonacciTotal 16 = 27 := by rw [Z_succ, h15, z16]
  have h17 : fibonacciTotal 17 = 30 := by rw [Z_succ, h16, z17]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

private lemma Z_fib_add {k r : ℕ} (hk : 2 ≤ k) (hr : r < Nat.fib (k - 1)) :
    fibonacciTotal (Nat.fib k + r) = fibonacciTotal (Nat.fib k - 1) + (r + 1) + fibonacciTotal r := by
  have hFkpos : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
  rw [fibonacciTotal_eq_sum, fibonacciTotal_eq_sum, fibonacciTotal_eq_sum]
  have h1 : Nat.fib k + r + 1 = Nat.fib k + (r + 1) := by omega
  have h2 : Nat.fib k - 1 + 1 = Nat.fib k := by omega
  rw [h1, h2, Finset.sum_range_add]
  have hsum : ∑ j ∈ Finset.range (r + 1), z (Nat.fib k + j) =
      (r + 1) + ∑ j ∈ Finset.range (r + 1), z j := by
    calc
      ∑ j ∈ Finset.range (r + 1), z (Nat.fib k + j)
        = ∑ j ∈ Finset.range (r + 1), (1 + z j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < r + 1 := Finset.mem_range.mp hj
          exact z_fib_add hk (by omega)
      _ = (∑ _j ∈ Finset.range (r + 1), 1) + ∑ j ∈ Finset.range (r + 1), z j :=
          Finset.sum_add_distrib
      _ = (r + 1) + ∑ j ∈ Finset.range (r + 1), z j := by simp
  omega

private lemma Z_fib_pred_succ {k : ℕ} (hk : 2 ≤ k) :
    fibonacciTotal (Nat.fib (k + 1) - 1) =
      fibonacciTotal (Nat.fib k - 1) + Nat.fib (k - 1) + fibonacciTotal (Nat.fib (k - 1) - 1) := by
  have hFk1pos : 0 < Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
  have hFsucc : Nat.fib (k + 1) = Nat.fib k + Nat.fib (k - 1) := by
    have h1 : k + 1 = (k - 1) + 2 := by omega
    have h2 : (k - 1) + 1 = k := by omega
    rw [h1, fib_step, h2]
  have h := Z_fib_add hk (r := Nat.fib (k - 1) - 1) (by omega)
  have h1 : Nat.fib k + (Nat.fib (k - 1) - 1) = Nat.fib (k + 1) - 1 := by omega
  have h2 : Nat.fib (k - 1) - 1 + 1 = Nat.fib (k - 1) := by omega
  rw [h1, h2] at h
  exact h

private lemma G_lucas_add {m r : ℕ} (hm : 2 ≤ m) (hr : r < L (m - 1)) :
    lucasTotal (L m + r) = lucasTotal (L m - 1) + (r + 1) + lucasTotal r := by
  have hLmpos : 0 < L m := lucas_pos m
  rw [lucasTotal_eq_sum, lucasTotal_eq_sum, lucasTotal_eq_sum]
  have h1 : L m + r + 1 = L m + (r + 1) := by omega
  have h2 : L m - 1 + 1 = L m := by omega
  rw [h1, h2, Finset.sum_range_add]
  have hsum : ∑ j ∈ Finset.range (r + 1), g (L m + j) =
      (r + 1) + ∑ j ∈ Finset.range (r + 1), g j := by
    calc
      ∑ j ∈ Finset.range (r + 1), g (L m + j)
        = ∑ j ∈ Finset.range (r + 1), (1 + g j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < r + 1 := Finset.mem_range.mp hj
          exact g_lucas_add hm (by omega)
      _ = (∑ _j ∈ Finset.range (r + 1), 1) + ∑ j ∈ Finset.range (r + 1), g j :=
          Finset.sum_add_distrib
      _ = (r + 1) + ∑ j ∈ Finset.range (r + 1), g j := by simp
  omega

private lemma G_lucas_pred_succ {m : ℕ} (hm : 2 ≤ m) :
    lucasTotal (L (m + 1) - 1) =
      lucasTotal (L m - 1) + L (m - 1) + lucasTotal (L (m - 1) - 1) := by
  have hLm1pos : 0 < L (m - 1) := lucas_pos (m - 1)
  have hLsucc : L (m + 1) = L m + L (m - 1) := by
    have h1 : m + 1 = (m - 1) + 2 := by omega
    have h2 : (m - 1) + 1 = m := by omega
    rw [h1, lucas_step, h2]
  have h := G_lucas_add hm (r := L (m - 1) - 1) (by omega)
  have h1 : L m + (L (m - 1) - 1) = L (m + 1) - 1 := by omega
  have h2 : L (m - 1) - 1 + 1 = L (m - 1) := by omega
  rw [h1, h2] at h
  exact h

private lemma Z_lucas_pred {m : ℕ} (hm : 3 ≤ m) :
    fibonacciTotal (L m - 1) =
      fibonacciTotal (Nat.fib (m + 1) - 1) + Nat.fib (m - 1) + fibonacciTotal (Nat.fib (m - 1) - 1) := by
  have hLm : L m = Nat.fib (m + 1) + Nat.fib (m - 1) := lucas_eq_fib_add m (by omega)
  have hFm1pos : 0 < Nat.fib (m - 1) := Nat.fib_pos.mpr (by omega)
  have hlt : Nat.fib (m - 1) - 1 < Nat.fib m := by
    have := Nat.fib_mono (show m - 1 ≤ m by omega)
    omega
  have h := Z_fib_add (k := m + 1) (r := Nat.fib (m - 1) - 1) (by omega) (by simpa using hlt)
  have h1 : Nat.fib (m + 1) + (Nat.fib (m - 1) - 1) = L m - 1 := by omega
  have h2 : Nat.fib (m - 1) - 1 + 1 = Nat.fib (m - 1) := by omega
  rw [h1, h2] at h
  exact h

private lemma Z_eq_G_at_lucas_pred :
    ∀ m : ℕ, 1 ≤ m → lucasTotal (L m - 1) = fibonacciTotal (L m - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    obtain ⟨z0, _, z2, z3, _, _, z6, _, _, _, _, _, _, _, _, _, _, _⟩ := Z_small_vals
    match m with
    | 0 => omega
    | 1 =>
      have hG : lucasTotal (L 1 - 1) = 0 := by decide
      have hL : L 1 - 1 = 0 := by decide
      rw [hG, hL, z0]
    | 2 =>
      have hG : lucasTotal (L 2 - 1) = 2 := by decide
      have hL : L 2 - 1 = 2 := by decide
      rw [hG, hL, z2]
    | 3 =>
      have hG : lucasTotal (L 3 - 1) = 3 := by decide
      have hL : L 3 - 1 = 3 := by decide
      rw [hG, hL, z3]
    | 4 =>
      have hG : lucasTotal (L 4 - 1) = 8 := by decide
      have hL : L 4 - 1 = 6 := by decide
      rw [hG, hL, z6]
    | k + 5 =>
      have hG := G_lucas_pred_succ (m := k + 4) (by omega)
      have ih1 := ih (k + 4) (by omega) (by omega)
      have ih2 := ih (k + 3) (by omega) (by omega)
      have hG' : lucasTotal (L (k + 5) - 1) =
          lucasTotal (L (k + 4) - 1) + L (k + 3) + lucasTotal (L (k + 3) - 1) := by
        simpa using hG
      rw [hG', ih1, ih2]
      have hZ5 : fibonacciTotal (L (k + 5) - 1) =
          fibonacciTotal (Nat.fib (k + 6) - 1) + Nat.fib (k + 4) + fibonacciTotal (Nat.fib (k + 4) - 1) := by
        simpa using Z_lucas_pred (m := k + 5) (by omega)
      have hZ4 : fibonacciTotal (L (k + 4) - 1) =
          fibonacciTotal (Nat.fib (k + 5) - 1) + Nat.fib (k + 3) + fibonacciTotal (Nat.fib (k + 3) - 1) := by
        simpa using Z_lucas_pred (m := k + 4) (by omega)
      have hZ3 : fibonacciTotal (L (k + 3) - 1) =
          fibonacciTotal (Nat.fib (k + 4) - 1) + Nat.fib (k + 2) + fibonacciTotal (Nat.fib (k + 2) - 1) := by
        simpa using Z_lucas_pred (m := k + 3) (by omega)
      have hF6 : fibonacciTotal (Nat.fib (k + 6) - 1) =
          fibonacciTotal (Nat.fib (k + 5) - 1) + Nat.fib (k + 4) + fibonacciTotal (Nat.fib (k + 4) - 1) := by
        simpa using Z_fib_pred_succ (k := k + 5) (by omega)
      have hF5 : fibonacciTotal (Nat.fib (k + 5) - 1) =
          fibonacciTotal (Nat.fib (k + 4) - 1) + Nat.fib (k + 3) + fibonacciTotal (Nat.fib (k + 3) - 1) := by
        simpa using Z_fib_pred_succ (k := k + 4) (by omega)
      have hF4' : fibonacciTotal (Nat.fib (k + 4) - 1) =
          fibonacciTotal (Nat.fib (k + 3) - 1) + Nat.fib (k + 2) + fibonacciTotal (Nat.fib (k + 2) - 1) := by
        simpa using Z_fib_pred_succ (k := k + 3) (by omega)
      have hL3 : L (k + 3) = Nat.fib (k + 4) + Nat.fib (k + 2) := by
        simpa using lucas_eq_fib_add (k + 3) (by omega)
      have hf4 : Nat.fib (k + 4) = Nat.fib (k + 3) + Nat.fib (k + 2) := fib_step (k + 2)
      omega

private lemma Z_fib_block2 :
    ∀ k : ℕ, 2 ≤ k → ∀ s : ℕ, s < Nat.fib (k + 1) →
      fibonacciTotal (Nat.fib k + s) ≤ Nat.fib k + fibonacciTotal (Nat.fib k - 1) + fibonacciTotal s := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk s hs
    by_cases hbase : k ≤ 3
    · obtain ⟨z0, z1, z2, z3, z4, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := Z_small_vals
      interval_cases k
      · have hf3 : Nat.fib 3 = 2 := by decide
        have hf2 : Nat.fib 2 = 1 := by decide
        have hs' : s < 2 := by simpa [hf3] using hs
        rw [hf2]
        interval_cases s <;> simp [z0, z1, z2]
      · have hf4 : Nat.fib 4 = 3 := by decide
        have hf3 : Nat.fib 3 = 2 := by decide
        have hs' : s < 3 := by simpa [hf4] using hs
        rw [hf3]
        interval_cases s <;> simp [z0, z1, z2, z3, z4]
    · have hk4 : 4 ≤ k := by omega
      have hFk_rec : Nat.fib k = Nat.fib (k - 1) + Nat.fib (k - 2) := by
        have hstep := fib_step (k - 2)
        have h1 : k - 2 + 2 = k := by omega
        have h2 : k - 2 + 1 = k - 1 := by omega
        rwa [h1, h2] at hstep
      have hFk1_rec : Nat.fib (k + 1) = Nat.fib k + Nat.fib (k - 1) := by
        have h1 : k + 1 = (k - 1) + 2 := by omega
        have h2 : (k - 1) + 1 = k := by omega
        rw [h1, fib_step, h2]
      by_cases h1 : s < Nat.fib (k - 1)
      · rw [Z_fib_add hk h1]
        omega
      · by_cases h2 : s < Nat.fib k
        · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show Nat.fib (k - 1) ≤ s by omega)
          have hu : u < Nat.fib (k - 2) := by omega
          have hu' : u < Nat.fib k := by omega
          have hL : Nat.fib k + (Nat.fib (k - 1) + u) = Nat.fib (k + 1) + u := by omega
          rw [hL]
          have hZL := Z_fib_add (k := k + 1) (r := u) (by omega) (by simpa using hu')
          have hZpred := Z_fib_pred_succ hk
          have hZR := Z_fib_add (k := k - 1) (r := u) (by omega) (by
            have : k - 1 - 1 = k - 2 := by omega
            rw [this]; exact hu)
          omega
        · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show Nat.fib k ≤ s by omega)
          have hv : v < Nat.fib (k - 1) := by omega
          have hL : Nat.fib k + (Nat.fib k + v) = Nat.fib (k + 1) + (Nat.fib (k - 2) + v) := by omega
          have hlt : Nat.fib (k - 2) + v < Nat.fib k := by omega
          rw [hL]
          have hZL := Z_fib_add (k := k + 1) (r := Nat.fib (k - 2) + v) (by omega) (by simpa using hlt)
          have hZpred1 := Z_fib_pred_succ hk
          have hZpred2 := Z_fib_pred_succ (k := k - 1) (by omega)
          have hZR := Z_fib_add hk hv
          have hih := ih (k - 2) (by omega) (by omega) v (by
            have : k - 2 + 1 = k - 1 := by omega
            rw [this]; exact hv)
          have hsub1 : k - 1 + 1 = k := by omega
          have hsub2 : k - 1 - 1 = k - 2 := by omega
          rw [hsub1, hsub2] at hZpred2
          omega

private lemma lucasTotal_le_fibonacciTotal : ∀ n : ℕ, lucasTotal n ≤ fibonacciTotal n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hsmall : n < 18
    · obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17⟩ := Z_small_vals
      interval_cases n
      · rw [z0]; decide
      · rw [z1]; decide
      · rw [z2]; decide
      · rw [z3]; decide
      · rw [z4]; decide
      · rw [z5]; decide
      · rw [z6]; decide
      · rw [z7]; decide
      · rw [z8]; decide
      · rw [z9]; decide
      · rw [z10]; decide
      · rw [z11]; decide
      · rw [z12]; decide
      · rw [z13]; decide
      · rw [z14]; decide
      · rw [z15]; decide
      · rw [z16]; decide
      · rw [z17]; decide
    · have hex : ∃ m : ℕ, 6 ≤ m ∧ L m ≤ n ∧ n < L (m + 1) := by
        have hfind : ∀ k : ℕ, 6 ≤ k → n < L k → ∃ m : ℕ, 6 ≤ m ∧ L m ≤ n ∧ n < L (m + 1) := by
          intro k
          induction k with
          | zero => intro h; omega
          | succ k ihk =>
            intro hk hlt
            by_cases hk6 : 6 ≤ k
            · by_cases hle : L k ≤ n
              · exact ⟨k, hk6, hle, hlt⟩
              · exact ihk hk6 (by omega)
            · have hk5 : k = 5 := by omega
              subst hk5
              have hL6 : L (5 + 1) = 18 := by decide
              omega
        exact hfind (n + 2) (by omega) (lt_lucas_add_two n)
      obtain ⟨m, hm6, hLm_le, hn_lt⟩ := hex
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hLm_le
      have hLsucc : L (m + 1) = L m + L (m - 1) := by
        have h1 : m + 1 = (m - 1) + 2 := by omega
        have h2 : (m - 1) + 1 = m := by omega
        rw [h1, lucas_step, h2]
      have hr_lt : r < L (m - 1) := by omega
      have hLm_eq : L m = Nat.fib (m + 1) + Nat.fib (m - 1) := lucas_eq_fib_add m (by omega)
      have hLm1_eq : L (m - 1) = Nat.fib m + Nat.fib (m - 2) := by
        have := lucas_eq_fib_add (m - 1) (by omega)
        have h1 : m - 1 + 1 = m := by omega
        have h2 : m - 1 - 1 = m - 2 := by omega
        rw [h1, h2] at this
        exact this
      have hFm_rec : Nat.fib m = Nat.fib (m - 1) + Nat.fib (m - 2) := by
        have hstep := fib_step (m - 2)
        have h1 : m - 2 + 2 = m := by omega
        have h2 : m - 2 + 1 = m - 1 := by omega
        rwa [h1, h2] at hstep
      have hFm1_rec : Nat.fib (m + 1) = Nat.fib m + Nat.fib (m - 1) := by
        have h1 : m + 1 = (m - 1) + 2 := by omega
        have h2 : (m - 1) + 1 = m := by omega
        rw [h1, fib_step, h2]
      have hFm2_rec : Nat.fib (m + 2) = Nat.fib (m + 1) + Nat.fib m := fib_step m
      have hG := G_lucas_add (m := m) (r := r) (by omega) hr_lt
      have hZG_m := Z_eq_G_at_lucas_pred m (by omega)
      have hZLm := Z_lucas_pred (m := m) (by omega)
      have hZpred : fibonacciTotal (Nat.fib (m + 2) - 1) =
          fibonacciTotal (Nat.fib (m + 1) - 1) + Nat.fib m + fibonacciTotal (Nat.fib m - 1) := by
        simpa using Z_fib_pred_succ (k := m + 1) (by omega)
      have hZpred_m' : fibonacciTotal (Nat.fib m - 1) =
          fibonacciTotal (Nat.fib (m - 1) - 1) + Nat.fib (m - 2) + fibonacciTotal (Nat.fib (m - 2) - 1) := by
        have := Z_fib_pred_succ (k := m - 1) (by omega)
        have ha : m - 1 + 1 = m := by omega
        have hb : m - 1 - 1 = m - 2 := by omega
        rw [ha, hb] at this
        exact this
      by_cases hb1 : r < Nat.fib (m - 2)
      · have h1 : L m + r = Nat.fib (m + 1) + (Nat.fib (m - 1) + r) := by omega
        have hlt1 : Nat.fib (m - 1) + r < Nat.fib m := by omega
        have hZ1 := Z_fib_add (k := m + 1) (r := Nat.fib (m - 1) + r) (by omega) (by simpa using hlt1)
        have hZ2 := Z_fib_add (k := m - 1) (r := r) (by omega) (by
          have : m - 1 - 1 = m - 2 := by omega
          rw [this]; exact hb1)
        have hih := ih r (by omega)
        rw [← h1] at hZ1
        omega
      · by_cases hb2 : r < Nat.fib m
        · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show Nat.fib (m - 2) ≤ r by omega)
          have hs : s < Nat.fib (m - 1) := by omega
          have hs' : s < Nat.fib (m + 1) := by omega
          have h1 : L m + (Nat.fib (m - 2) + s) = Nat.fib (m + 2) + s := by omega
          have hZ1 := Z_fib_add (k := m + 2) (r := s) (by omega) (by simpa using hs')
          have hih := ih (Nat.fib (m - 2) + s) (by omega)
          have hblk2 := Z_fib_block2 (k := m - 2) (by omega) s (by
            have : m - 2 + 1 = m - 1 := by omega
            rw [this]; exact hs)
          rw [← h1] at hZ1
          omega
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show Nat.fib m ≤ r by omega)
          have ht : t < Nat.fib (m - 2) := by omega
          have h1 : L m + (Nat.fib m + t) = Nat.fib (m + 2) + (Nat.fib (m - 1) + t) := by omega
          have hlt2 : Nat.fib (m - 1) + t < Nat.fib (m + 1) := by omega
          have hZ1 := Z_fib_add (k := m + 2) (r := Nat.fib (m - 1) + t) (by omega) (by simpa using hlt2)
          have hZ2 := Z_fib_add (k := m - 1) (r := t) (by omega) (by
            have : m - 1 - 1 = m - 2 := by omega
            rw [this]; exact ht)
          have ht' : t < Nat.fib (m - 1) := lt_of_lt_of_le ht (Nat.fib_mono (by omega))
          have hZFmt := Z_fib_add (k := m) (r := t) (by omega) ht'
          have hih := ih (Nat.fib m + t) (by omega)
          rw [← h1] at hZ1
          omega

end OMA.S_oeis_a214979_Proof

open OMA.S_oeis_a214979 OMA.S_oeis_a214979_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a214979.main := by
  refine ⟨lucasTotal_le_fibonacciTotal, ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro a
  refine ⟨lucas (a + 3) - 1, ?_, ?_⟩
  · refine ⟨?_, Z_eq_G_at_lucas_pred (a + 3) (by omega)⟩
    have hlt := lt_lucas_add_two (a + 1)
    change a + 1 < lucas (a + 3) at hlt
    omega
  · have hlt := lt_lucas_add_two (a + 1)
    change a + 1 < lucas (a + 3) at hlt
    omega

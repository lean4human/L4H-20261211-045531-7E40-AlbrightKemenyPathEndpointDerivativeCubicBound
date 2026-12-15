import Mathlib

open scoped BigOperators

private noncomputable def bilinearSum {n : ℕ} (u v : Fin n → ℝ)
    (X : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * X i j * v j

private theorem bilinearSum_le {n : ℕ} (u v : Fin n → ℝ) (X : Fin n → Fin n → ℝ)
    (B : ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hX : ∀ i j, X i j ≤ B) :
    bilinearSum u v X ≤ ((∑ i, u i) * B) * (∑ j, v j) := by
  calc
    bilinearSum u v X ≤ ∑ i, ∑ j, u i * B * v j := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hX i j) (hu i)) (hv j)
    _ = ((∑ i, u i) * B) * (∑ j, v j) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

private theorem bilinearSum_nonneg {n : ℕ} (u v : Fin n → ℝ) (X : Fin n → Fin n → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hX : ∀ i j, 0 ≤ X i j) :
    0 ≤ bilinearSum u v X := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hu i) (hX i j)) (hv j)

noncomputable def groundedDerivative {n : ℕ} (d h p : Fin n → ℝ)
    (X : Fin n → Fin n → ℝ) : ℝ :=
  let M := ∑ i, d i
  let H := ∑ i, h i
  let S := ∑ i, d i * p i
  (∑ i, h i * X i i) - (∑ i, d i * p i ^ 2) -
    (bilinearSum h d X + bilinearSum d h X) / M + S ^ 2 / M +
    (bilinearSum d d X) / M ^ 2 * H

theorem groundedDerivative_cubic_bound {n : ℕ} (hn : 1 ≤ n)
    (d h p : Fin n → ℝ) (X : Fin n → Fin n → ℝ)
    (hd₀ : ∀ i, 0 < d i) (hd₂ : ∀ i, d i ≤ 2)
    (hh₀ : ∀ i, 0 ≤ h i) (hh₁ : ∀ i, h i ≤ 1)
    (hp₀ : ∀ i, 0 ≤ p i) (hpN : ∀ i, p i ≤ n)
    (hX₀ : ∀ i j, 0 ≤ X i j) (hXN : ∀ i j, X i j ≤ n) :
    |groundedDerivative d h p X| ≤ 8 * (n : ℝ)^3 := by
  let N : ℝ := n
  let M := ∑ i, d i
  let H := ∑ i, h i
  let S := ∑ i, d i * p i
  let A := ∑ i, h i * X i i
  let B := ∑ i, d i * p i ^ 2
  let E := bilinearSum h d X + bilinearSum d h X
  let U := bilinearSum d d X
  change |A - B - E / M + S ^ 2 / M + U / M ^ 2 * H| ≤ 8 * N ^ 3
  have hN : 1 ≤ N := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast hn
  have hN₀ : 0 ≤ N := by linarith
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hM : 0 < M := Finset.sum_pos (fun i _ => hd₀ i) Finset.univ_nonempty
  have hM₂ : M ≤ 2 * N := by
    calc
      M ≤ ∑ _ : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ => hd₂ i
      _ = 2 * N := by simp [N, mul_comm]
  have hH₀ : 0 ≤ H := Finset.sum_nonneg fun i _ => hh₀ i
  have hH₁ : H ≤ N := by
    calc
      H ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hh₁ i
      _ = N := by simp [N]
  have hA₀ : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hh₀ i) (hX₀ i i)
  have hA₁ : A ≤ N ^ 2 := by
    calc
      A ≤ ∑ i, h i * N := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hXN i i) (hh₀ i)
      _ = H * N := (Finset.sum_mul ..).symm
      _ ≤ N ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hH₁ hN₀
  have hB₀ : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (hd₀ i).le (sq_nonneg _)
  have hB₁ : B ≤ 2 * N ^ 3 := by
    calc
      B ≤ ∑ i, d i * N ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp₀ i) (hpN i) 2) (hd₀ i).le
      _ = M * N ^ 2 := (Finset.sum_mul ..).symm
      _ ≤ (2 * N) * N ^ 2 := mul_le_mul_of_nonneg_right hM₂ (sq_nonneg _)
      _ = 2 * N ^ 3 := by ring
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (hd₀ i).le (hp₀ i)
  have hS₁ : S ≤ M * N := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpN i) (hd₀ i).le
  have hS₂ : S ^ 2 / M ≤ 2 * N ^ 3 := by
    apply (div_le_iff₀ hM).2
    calc
      S ^ 2 ≤ (M * N) ^ 2 := pow_le_pow_left₀ hS₀ hS₁ 2
      _ = M * N ^ 2 * M := by ring
      _ ≤ ((2 * N) * N ^ 2) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM₂ (sq_nonneg _)) hM.le
      _ = (2 * N ^ 3) * M := by ring
  have hd : ∀ i, 0 ≤ d i := fun i => (hd₀ i).le
  have hE₀ : 0 ≤ E := add_nonneg
    (bilinearSum_nonneg h d X hh₀ hd hX₀) (bilinearSum_nonneg d h X hd hh₀ hX₀)
  have hE₁ : E / M ≤ 2 * N ^ 2 := by
    apply (div_le_iff₀ hM).2
    calc
      E ≤ H * N * M + M * N * H := add_le_add
        (bilinearSum_le h d X N hh₀ hd hXN) (bilinearSum_le d h X N hd hh₀ hXN)
      _ = 2 * H * (N * M) := by ring
      _ ≤ 2 * N * (N * M) := by gcongr
      _ = (2 * N ^ 2) * M := by ring
  have hU₀ : 0 ≤ U := bilinearSum_nonneg d d X hd hd hX₀
  have hU₁ : U / M ^ 2 ≤ N := by
    apply (div_le_iff₀ (pow_pos hM 2)).2
    calc
      U ≤ M * N * M := bilinearSum_le d d X N hd hd hXN
      _ = N * M ^ 2 := by ring
  have hU₂ : U / M ^ 2 * H ≤ N ^ 2 := by
    calc
      U / M ^ 2 * H ≤ N * N := mul_le_mul hU₁ hH₁ hH₀ hN₀
      _ = N ^ 2 := by ring
  have hN₂ : N ^ 2 ≤ N ^ 3 := calc
    N ^ 2 = N ^ 2 * 1 := by ring
    _ ≤ N ^ 2 * N := mul_le_mul_of_nonneg_left hN (sq_nonneg _)
    _ = N ^ 3 := by ring
  have hEdiv₀ := div_nonneg hE₀ hM.le
  have hSdiv₀ := div_nonneg (sq_nonneg S) hM.le
  have hUdiv₀ := mul_nonneg (div_nonneg hU₀ (sq_nonneg M)) hH₀
  rw [abs_le]
  constructor <;> linarith

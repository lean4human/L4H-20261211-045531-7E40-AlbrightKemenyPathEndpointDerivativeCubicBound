import Target
import GroundedPath
import DerivativeBound
import KemenyProof

open Matrix

private theorem derivative_formula {n : ℕ} (d h p : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (hM : (∑ i, d i) ≠ 0) :
    KemenyProof.weightedGreenDerivative d h p X = groundedDerivative d h p X := by
  have htrace : (∑ i, (h i * X i i + d i * (-(p i * p i)))) =
      (∑ i, h i * X i i) - (∑ i, d i * p i ^ 2) := by
    simp only [mul_neg, ← pow_two, ← sub_eq_add_neg, Finset.sum_sub_distrib]
  have hproduct : (∑ i, ∑ j, (d i * p i) * (d j * p j)) = (∑ i, d i * p i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hnum : (∑ i, ∑ j, ((h i * X i j + d i * (-(p i * p j))) * d j +
        (d i * X i j) * h j)) =
      (∑ i, ∑ j, h i * X i j * d j) + (∑ i, ∑ j, d i * X i j * h j) -
        (∑ i, d i * p i) ^ 2 := by
    rw [← hproduct]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold KemenyProof.weightedGreenDerivative groundedDerivative
  rw [htrace, hnum]
  change _ = (∑ i, h i * X i i) - (∑ i, d i * p i ^ 2) -
      ((∑ i, ∑ j, h i * X i j * d j) + (∑ i, ∑ j, d i * X i j * h j)) / (∑ i, d i) +
      (∑ i, d i * p i) ^ 2 / (∑ i, d i) + (∑ i, ∑ j, d i * X i j * d j) / (∑ i, d i)^2 * (∑ i, h i)
  field_simp
  ring

private theorem path_degree_le_two {n : ℕ} (i : Fin n) :
    (∑ k, (SimpleGraph.pathGraph n).adjMatrix ℝ i k) ≤ 2 := by
  simpa using (show (∑ k : Fin n,
      (SimpleGraph.pathGraph n).adjMatrix ℝ i k * (fun _ : ℕ => (1 : ℝ)) k.val) ≤ 2 from by
    rw [pathGraph_adjacency_sum i (fun _ => (1 : ℝ))]
    split_ifs <;> norm_num)

private theorem edge_degree_mem_unit {n : ℕ} (a b : Fin n) (hab : a ≠ b) (i : Fin n) :
    0 ≤ KemenyProof.edgeDegrees a b i ∧ KemenyProof.edgeDegrees a b i ≤ 1 := by
  unfold KemenyProof.edgeDegrees
  by_cases hia : i = a
  · subst i
    simp [hab]
  · by_cases hib : i = b
    · subst i
      simp [hab.symm]
    · simp [hia, hib]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  refine ⟨8, 3, by norm_num, le_rfl, ?_⟩
  intro n hn _
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let d (i : Fin n) := ∑ k, (SimpleGraph.pathGraph n).adjMatrix ℝ i k
  let p (i : Fin n) : ℝ := i.val
  let X : Matrix (Fin n) (Fin n) ℝ := fun i j => (min i.val j.val : ℕ)
  let h := KemenyProof.edgeDegrees a b
  have hn₂ : 2 ≤ n := by omega
  have hX := pathGraph_grounded_green hn₂
  obtain ⟨hLp, hbX, hbp⟩ := pathGraph_grounded_voltage hn₂
  have hd (i : Fin n) : 0 < d i := pathGraph_degree_positive hn₂ i
  let : Nonempty (Fin n) := ⟨a⟩
  have hM : (∑ i, d i) ≠ 0 := (Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty).ne'
  have hD := KemenyProof.kemeny_edge_hasDerivAt (SimpleGraph.pathGraph n) a b d p X
    ((n - 1 : ℕ) : ℝ) hd (fun _ => rfl) hX hLp hbX hbp
  change HasDerivAt _ (KemenyProof.weightedGreenDerivative d h p X) 0 at hD
  rw [derivative_formula d h p X hM] at hD
  refine ⟨groundedDerivative d h p X, hD, ?_⟩
  have hab : a ≠ b := by
    intro e
    have he := congrArg Fin.val e
    change 0 = n - 1 at he
    omega
  apply groundedDerivative_cubic_bound (by omega) d h p X hd path_degree_le_two
    (fun i => (edge_degree_mem_unit a b hab i).1) (fun i => (edge_degree_mem_unit a b hab i).2)
  · intro i
    exact Nat.cast_nonneg _
  · intro i
    change (i.val : ℝ) ≤ (n : ℝ)
    exact_mod_cast i.isLt.le
  · intro i j
    exact Nat.cast_nonneg _
  · intro i j
    change (↑(min i.val j.val) : ℝ) ≤ (n : ℝ)
    exact_mod_cast le_trans (min_le_left i.val j.val) i.isLt.le

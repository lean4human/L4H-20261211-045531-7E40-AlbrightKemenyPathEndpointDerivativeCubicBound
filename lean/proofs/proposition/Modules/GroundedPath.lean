import Mathlib

open scoped BigOperators

theorem pathGraph_adjacency_sum {n : ℕ} (i : Fin n) (f : ℕ → ℝ) :
    ∑ k : Fin n, (SimpleGraph.pathGraph n).adjMatrix ℝ i k * f k.val =
      (if i.val + 1 < n then f (i.val + 1) else 0) +
      (if 0 < i.val then f (i.val - 1) else 0) := by
  classical
  have hsplit (k : Fin n) :
      (SimpleGraph.pathGraph n).adjMatrix ℝ i k * f k.val =
        (if i.val + 1 = k.val then f k.val else 0) +
        (if k.val + 1 = i.val then f k.val else 0) := by
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
    by_cases h₁ : i.val + 1 = k.val <;> by_cases h₂ : k.val + 1 = i.val
    · omega
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · let j : Fin n := ⟨i.val + 1, h⟩
      rw [Finset.sum_eq_single j]
      · simp [j]
      · intro k _ hk
        have hne : i.val + 1 ≠ k.val := fun hEq => hk (Fin.ext hEq.symm)
        simp [hne]
      · simp
    · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by have := k.isLt; omega)
  · split_ifs with h
    · let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hj : j.val + 1 = i.val := by dsimp [j]; omega
      rw [Finset.sum_eq_single j]
      · simp [hj, j]
      · intro k _ hk
        have hne : k.val + 1 ≠ i.val := fun heq => hk (Fin.ext (by omega))
        simp [hne]
      · simp
    · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)

theorem pathGraph_degree_positive {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    0 < ∑ k, (SimpleGraph.pathGraph n).adjMatrix ℝ i k := by
  simpa using (show 0 < ∑ k : Fin n,
      (SimpleGraph.pathGraph n).adjMatrix ℝ i k * (fun _ : ℕ => (1 : ℝ)) k.val from by
    rw [pathGraph_adjacency_sum i (fun _ => (1 : ℝ))]
    have hi := i.isLt
    split_ifs <;> norm_num
    omega)

theorem pathGraph_grounded_green {n : ℕ} (hn : 2 ≤ n) :
    let A := (SimpleGraph.pathGraph n).adjMatrix ℝ
    let d := fun i : Fin n => ∑ k, A i k
    let X : Matrix (Fin n) (Fin n) ℝ := fun i j => (min i.val j.val : ℕ)
    let a : Fin n := ⟨0, by omega⟩
    (Matrix.diagonal d - A) * X =
      1 - Matrix.vecMulVec (Pi.single a 1) (fun _ => 1) := by
  classical
  intro A d X a
  rw [sub_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, mul_one, Pi.single_apply]
  change (∑ k : Fin n, A i k) * (↑(min i.val j.val) : ℝ) -
      (∑ k : Fin n, A i k * (↑(min k.val j.val) : ℝ)) =
      (if i = j then 1 else 0) - (if i = a then 1 else 0)
  have hdi : (∑ k : Fin n, A i k) =
      (if i.val + 1 < n then (1 : ℝ) else 0) + (if 0 < i.val then 1 else 0) := by
    simpa only [mul_one] using pathGraph_adjacency_sum i (fun _ => 1)
  have hai := pathGraph_adjacency_sum i (fun k => (min k j.val : ℕ))
  change (∑ k : Fin n, A i k * (↑(min k.val j.val) : ℝ)) = _ at hai
  rw [hdi, hai]
  have hi := i.isLt
  have hj := j.isLt
  have hz : i = a ↔ i.val = 0 :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext (by simpa using h)⟩
  have he : i = j ↔ i.val = j.val :=
    ⟨fun h => congrArg Fin.val h, Fin.ext⟩
  simp only [hz, he]
  by_cases hleft : i.val = 0
  · have hn1 : 1 < n := by omega
    by_cases e : j.val = 0
    · simp [hleft, e]
    · have hmin : min 1 j.val = 1 := min_eq_left (by omega)
      simp [hleft, hn1, e, hmin, eq_comm]
  · have hback : 0 < i.val := by omega
    by_cases hforward : i.val + 1 < n
    · by_cases hEq : i.val = j.val
      · have hlow : min (i.val - 1) j.val = i.val - 1 := min_eq_left (by omega)
        have hhigh : min (i.val + 1) j.val = i.val := by
          rw [min_eq_right (by omega), hEq]
        have hsub := Nat.cast_sub (R := ℝ) (show 1 ≤ i.val by omega)
        rw [ite_eq_left hforward, ite_eq_left hback, ite_eq_left hforward, ite_eq_left hback,
          ite_eq_left hEq, ite_eq_right hleft, hlow, hhigh, min_eq_left hEq.le, hsub]
        ring
      · by_cases hlt : i.val < j.val
        · have h₁ : min i.val j.val = i.val := min_eq_left (by omega)
          have h₂ : min (i.val - 1) j.val = i.val - 1 := min_eq_left (by omega)
          have h₃ : min (i.val + 1) j.val = i.val + 1 := min_eq_left (by omega)
          rw [ite_eq_left hforward, ite_eq_left hback, ite_eq_left hforward, ite_eq_left hback, ite_eq_right hEq,
            ite_eq_right hleft, h₁, h₂, h₃, Nat.cast_sub (by omega)]
          push_cast
          ring
        · have h₁ : min i.val j.val = j.val := min_eq_right (by omega)
          have h₂ : min (i.val - 1) j.val = j.val := min_eq_right (by omega)
          have h₃ : min (i.val + 1) j.val = j.val := min_eq_right (by omega)
          simp [hforward, hback, hleft, hEq, h₁, h₂, h₃]
          ring
    · by_cases hEq : i.val = j.val
      · have hlow : min (i.val - 1) j.val = i.val - 1 := min_eq_left (by omega)
        rw [ite_eq_right hforward, ite_eq_left hback, ite_eq_right hforward, ite_eq_left hback, ite_eq_left hEq,
          ite_eq_right hleft, hlow, min_eq_left (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      · have h₁ : min i.val j.val = j.val := min_eq_right (by omega)
        have h₂ : min (i.val - 1) j.val = j.val := min_eq_right (by omega)
        simp [hforward, hback, hleft, hEq, h₁, h₂]

open Matrix in
theorem pathGraph_grounded_voltage {n : ℕ} (hn : 2 ≤ n) :
    let A := (SimpleGraph.pathGraph n).adjMatrix ℝ
    let d := fun i : Fin n => ∑ k, A i k
    let X : Matrix (Fin n) (Fin n) ℝ := fun i j => (min i.val j.val : ℕ)
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    let p : Fin n → ℝ := fun i => i.val
    let w := Finset.weightedVSubVSubWeights ℝ a b
    (diagonal d - A) *ᵥ p = -w ∧ w ᵥ* X = -p ∧ w ⬝ᵥ p = -((n - 1 : ℕ) : ℝ) := by
  classical
  intro A d X a b p w
  have hX := pathGraph_grounded_green hn
  change (diagonal d - A) * X = 1 - vecMulVec (Pi.single a 1) (fun _ => 1) at hX
  have hcol (i : Fin n) : X i b = p i := by
    change (↑(min i.val (n - 1)) : ℝ) = i.val
    rw [min_eq_left (by have := i.isLt; omega)]
  have hrow (i : Fin n) : X b i = p i := by
    change (↑(min (n - 1) i.val) : ℝ) = i.val
    rw [min_eq_right (by have := i.isLt; omega)]
  have hzero (i : Fin n) : X a i = 0 := by
    change (↑(min 0 i.val) : ℝ) = 0
    simp
  change (diagonal d - A) *ᵥ p = -(Pi.single a 1 - Pi.single b 1) ∧
    (Pi.single a 1 - Pi.single b 1) ᵥ* X = -p ∧
    (Pi.single a 1 - Pi.single b 1) ⬝ᵥ p = -((n - 1 : ℕ) : ℝ)
  refine ⟨?_, ?_, ?_⟩
  · funext i
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i b) hX
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hcol, Pi.single_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply] using hij
  · rw [Matrix.sub_vecMul]
    funext i
    simp [Matrix.single_vecMul, hzero, hrow]
  · rw [sub_dotProduct]
    simp [single_dotProduct, p, a, b]

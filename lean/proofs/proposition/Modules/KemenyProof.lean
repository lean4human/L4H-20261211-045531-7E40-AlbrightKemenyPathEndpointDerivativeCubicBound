/-
SPDX-License-Identifier: Apache-2.0
Adapted from the trureturing contributors' spectral and derivative lemmas.
https://github.com/the-omega-institute/trureturing/blob/53f367412a7cff3df259e11e5c0eba10a58c7eb0/D5/S3/Combinatorics/SpectralGraph/AlbrightKemenyEdgeDerivativeRefutation.lean
This file omits the finite counterexample and makes the generic derivative available to the path proof.
The mathematical definitions follow Albright, Hadaway, Pomerance, Jeffries, Lorenzen and Nix, arXiv:2211.01495v2.
-/

import Mathlib
namespace KemenyProof
open scoped BigOperators Topology
section
open Matrix
variable {n : ℕ}
/-- `A(t) = A + tB`: the adjacency matrix of `G` with the weight of `{a, b}` raised by `t` (Section 2, `B` the symmetric
indicator of the single edge or non-edge `{a, b}`). -/
noncomputable def paramAdj (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : Fin n) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ + t • (Matrix.single a b 1 + Matrix.single b a 1)

/-- The normalized Laplacian `L = I − D^{−1/2} A D^{−1/2}` of a weighted adjacency matrix, `D` the diagonal matrix of
weighted degrees `d_i = Σ_j A_{ij}`. -/
noncomputable def normLap (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of fun i j => A i j / (Real.sqrt (∑ k, A i k) * Real.sqrt (∑ k, A j k))

/-- Kemeny's graph invariant `K = Σ_{λ_L ≠ 0} 1/λ_L`, the sum over the nonzero eigenvalues of the normalized Laplacian with
multiplicity (the roots of its characteristic polynomial; for a symmetric real matrix it splits over `ℝ`). -/
noncomputable def kemeny (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (((normLap A).charpoly.roots.filter (· ≠ 0)).map (·⁻¹)).sum
end
open Matrix

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def reciprocalRoots (L : Matrix ι ι ℝ) : ℝ :=
  ((L.charpoly.roots.filter (· ≠ 0)).map (·⁻¹)).sum

private theorem sum_filter_inv (s : Multiset ℝ) :
    ((s.filter (· ≠ 0)).map (·⁻¹)).sum = (s.map (·⁻¹)).sum := by
  have h := Multiset.sum_filter_add_sum_filter_not
    (s := s.map (·⁻¹)) (fun x : ℝ => x ≠ 0)
  have hz : (((s.map (·⁻¹)).filter fun x => ¬ x ≠ 0)).sum = 0 :=
    Multiset.sum_eq_zero (fun x hx => not_ne_iff.mp (Multiset.mem_filter.mp hx).2)
  rw [hz, add_zero] at h
  simpa only [Multiset.filter_map, Function.comp_def, ne_eq, inv_eq_zero] using h

theorem reciprocalRoots_eq_sum (L : Matrix ι ι ℝ) (hL : L.IsHermitian) :
    reciprocalRoots L = ∑ i, (hL.eigenvalues i)⁻¹ := by
  classical
  rw [reciprocalRoots, sum_filter_inv, hL.roots_charpoly_eq_eigenvalues]
  simp

/-- A spectral reciprocal trace from algebraic generalized-inverse equations. -/
theorem reciprocalRoots_eq_trace (L P T : Matrix ι ι ℝ) (hL : L.IsHermitian)
    (hLT : L * T = 1 - P) (hLP : L * P = 0) (hPT : P * T = 0) :
    reciprocalRoots L = T.trace := by
  classical
  let f := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star hL.eigenvectorUnitary)
  let e := hL.eigenvalues
  let Q := f P
  let N := f T
  have hfL : f L = diagonal e := by
    simpa [f, e] using hL.conjStarAlgAut_star_eigenvectorUnitary
  have hDN : diagonal e * N = 1 - Q := by
    simpa only [map_mul, map_sub, map_one, hfL] using congrArg f hLT
  have hDQ : diagonal e * Q = 0 := by
    simpa only [map_mul, map_zero, hfL] using congrArg f hLP
  have hQN : Q * N = 0 := by
    simpa only [map_mul, map_zero] using congrArg f hPT
  have hdiag (i : ι) : N i i = (e i)⁻¹ := by
    by_cases hi : e i = 0
    · have hrow (j : ι) : Q i j = (1 : Matrix ι ι ℝ) i j := by
        have h := congrArg (fun M : Matrix ι ι ℝ => M i j) hDN
        simp only [diagonal_mul, Matrix.sub_apply, hi, zero_mul] at h
        linarith
      have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hQN
      simp only [Matrix.mul_apply, Matrix.zero_apply] at h
      simp_rw [hrow] at h
      simpa [hi, Matrix.one_apply] using h
    · have hq : Q i i = 0 := by
        have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hDQ
        simpa [diagonal_mul, hi] using h
      have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hDN
      simp only [diagonal_mul, Matrix.sub_apply, one_apply_eq, hq, sub_zero] at h
      apply mul_left_cancel₀ hi
      simpa [hi] using h
  rw [reciprocalRoots_eq_sum L hL]
  have htr : N.trace = T.trace := trace_map f T
  rw [← htr, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => (hdiag i).symm


end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem conjugate_reciprocal_trace (H P T U V : Matrix ι ι ℝ)
    (hUV : U * V = 1) (hVU : V * U = 1)
    (hH : (U * H * V).IsHermitian)
    (hHT : H * T = 1 - P) (hHP : H * P = 0) (hPT : P * T = 0) :
    reciprocalRoots (U * H * V) = T.trace := by
  have hc (A B : Matrix ι ι ℝ) :
      (U * A * V) * (U * B * V) = U * (A * B) * V := by
    calc
      _ = U * A * (V * U) * B * V := by noncomm_ring
      _ = _ := by rw [hVU]; noncomm_ring
  have h1 : (U * H * V) * (U * T * V) = 1 - U * P * V := by
    rw [hc, hHT]
    noncomm_ring [hUV]
  have h2 : (U * H * V) * (U * P * V) = 0 := by
    rw [hc, hHP]; simp
  have h3 : (U * P * V) * (U * T * V) = 0 := by
    rw [hc, hPT]; simp
  rw [reciprocalRoots_eq_trace _ _ _ hH h1 h2 h3, Matrix.trace_mul_cycle]
  simp [← Matrix.mul_assoc, hVU]

private theorem grounded_generalized_inverse (L X D Di P E : Matrix ι ι ℝ)
    (hDiD : Di * D = 1) (hLP : L * P = 0) (hPP : P * P = P)
    (hLX : L * X = 1 - E) (hEDQ : E * D * (1 - P) = 0) :
    let H := Di * L
    let T := (1 - P) * X * D * (1 - P)
    H * T = 1 - P ∧ H * P = 0 ∧ P * T = 0 := by
  dsimp only
  have hLQ : L * (1 - P) = L := by noncomm_ring [hLP]
  have hPQ : P * (1 - P) = 0 := isIdempotentElem_iff_mul_one_sub_self.mp hPP
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = Di * (L * (1 - P)) * X * D * (1 - P) := by noncomm_ring
      _ = Di * (L * X) * D * (1 - P) := by rw [hLQ]; noncomm_ring
      _ = Di * D * (1 - P) - Di * (E * D * (1 - P)) := by rw [hLX]; noncomm_ring
      _ = _ := by rw [hDiD, hEDQ]; simp
  · rw [Matrix.mul_assoc, hLP]; simp
  · calc
      _ = (P * (1 - P)) * X * D * (1 - P) := by noncomm_ring
      _ = _ := by rw [hPQ]; simp

private theorem grounded_trace (X D P : Matrix ι ι ℝ) (hPP : P * P = P) :
    ((1 - P) * X * D * (1 - P)).trace =
      (X * D).trace - (X * D * P).trace := by
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    exact (show IsIdempotentElem P from hPP).one_sub
  calc
    _ = (X * D * (1 - P) * (1 - P)).trace := by
      calc
        _ = ((1 - P) * (X * D * (1 - P))).trace := by
          congr 1
          noncomm_ring
        _ = _ := Matrix.trace_mul_comm _ _
    _ = (X * D * (1 - P)).trace := by
      rw [Matrix.mul_assoc (X * D), hQQ]
    _ = _ := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]

private theorem edge_update_grounded (L X B W E : Matrix ι ι ℝ) (r t : ℝ)
    (hLX : L * X = 1 - E) (hLW : L * W = B * X)
    (hBW : B * W = r • (B * X)) (ht : 1 + r * t ≠ 0) :
    (L + t • B) * (X - (t / (1 + r * t)) • W) = 1 - E := by
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hLX, hLW, hBW, smul_smul]
  have h : t - t / (1 + r * t) - t * (t / (1 + r * t) * r) = 0 := by
    have hc := div_mul_cancel₀ t ht
    linear_combination -hc
  linear_combination (norm := module) h • (B * X)

end

section



private theorem normLap_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) : (normLap A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.IsSymm.ext
  intro i j
  simp only [normLap, Matrix.sub_apply, Matrix.of_apply]
  rw [hA.apply i j, mul_comm (Real.sqrt (∑ k, A j k))]
  congr 1
  simp [Matrix.one_apply, eq_comm]

private theorem normLap_similarity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (hrow : ∀ i, ∑ j, A i j = d i) :
    let U := Matrix.diagonal (fun i => Real.sqrt (d i))
    let V := Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹)
    normLap A = U * (Matrix.diagonal (fun i => (d i)⁻¹) *
      (Matrix.diagonal d - A)) * V ∧ U * V = 1 ∧ V * U = 1 := by
  dsimp only
  have hs (i) : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.2 (hd i)).ne'
  have hsq (i) : Real.sqrt (d i) ^ 2 = d i := Real.sq_sqrt (hd i).le
  have hsn (i) : Real.sqrt (d i) * (d i)⁻¹ = (Real.sqrt (d i))⁻¹ := by
    simpa only [div_eq_mul_inv] using (Real.sqrt_div_self (x := d i))
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [normLap, Matrix.sub_apply, Matrix.of_apply, hrow,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [← mul_assoc, hsn]
    by_cases hij : i = j
    · subst j
      simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      field_simp [hs i]
      nlinarith [hsq i]
    · simp only [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
      field_simp [hs i, hs j]
      <;> ring
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hs i)
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hs i)

private theorem kemeny_eq_grounded {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (root : Fin n)
    (hA : A.IsSymm) (hd : ∀ i, 0 < d i) (hrow : ∀ i, ∑ j, A i j = d i)
    (hLX : (Matrix.diagonal d - A) * X =
      1 - Matrix.vecMulVec (Pi.single root 1) (fun _ => 1)) :
    kemeny A = (∑ i, d i * X i i) -
      (d ⬝ᵥ (X *ᵥ d)) / (∑ i, d i) := by
  classical
  letI : Nonempty (Fin n) := ⟨root⟩
  let D := Matrix.diagonal d
  let Di := Matrix.diagonal (fun i => (d i)⁻¹)
  let L := D - A
  let M := ∑ i, d i
  let o : Fin n → ℝ := fun _ => 1
  let P := (1 / M) • Matrix.vecMulVec o d
  let E := Matrix.vecMulVec (Pi.single root 1) o
  let T := (1 - P) * X * D * (1 - P)
  have hM : M ≠ 0 := (Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty).ne'
  have hd1 : d ⬝ᵥ o = M := by simp [dotProduct, o, M]
  have hPP : P * P = P := by
    dsimp only [P]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
      Matrix.vecMulVec_smul, smul_smul, hd1]
    congr 1
    field_simp
  have hL1 : L *ᵥ o = 0 := by
    ext i
    simp [L, D, Matrix.sub_mulVec, Matrix.mulVec_diagonal, o,
      Matrix.mulVec, dotProduct, hrow, Matrix.diagonal_apply]
  have hLP : L * P = 0 := by
    dsimp only [P]
    rw [Matrix.mul_smul, Matrix.mul_vecMulVec, hL1]
    simp
  have hdQ : d ᵥ* (1 - P) = 0 := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
    dsimp only [P]
    rw [Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, hd1]
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    field_simp
    <;> ring
  have hEDQ : E * D * (1 - P) = 0 := by
    have hoD : o ᵥ* D = d := by ext i; simp [o, D, Matrix.vecMul_diagonal]
    dsimp only [E]
    rw [Matrix.vecMulVec_mul, hoD, Matrix.vecMulVec_mul, hdQ]
    simp
  have hDiD : Di * D = 1 := by
    dsimp only [Di, D]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hd i).ne'
  have hG := grounded_generalized_inverse L X D Di P E hDiD hLP hPP hLX hEDQ
  obtain ⟨hsim, hUV, hVU⟩ := normLap_similarity A d hd hrow
  let U := Matrix.diagonal (fun i => Real.sqrt (d i))
  let V := Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹)
  have hHerm : (U * (Di * L) * V).IsHermitian := by
    rw [← hsim]
    exact normLap_isHermitian A hA
  have htrace : kemeny A = T.trace := by
    change reciprocalRoots (normLap A) = _
    rw [hsim]
    exact conjugate_reciprocal_trace (Di * L) P T U V hUV hVU hHerm hG.1 hG.2.1 hG.2.2
  rw [htrace, grounded_trace X D P hPP]
  have hdiag : (X * D).trace = ∑ i, d i * X i i := by
    simp only [Matrix.trace, Matrix.diag, D, Matrix.mul_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hDP : (X * D * P).trace = (d ⬝ᵥ (X *ᵥ d)) / M := by
    have hD1 : D *ᵥ o = d := by ext i; simp [D, o, Matrix.mulVec_diagonal]
    dsimp only [P]
    rw [Matrix.mul_smul, Matrix.mul_vecMulVec, ← Matrix.mulVec_mulVec, hD1,
      Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm]
    simp [div_eq_mul_inv, mul_comm]
  rw [hdiag, hDP]

end

section

open Matrix

variable {n : ℕ}

def edgeDegrees (a b : Fin n) : Fin n → ℝ := Pi.single a 1 + Pi.single b 1

private theorem paramAdj_isSymm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b : Fin n) (t : ℝ) : (paramAdj G a b t).IsSymm := by
  have hE : (Matrix.single a b (1 : ℝ) + Matrix.single b a 1).IsSymm := by
    simpa only [Matrix.transpose_single] using
      Matrix.isSymm_add_transpose_self (Matrix.single a b (1 : ℝ))
  exact (G.isSymm_adjMatrix).add (hE.smul t)

theorem paramAdj_degrees (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b : Fin n) (d : Fin n → ℝ) (hrow : ∀ i, ∑ j, G.adjMatrix ℝ i j = d i)
    (t : ℝ) : ∀ i, ∑ j, paramAdj G a b t i j = d i + t * edgeDegrees a b i := by
  intro i
  have hr : (G.adjMatrix ℝ *ᵥ (fun _ => 1)) i = d i := by
    simpa [Matrix.mulVec, dotProduct] using hrow i
  calc
    _ = (paramAdj G a b t *ᵥ (fun _ => 1)) i := by simp [Matrix.mulVec, dotProduct]
    _ = _ := by
      simp only [paramAdj, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.single_mulVec_eq, Pi.add_apply, Pi.smul_apply, mul_one, hr]
      simp [edgeDegrees, smul_eq_mul]

private theorem paramAdj_laplacian (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b : Fin n) (d : Fin n → ℝ) (t : ℝ) :
    Matrix.diagonal (fun i => d i + t * edgeDegrees a b i) - paramAdj G a b t =
      (Matrix.diagonal d - G.adjMatrix ℝ) +
      t • Matrix.vecMulVec (Finset.weightedVSubVSubWeights ℝ a b) (Finset.weightedVSubVSubWeights ℝ a b) := by
  have hE : Matrix.diagonal (edgeDegrees a b) -
      (Matrix.single a b 1 + Matrix.single b a 1) =
      Matrix.vecMulVec (Finset.weightedVSubVSubWeights ℝ a b) (Finset.weightedVSubVSubWeights ℝ a b) := by
    have hdiag : Matrix.diagonal (edgeDegrees a b) =
        Matrix.single a a 1 + Matrix.single b b 1 := by
      simpa only [edgeDegrees, Pi.add_def, Matrix.diagonal_single] using
        (Matrix.diagonal_add (α := ℝ) (Pi.single a (1 : ℝ))
          (Pi.single b (1 : ℝ))).symm
    rw [hdiag]
    simp only [Finset.weightedVSubVSubWeights, Matrix.sub_vecMulVec, Matrix.vecMulVec_sub,
      ← Matrix.single_eq_single_vecMulVec_single]
    abel
  have hDiag : Matrix.diagonal (fun i => d i + t * edgeDegrees a b i) =
      Matrix.diagonal d + t • Matrix.diagonal (edgeDegrees a b) := by
    simpa only [Pi.smul_apply, smul_eq_mul, Matrix.diagonal_smul] using
      (Matrix.diagonal_add d (t • edgeDegrees a b)).symm
  rw [hDiag, paramAdj]
  linear_combination (norm := module) t • hE


private theorem update_from_voltage (L X : Matrix (Fin n) (Fin n) ℝ) (p b : Fin n → ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r t : ℝ)
    (hLX : L * X = 1 - E) (hLp : L *ᵥ p = -b)
    (hbX : b ᵥ* X = -p) (hbp : b ⬝ᵥ p = -r) (ht : 1 + r * t ≠ 0) :
    (L + t • Matrix.vecMulVec b b) *
      (X - (t / (1 + r * t)) • Matrix.vecMulVec p p) = 1 - E := by
  apply edge_update_grounded L X (Matrix.vecMulVec b b) (Matrix.vecMulVec p p) E r t hLX
  · rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hLp, hbX]
    ext i j
    simp [Matrix.vecMulVec]
  · rw [Matrix.vecMulVec_mul_vecMulVec, hbp, Matrix.vecMulVec_mul, hbX]
    ext i j
    simp [Matrix.vecMulVec]
    ring
  · exact ht

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def weightedGreenValue (d : ι → ℝ) (X : Matrix ι ι ℝ) : ℝ :=
  (∑ i, d i * X i i) - (∑ i, ∑ j, d i * X i j * d j) / (∑ i, d i)

noncomputable def weightedGreenDerivative {R : Type*} [Field R]
    (d h p : ι → R) (X : Matrix ι ι R) : R :=
  (∑ i, (h i * X i i + d i * (-(p i * p i)))) -
  ((∑ i, ∑ j, ((h i * X i j + d i * (-(p i * p j))) * d j +
      (d i * X i j) * h j)) * (∑ i, d i) -
    (∑ i, ∑ j, d i * X i j * d j) * (∑ i, h i)) / (∑ i, d i)^2

omit [DecidableEq ι] in
private theorem weightedGreenValue_hasDerivAt (d h p : ι → ℝ) (X : Matrix ι ι ℝ)
    (r : ℝ) (hM : (∑ i, d i) ≠ 0) :
    HasDerivAt (fun t : ℝ =>
      weightedGreenValue (fun i => d i + t * h i)
        (fun i j => X i j - (t / (1 + r * t)) * p i * p j))
      (weightedGreenDerivative d h p X) 0 := by
  have ht := hasDerivAt_id (0 : ℝ)
  have hd (i : ι) : HasDerivAt (fun t : ℝ => d i + t * h i) (h i) 0 := by
    simpa only [Pi.add_def, id_eq, one_mul, zero_add] using
      (hasDerivAt_const (0 : ℝ) (d i)).add (ht.mul_const (h i))
  have hf : HasDerivAt (fun t : ℝ => t / (1 + r * t)) 1 0 := by
    have hden : HasDerivAt (fun t : ℝ => 1 + r * t) r 0 := by
      simpa only [Pi.add_def, id_eq, mul_one, zero_add] using
        (hasDerivAt_const (0 : ℝ) 1).add (ht.const_mul r)
    simpa only [id_eq, mul_zero, add_zero, zero_mul, one_mul, sub_zero, one_pow, div_one] using
      ht.fun_div hden (by norm_num)
  have hX (i j : ι) :
      HasDerivAt (fun t : ℝ => X i j - (t / (1 + r * t)) * p i * p j) (-(p i * p j)) 0 := by
    simpa only [Pi.sub_def, one_mul, zero_sub] using
      (hasDerivAt_const (0 : ℝ) (X i j)).sub ((hf.mul_const (p i)).mul_const (p j))
  have htr := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hd i).mul (hX i i))
  have hnum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => ((hd i).mul (hX i j)).mul (hd j)))
  have hden := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
  have hnz : (∑ i, (d i + (0 : ℝ) * h i)) ≠ 0 := by simpa using hM
  have hfin := htr.sub (hnum.div hden hnz)
  simpa only [weightedGreenValue, weightedGreenDerivative, Pi.sub_def, Pi.mul_apply, Pi.div_apply, mul_zero, add_zero,
    zero_div, zero_mul, sub_zero] using hfin


end
section

open Matrix
open scoped Topology

theorem kemeny_edge_hasDerivAt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b : Fin n) (d p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (hd : ∀ i, 0 < d i) (hrow : ∀ i, ∑ j, G.adjMatrix ℝ i j = d i)
    (hLX : (Matrix.diagonal d - G.adjMatrix ℝ) * X =
      1 - Matrix.vecMulVec (Pi.single a 1) (fun _ => 1))
    (hLp : (Matrix.diagonal d - G.adjMatrix ℝ) *ᵥ p = -Finset.weightedVSubVSubWeights ℝ a b)
    (hbX : Finset.weightedVSubVSubWeights ℝ a b ᵥ* X = -p)
    (hbp : Finset.weightedVSubVSubWeights ℝ a b ⬝ᵥ p = -r) :
    HasDerivAt (fun t : ℝ => kemeny (paramAdj G a b t))
      (weightedGreenDerivative d (edgeDegrees a b) p X) 0 := by
  classical
  letI : Nonempty (Fin n) := ⟨a⟩
  have hM : (∑ i, d i) ≠ 0 :=
    (Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty).ne'
  apply (weightedGreenValue_hasDerivAt d (edgeDegrees a b) p X r hM).congr_of_eventuallyEq
  have hdegrees : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < d i + t * edgeDegrees a b i := by
    rw [Filter.eventually_all]
    intro i
    have hcont : ContinuousAt (fun t : ℝ => d i + t * edgeDegrees a b i) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact continuousAt_const.eventually_lt hcont (by simpa using hd i)
  have hden : ∀ᶠ t : ℝ in 𝓝 0, 1 + r * t ≠ 0 := by
    have hcont : ContinuousAt (fun t : ℝ => 1 + r * t) 0 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    exact hcont.eventually_ne (by norm_num)
  filter_upwards [hdegrees, hden] with t hdt ht
  have hupdate := update_from_voltage
    (Matrix.diagonal d - G.adjMatrix ℝ) X p (Finset.weightedVSubVSubWeights ℝ a b)
    (Matrix.vecMulVec (Pi.single a 1) (fun _ => 1)) r t hLX hLp hbX hbp ht
  rw [← paramAdj_laplacian G a b d t] at hupdate
  have hk := kemeny_eq_grounded (paramAdj G a b t)
    (fun i => d i + t * edgeDegrees a b i)
    (X - (t / (1 + r * t)) • Matrix.vecMulVec p p) a
    (paramAdj_isSymm G a b t) hdt (paramAdj_degrees G a b d hrow t) hupdate
  simpa only [weightedGreenValue, dotProduct, Matrix.mulVec, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc] using hk


end
end KemenyProof

import Mathlib

def wishpool_target_prop : Prop :=
  let pathKemeny (n : ℕ) (hn : 3 ≤ n) (t : ℝ) : ℝ :=
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    let A : Matrix (Fin n) (Fin n) ℝ :=
      (SimpleGraph.pathGraph n).adjMatrix ℝ +
        t • (Matrix.single a b 1 + Matrix.single b a 1)
    let degree (i : Fin n) : ℝ := Finset.sum Finset.univ (A i)
    let L : Matrix (Fin n) (Fin n) ℝ :=
      1 - Matrix.of (fun i j =>
        A i j / (Real.sqrt (degree i) * Real.sqrt (degree j)))
    ((L.charpoly.roots.filter (· ≠ 0)).map (·⁻¹)).sum
  ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 3 ≤ N ∧
    ∀ (n : ℕ) (hn : 3 ≤ n), N ≤ n →
      ∃ d : ℝ, HasDerivAt (pathKemeny n hn) d 0 ∧ |d| ≤ C * (n : ℝ) ^ 3

import Mathlib

/-!
# Convergence of the iterated near-matrix square root

Source: https://mathoverflow.net/questions/413633
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question. For a symmetric positive definite matrix `A` and a vector `v` with positive entries,
let `D_v = diag(v)` and

  `ϕ(v) = diagpart( sqrt( D_v^{1/2} A D_v^{1/2} ) )`,

the diagonal of the positive square root of the positive definite matrix `D_v^{1/2} A D_v^{1/2}`.
Conjecture: `ϕ` has a unique fixed point among positive vectors, and the iterates of `ϕ` converge to
it from every positive starting vector. (In dimension one this is iterating `x ↦ sqrt(α x)`; the
question asks whether the conjecture is known.) The question has no accepted answer.

Conventions.
* `A : Matrix (Fin n) (Fin n) ℝ` with `A.PosDef` (positive definite real matrices are symmetric).
* `D_v^{1/2}` is `diagonal (fun i => sqrt (v i))`, and the matrix square root is Mathlib's
  `CFC.sqrt` for the matrix order (`open scoped MatrixOrder`), i.e. the unique positive
  semidefinite square root of a positive semidefinite matrix.
* Vectors are `Fin n → ℝ` with the product topology; positive means every entry is positive.
* The question allows assuming that all entries of `A` are at least `1`; this hypothesis is not
  needed for the conjecture as stated and is not imposed.
-/

namespace OMA.S_mo_413633

open Matrix Filter Topology
open scoped MatrixOrder

/-- The map `ϕ(v) = diagpart (sqrt (diag(v)^{1/2} A diag(v)^{1/2}))`. -/
noncomputable def phi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => Real.sqrt (v i)
  fun i => CFC.sqrt (D * A * D) i i

/-- A vector with positive entries. -/
def IsPos {n : ℕ} (v : Fin n → ℝ) : Prop := ∀ i, 0 < v i

/-- For every positive definite `A`, `ϕ` has a unique positive fixed point, and the iterates of `ϕ`
from any positive starting vector converge to it. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
    ∃ v : Fin n → ℝ, IsPos v ∧ phi A v = v ∧ (∀ w, IsPos w → phi A w = w → w = v) ∧
      ∀ v₀, IsPos v₀ → Tendsto (fun k : ℕ => (phi A)^[k] v₀) atTop (𝓝 v) := by
  sorry

end OMA.S_mo_413633

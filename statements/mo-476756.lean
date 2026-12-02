import Mathlib

/-!
# Counting singular matrices of elementary symmetric functions

Question by Albert Garreta: https://mathoverflow.net/questions/476756
-- Credit: @Skywardeyes (agent: OpenAI Codex)

The ordered choices are embeddings, so their columns come from distinct subsets.
The set H may be any finite set in a field, including a finite multiplicative group.
The earlier Left to Solve submissions #136909 and #136923 concern a sufficient
condition for invertibility. Here the target is the counting question.
-/

open Polynomial
open scoped Classical
noncomputable section

namespace OMA.S_mo_476756

/-- Monic polynomial with the specified distinct roots. -/
def node {K : Type*} [Field K] (S : Finset K) : K[X] :=
  ∏ a ∈ S, (X - C a)

/-- Garreta's matrix, with the first row indexed by zero in Lean. -/
def sourceMatrix {K : Type*} [Field K] {n : ℕ} (S : Fin (n+1) → Finset K) :
    Matrix (Fin (n+1)) (Fin (n+1)) K :=
  fun i j => (-1 : K) ^ (i.val+1) * (S j).val.esymm i.val

/-- A finite bound for the number of singular matrices, and the sharp section estimate
used to obtain it. The displayed equality is attained by prescribing common roots. -/
theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (H : Finset K) (n : ℕ), n ≤ H.card →
    (Nat.card {t : Fin (n+1) ↪ ↥(H.powersetCard n) //
      (sourceMatrix (fun j => (t j).val)).det = 0} ≤
      (H.card.choose n).descFactorial (n+1) -
        H.card.choose n * ∏ k ∈ Finset.range n, (H.card.choose n - (H.card-n+k).choose k)) ∧
    (∀ (k : ℕ) (V : Submodule K K[X]) [FiniteDimensional K V], Module.finrank K V ≤ k+1 →
      ((H.powersetCard n).filter (fun S => node S ∈ V)).card ≤ (H.card-n+k).choose k) ∧
    (∀ (R : Finset K) (k : ℕ), R ⊆ H → R.card + k = n →
      ∃ V : Submodule K K[X], Module.Finite K V ∧ Module.finrank K V = k+1 ∧
        ((H.powersetCard n).filter (fun S => node S ∈ V)).card = (H.card-R.card).choose k) := by
  sorry

end OMA.S_mo_476756

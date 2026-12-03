import Mathlib

/-!
# Convergence of support projections

Source: https://mathoverflow.net/questions/331652
Credit: @Skywardeyes

This is the Hilbert-space step. For a positive bounded transform the support
is the projection onto its closed range space. The paper derives the range
inclusions and strong convergence of bounded transforms from the hypotheses
on measurable operators.
-/

namespace OMA.S_mo_331652
open Filter Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def space (b : H →L[ℂ] H) := (LinearMap.range b.toLinearMap).topologicalClosure

def supportProj (b : H →L[ℂ] H) : H →L[ℂ] H := by
  have hc : IsClosed (space b : Set H) := (LinearMap.range b.toLinearMap).isClosed_topologicalClosure
  have : CompleteSpace (space b) := hc.completeSpace_coe
  have : (space b).HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  exact (space b).starProjection

theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (b : H →L[ℂ] H) (a : ℕ → H →L[ℂ] H),
      (∀ n, space (a n) ≤ space b) →
      (∀ x, Tendsto (fun n => a n x) atTop (𝓝 (b x))) →
      ∀ x, Tendsto (fun n => supportProj (a n) x) atTop (𝓝 (supportProj b x)) := by
  sorry

end
end OMA.S_mo_331652

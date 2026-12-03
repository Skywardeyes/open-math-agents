import Mathlib

/-!
# Expected motion under a small perturbation of a normal

Source: https://mathoverflow.net/questions/387118 (user176426)
Credit: @Skywardeyes

N y w means that y is on the embedded manifold and w is normal there.
The cover and chart conditions spell out the local parametrization properties
used in the proof. In orthonormal coordinates the shape operator is T.flip ν,
with sign given by pairing the second derivative of the chart with ν.
Its lower curvature bound suffices. Compactness, the upper curvature bound,
and rotation invariance of the unit direction law can all be dropped.
-/

namespace OMA.S_mo_387118

open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

def Closest {V : Type*} [NormedAddCommGroup V] (N : V → V → Prop) (p w y : V) : Prop :=
  N y w ∧ ∀ z, N z w → ‖y-p‖ ≤ ‖z-p‖

theorem main :
    ∀ {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace V] [BorelSpace V]
    (N : V → V → Prop) (ν : V) (φ : E → V) (P : E →ₗᵢ[ℝ] V)
    (T : E →L[ℝ] V →L[ℝ] E) (a : ℝ) (ha : 0 < a)
    (hp : HasStrictFDerivAt φ P.toContinuousLinearMap 0)
    (ht : HasStrictFDerivAt (fun x => (fderiv ℝ φ x).adjoint) T 0)
    (hn : P.toContinuousLinearMap.adjoint ν = 0)
    (hc : ∀ x, a * ‖x‖^2 ≤ ⟪T x ν,x⟫)
    (cover : ∀ U ∈ 𝓝 (0:E), ∀ᶠ y in 𝓝 (φ 0), ∀ w, N y w → ∃ x ∈ U, φ x = y)
    (chart : ∀ᶠ x in 𝓝 (0:E), ∀ w, N (φ x) w ↔ (fderiv ℝ φ x).adjoint w = 0)
    (μ : Measure V) [IsProbabilityMeasure μ] (hs : ∀ᵐ e ∂μ, ‖e‖ = 1),
    ∃ (q : V → V) (L : V →L[ℝ] V) (S : E ≃L[ℝ] E),
      S.toContinuousLinearMap = T.flip ν ∧
      (∀ v, L v = P (-(S.symm (P.toContinuousLinearMap.adjoint v)))) ∧
      q 0 = φ 0 ∧ HasStrictFDerivAt q L 0 ∧
      (∀ᶠ v in 𝓝 (0:V), ∀ y, Closest N (φ 0) (ν+v) y ↔ y = q v) ∧
      (∀ v, ‖L v‖ ≤ (1/a) * ‖P.toContinuousLinearMap.adjoint v‖) ∧
      (∫ e, ‖L e‖ ∂μ) ≤ 1/a ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ δ : ℝ in 𝓝[>] 0,
        |(∫ e, ‖q (δ • e) - φ 0‖ ∂μ) - δ * ∫ e, ‖L e‖ ∂μ| ≤ ε * δ ∧
        (∫ e, ‖q (δ • e) - φ 0‖ ∂μ) ≤ (1/a + ε) * δ := by
  sorry

end OMA.S_mo_387118

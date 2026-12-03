import Mathlib

/-!
# Limits of regularized solutions of a singular ODE

Source: Ivan, MathOverflow question 287195 (2017), including the author's
comment on the triangular system with positive first initial coordinate.
https://mathoverflow.net/questions/287195/limits-of-regularized-solutions-of-a-singular-ode
Formalization: @Skywardeyes with OpenAI Codex.

The source asks for a method of describing real pointwise limits and singles
out a coupled three-component system. The following statement classifies that
system for every positive first initial coordinate and every fixed positive
observation time. It includes uniqueness on the entire nonnegative time axis.
The negative-initial-value obstruction for the scalar equation was already
pointed out in the original comments by fedja.
-/

open Filter Set Topology
noncomputable section
namespace MO287195

structure Solves (ε c d x₀ y₀ z₀ : ℝ) (x y z : ℝ → ℝ) : Prop where
  initial : x 0=x₀ ∧ y 0=y₀ ∧ z 0=z₀
  first : ∀ t, 0≤t → HasDerivAt x (c-(x t)^2/(t+ε)^2) t
  second : ∀ t, 0≤t → HasDerivAt y (x t*y t/(t+ε)^2) t
  third : ∀ t, 0≤t → HasDerivAt z (d-(y t)^2/(t+ε)^2) t

/-- All three coordinates have finite real limits at the observation time. -/
def FiniteAt (X Y Z : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ a b c : ℝ, Tendsto (fun ε => X ε t) (𝓝[>] 0) (𝓝 a) ∧
    Tendsto (fun ε => Y ε t) (𝓝[>] 0) (𝓝 b) ∧ Tendsto (fun ε => Z ε t) (𝓝[>] 0) (𝓝 c)

/-- Real characteristic roots and the three possible orders for the last component. -/
def DistinctRegime : Prop :=
  ∀ c x₀ y₀ z₀ d : ℝ, -1/4<c → 0<x₀ →
    let p := (-1+Real.sqrt (1+4*c))/2
    let q := (-1-Real.sqrt (1+4*c))/2
    ∃ X Y Z : ℝ → ℝ → ℝ, (∀ ε>0, Solves ε c d x₀ y₀ z₀ (X ε) (Y ε) (Z ε)) ∧
      ∀ t>0, (FiniteAt X Y Z t ↔ y₀=0) ∧
        Tendsto (fun ε => X ε t) (𝓝[>] 0) (𝓝 (p*t)) ∧
        Tendsto (fun ε => ε^(p+1)*Y ε t) (𝓝[>] 0) (𝓝 (y₀*x₀*t^p/(p-q))) ∧
        (c<3/4 → Tendsto (fun ε => ε^3*Z ε t) (𝓝[>] 0) (𝓝 (-y₀^2*x₀^2/(3-4*c)))) ∧
        (c=3/4 → Tendsto (fun ε => ε^3*Z ε t/Real.log (1/ε)) (𝓝[>] 0) (𝓝 (-y₀^2*x₀^2/4))) ∧
        (3/4<c → Tendsto (fun ε => ε^(2*p+2)*Z ε t) (𝓝[>] 0)
          (𝓝 (-y₀^2*x₀^2*t^(2*p-1)/((p-q)^2*(2*p-1)))))

/-- Repeated characteristic root and its logarithmic second-coordinate scale. -/
def RepeatedRegime : Prop :=
  ∀ x₀ y₀ z₀ d : ℝ, 0<x₀ →
    ∃ X Y Z : ℝ → ℝ → ℝ, (∀ ε>0, Solves ε (-1/4) d x₀ y₀ z₀ (X ε) (Y ε) (Z ε)) ∧
      ∀ t>0, (FiniteAt X Y Z t ↔ y₀=0) ∧
        Tendsto (fun ε => X ε t) (𝓝[>] 0) (𝓝 (-t/2)) ∧
        Tendsto (fun ε => Real.sqrt ε*Y ε t/Real.log (1/ε)) (𝓝[>] 0)
          (𝓝 (y₀*x₀/Real.sqrt t)) ∧
        Tendsto (fun ε => ε^3*Z ε t) (𝓝[>] 0) (𝓝 (-y₀^2*x₀^2/4))

/-- Complete real pointwise classification for the displayed triangular example
with positive first initial coordinate, as proposed in the author's comment. -/
def realClassification : Prop :=
  DistinctRegime ∧ RepeatedRegime ∧
  (∀ c t : ℝ, c< -1/4 → 0<t → ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ¬∃ x : ℝ→ℝ, ∀ s∈Icc 0 t, HasDerivAt x (c-(x s)^2/(s+ε)^2) s) ∧
  (∀ ε c d x₀ y₀ z₀ : ℝ, 0<ε → ∀ x y z X Y Z : ℝ→ℝ,
    Solves ε c d x₀ y₀ z₀ x y z → Solves ε c d x₀ y₀ z₀ X Y Z →
    ∀ t, 0≤t → x t=X t ∧ y t=Y t ∧ z t=Z t)

end MO287195

namespace OMA.S_mo_287195

theorem main : MO287195.realClassification := by
  sorry

end OMA.S_mo_287195
end

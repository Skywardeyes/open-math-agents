import Mathlib

/-!
# Scalar tensors and relative first derivatives on a subset of the line

Source: ipreferpi, MathOverflow question 353782, including the author's March 2020 edit.
https://mathoverflow.net/questions/353782/partition-of-unity-in-mathbbr-with-additional-conditions-on-the-derivatives
Formalization: @Skywardeyes with OpenAI Codex.

The original locally finite partition has constant sum one near each point.
Its local finite sum therefore has derivative zero, as the comments observed.
The author then asks about density for both values and relative derivatives in
the maximum uniform norm. The edit displays pure tensors and later asks about
their closed linear span. The formal statement treats both readings. All
derivatives are taken within K, whose points are assumed to be accumulation
points of K. Scalar coefficients and their derivatives vanish at infinity.
-/

open Set Filter Topology
noncomputable section
namespace MO353782
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A relative first jet on a subset of the line. Values outside K are immaterial. -/
def JetOn (K : Set ℝ) (f d : ℝ → X) : Prop :=
  ContinuousOn f K ∧ ContinuousOn d K ∧ ∀ x ∈ K, HasDerivWithinAt f (d x) K x

/-- Vanishing at infinity in the subspace topology on K. -/
def VanishesOn (K : Set ℝ) (f : ℝ → X) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ C : Set ℝ, IsCompact C ∧ C ⊆ K ∧
    ∀ x ∈ K, x ∉ C → ‖f x‖ ≤ ε

def ScalarTerm (K : Set ℝ) (u v : ℝ → ℝ) : Prop :=
  JetOn K u v ∧ VanishesOn K u ∧ VanishesOn K v

def testPath (t : ℝ) : (ℝ × ℝ) × E := ((1-t,t),0)

def testSlope : (ℝ × ℝ) × E := ((-1,1),0)

/-- At any point where a locally finite partition is represented by its finitely many local
terms, the sum of their relative derivatives is forced by the local sum identity. -/
def LocalDerivativeRule (K : Set ℝ) : Prop :=
  (∀ (n : ℕ) (φ d : Fin n → ℝ → ℝ) (x : ℝ), x ∈ K →
    (∀ i, HasDerivWithinAt (φ i) (d i x) K x) →
    (∀ᶠ y in 𝓝[K] x, ∑ i, φ i y = 1) → ∑ i, d i x = 0) ∧
  ∀ φ d : ℝ → ℝ, (∀ x ∈ K, HasDerivWithinAt φ (d x) K x) →
    tsupport (fun x : K => d x) ⊆ tsupport (fun x : K => φ x)

/-- Uniform approximation of both coordinates of a relative jet by finite sums of scalar
jets times fixed vectors. The uniform bounds are genuine suprema on the subspace K. -/
def SpanDense (K : Set ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (f d : ℝ → E), JetOn K f d → VanishesOn K f → VanishesOn K d →
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (u v : Fin n → ℝ → ℝ) (w : Fin n → E),
      (∀ i, ScalarTerm K (u i) (v i)) ∧
      (⨆ x : K, ‖f x - ∑ i, u i x • w i‖) < ε ∧
      (⨆ x : K, ‖d x - ∑ i, v i x • w i‖) < ε

/-- An interval path whose sharp pure-tensor approximation error is one half in value,
with exact derivative for the attaining approximant. -/
def PureGap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  JetOn (Icc 0 1) (testPath (E := E)) (fun _ => testSlope) ∧
  VanishesOn (Icc 0 1) (testPath (E := E)) ∧ VanishesOn (Icc 0 1) (fun _ => testSlope (E := E)) ∧
  (∀ (u : ℝ → ℝ) (v : (ℝ × ℝ) × E),
    1/2 ≤ max ‖testPath 0 - u 0 • v‖ ‖testPath 1 - u 1 • v‖) ∧
  ∀ t : ℝ, ‖testPath t - (t-1/2) • (testSlope (E := E))‖ = 1/2 ∧
    HasDerivAt (fun s : ℝ => (s-1/2) • (testSlope (E := E))) testSlope t

end MO353782

namespace OMA.S_mo_353782
open MO353782

/-- The partition identity, density of the span, and the sharp obstruction for pure tensors. -/
theorem main : ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    ¬ Module.Finite ℝ X →
    (∀ (K : Set ℝ) [LocallyCompactSpace K], Preperfect K → LocalDerivativeRule K ∧ SpanDense K X) ∧
    PureGap X := by
  sorry

end OMA.S_mo_353782
end

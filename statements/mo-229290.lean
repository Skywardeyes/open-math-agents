import Mathlib

/-!
# Gaussian Abel evaluation of an ordered quadratic-phase integral

Source: Andrea Becker, MathOverflow question 229290 and the author's damping prescription.
https://mathoverflow.net/questions/229290/how-to-analytically-evaluate-this-n-dimensional-iterated-integral
Formalization: @Skywardeyes with OpenAI Codex.

The source permits arbitrary nonzero real quadratic and linear coefficients and asks
for an analytic evaluation in dimension n. Becker specifies adding -ηⱼxⱼ² and
sending each ηⱼ to zero from above. At certain inputs no finite pointwise value
exists. The statement gives the full three-dimensional criterion, two explicit
admissible logarithmic divergences and the Fourier distributional evaluation in
every dimension. Positive dampings give absolutely convergent Lebesgue integrals.
Hu and Sun (Physical Review A 110, 052219, 2024, Appendix B) previously identified
adjacent quadratic resonances for a one-crossing model with a common center.
-/

open MeasureTheory Filter Set Real
open scoped Topology FourierTransform SchwartzMap NNReal
noncomputable section
namespace MO229290

/-- Literal nested lower half-lines and the product of all three factors in the inner integral. -/
def orderedProduct (f g h : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, ∫ y in Iic x, ∫ z in Iic y, f x * g y * h z

/-- Quadratic and linear coefficients and a separate positive Abel damping parameter. -/
def dampedPhase (η a b x : ℝ) : ℂ :=
  Complex.exp (-(η:ℂ)*(x:ℂ)^2 + Complex.I*((a:ℂ)*(x:ℂ)^2+(b:ℂ)*(x:ℂ)))

/-- Original three-coordinate ordered integral with independent dampings and arbitrary
quadratic and linear coefficients. -/
def fullOrdered (η a b : Fin 3 → ℝ) : ℂ :=
  orderedProduct (dampedPhase (η 0) (a 0) (b 0)) (dampedPhase (η 1) (a 1) (b 1))
    (dampedPhase (η 2) (a 2) (b 2))

def alternating (b : ℝ) : Fin 3 → ℝ := ![b,-b,b]

def positiveDamping : Set (Fin 3 → ℝ) := {v | ∀ i, 0 < v i}

def adjacentRegular (a b : Fin 3 → ℝ) : Prop :=
  (a 0+a 1 ≠ 0 ∨ b 0+b 1 ≠ 0) ∧ (a 1+a 2 ≠ 0 ∨ b 1+b 2 ≠ 0)

def fresnelConstant : ℂ := (Real.sqrt Real.pi : ℂ)*Complex.exp (Complex.I*((Real.pi:ℂ)-1)/4)

abbrev AbelSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The original ordering of the integration variables. -/
def abelChamber (n : ℕ) : Set (AbelSpace n) := {x | Antitone (fun i ↦ x i)}

def abelDamping {n : ℕ} (η : Fin n → ℝ≥0) (x : AbelSpace n) : ℝ :=
  Real.exp (-(∑ i, (η i : ℝ) * (x i) ^ 2))

def abelPhase {n : ℕ} (a b : Fin n → ℝ) (x : AbelSpace n) : ℂ :=
  Complex.exp (((∑ i, (a i * (x i)^2 + b i * x i) : ℝ) : ℂ) * Complex.I)

/-- The question's pointwise Gaussian Abel evaluation in three dimensions and its
weak evaluation at all frequencies in every dimension. The explicit slopes exhibit
failures of pointwise evaluation for admissible parameters. -/
def analyticEvaluation : Prop :=
  (∀ a b : Fin 3 → ℝ, (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
    ((∃ z : ℂ, Tendsto (fun η ↦ fullOrdered η a b) (𝓝[positiveDamping] 0) (𝓝 z)) ↔
      adjacentRegular a b)) ∧
  Tendsto (fun η : ℝ ↦ fullOrdered (fun _ ↦ η) (alternating 1) ![1,-1,-1] /
    (Real.log (1/η) : ℂ)) (𝓝[>] 0) (𝓝 (Complex.I * fresnelConstant / 4)) ∧
  Tendsto (fun η : ℝ ↦ fullOrdered (fun _ ↦ η) (alternating 1) (alternating 1) /
    (Real.log (1/η) : ℂ)) (𝓝[>] 0) (𝓝 (Complex.I * fresnelConstant / 2)) ∧
  ∀ (n : ℕ) (a : Fin n → ℝ) (φ : 𝓢(AbelSpace n, ℂ)),
    Tendsto (fun η : Fin n → ℝ≥0 ↦ ∫ w : AbelSpace n, (∫ x in abelChamber n,
      (abelDamping η x : ℂ) * abelPhase a (fun i ↦ -2 * π * w i) x) * φ w)
      (𝓝[{η : Fin n → ℝ≥0 | ∀ i, 0 < η i}] 0)
      (𝓝 (∫ x in abelChamber n, abelPhase a 0 x * (𝓕 φ) x))
 
end MO229290

namespace OMA.S_mo_229290

/-- Pointwise evaluation in dimension three and distributional evaluation in all dimensions. -/
theorem main : MO229290.analyticEvaluation := by
  sorry

end OMA.S_mo_229290
end

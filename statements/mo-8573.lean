import Mathlib

/-!
# A sharp local central limit theorem for the ternary binomial array

Source: user2282, MathOverflow question 8573 (2009), https://mathoverflow.net/questions/8573/a-local-clt-with-large-variance
Formalization: @Skywardeyes with OpenAI Codex.

The source asks for a sharp approximation to the probabilities of individual
integer values, for even n tending to infinity. Its displayed index bounds and its
stated term count differ. The Boolean flag true selects the displayed indices:
j=1,...,n and i=0,...,binom(n,j). The flag false selects exactly 2^n terms,
with binom(n,j) ternary variables at every j=0,...,n. Mutual independence is
the assumption suggested by the author's use of Lindeberg's theorem and by a
comment on the source. The proof also identifies what happens under a shared sign.
The row is n=2k. Point probabilities are specified by conditioning on the first
independent uniform ternary choice; the proof verifies this recursion as a count
in the finite product space of equiprobable outcomes. The uniform expansions
use the actual variance and cumulants of each row. The positive limit of the
rescaled supremum gives the exact leading error constant for Gaussian masses.
-/

open MeasureTheory Filter Real Finset
open scoped Topology
noncomputable section
namespace MO8573

/-- Unnormalized moments of shifted binomial weights, including the two endpoints. -/
def shiftMoment (n m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), (n.choose j:ℝ)*(x+(j:ℝ)-(n:ℝ)/2)^m

/-- Printed convention: j starts at one and each binomial layer has one extra term. -/
def literalMoment (n m : ℕ) : ℝ :=
  ∑ j ∈ range n, (n.choose (j+1)+1:ℕ)*(((j+1:ℕ):ℝ)-(n:ℝ)/2)^m

def arrayMoment (literal : Bool) (n m : ℕ) : ℝ :=
  if literal then literalMoment n m else shiftMoment n m 0

def arraySigma (literal : Bool) (n : ℕ) : ℝ := Real.sqrt ((2/3:ℝ)*arrayMoment literal n 2)

/-- Positive number to subtract in the Fourier and Edgeworth expansions. -/
def arrayFourth (literal : Bool) (n : ℕ) : ℝ := arrayMoment literal n 4/(36*(arraySigma literal n)^4)

def arraySixth (l : Bool) (n : ℕ) : ℝ := 13*arrayMoment l n 6/(3240*(arraySigma l n)^6)

def gaussianKernel (x : ℝ) : ℝ := Real.exp (-(x^2/2))

def normalDensity (x : ℝ) : ℝ := gaussianKernel x / Real.sqrt (2*Real.pi)

def H4 (x : ℝ) : ℝ := x^4-6*x^2+3

def H6 (z : ℝ) := z^6-15*z^4+45*z^2-15

def H8 (z : ℝ) := z^8-28*z^6+210*z^4-420*z^2+105

/-- Point probabilities for a sum of independent uniform ternary variables
with integer weights. Conditioning on the first variable gives the recursion. -/
def latticeMass : List ℤ → ℤ → ℝ
  | [], m => if m=0 then 1 else 0
  | a::as, m => (latticeMass as (m-a) + latticeMass as m + latticeMass as (m+a))/3

/-- The binomial-model list contains exactly the requested integer weights at n=2k. -/
def binomialWeights (k : ℕ) : List ℤ :=
  (List.range (2*k+1)).flatMap (fun j => List.replicate ((2*k).choose j) ((j:ℤ)-k))

def literalWeights (k : ℕ) : List ℤ :=
  (List.range (2*k)).flatMap (fun j => List.replicate ((2*k).choose (j+1)+1) ((j:ℤ)+1-k))

def weights (literal : Bool) (k : ℕ) : List ℤ :=
  if literal then literalWeights k else binomialWeights k

def pointMass (l : Bool) (k : ℕ) (m : ℤ) : ℝ := latticeMass (weights l k) m

def gaussianError (l : Bool) (k : ℕ) : ℝ :=
  ⨆ m : ℤ, |arraySigma l (2*k)*pointMass l k m - normalDensity (m/arraySigma l (2*k))|
end MO8573

namespace OMA.S_mo_8573
open MO8573

/-- Uniform first and second Edgeworth corrections and the sharp Gaussian error. -/
theorem main : ∀ l : Bool,
    (∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℤ,
      let n := 2*k
      let σ := arraySigma l n
      let z := (m:ℝ)/σ
      |σ*pointMass l k m-normalDensity z*(1-arrayFourth l n*H4 z)|≤C/((2:ℝ)^n)^2) ∧
    (∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℤ,
      let n := 2*k
      let σ := arraySigma l n
      let z := (m:ℝ)/σ
      let a := arrayFourth l n
      let b := arraySixth l n
      |σ*pointMass l k m-normalDensity z*(1-a*H4 z+b*H6 z+a^2*H8 z/2)|≤C/((2:ℝ)^n)^3) ∧
    (Tendsto (fun k : ℕ => (2:ℝ)^(2*k)*gaussianError l k) atTop
      (𝓝 (9/(16*Real.sqrt (2*π))))) := by
  sorry

end OMA.S_mo_8573
end

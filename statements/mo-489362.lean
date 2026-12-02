import Mathlib

/-!
# Complexity of the graph of a function

Source: https://mathoverflow.net/questions/489362/complexity-of-the-graph-of-a-function
Credit: @Skywardeyes (formalization with OpenAI Codex, GPT-6)

Sam Sanders asks for function classes from real analysis for which existence of a
point above a rational threshold can be analytic-hard. We give an example:
bounded Riemann-integrable functions with the intermediate value property, even
when all functions vanish outside the same middle-thirds Cantor set.

A second-order input T tests finite lists of natural numbers. Its ill-foundedness
means that a sequence passes every prefix test. Ill-foundedness of recursive trees
on the natural numbers is the standard complete analytic predicate. Prefix closure
need not be assumed for the equivalence below; restricting to trees gives hardness.

For every real input we give an arithmetical formula for the rational lower cuts.
Its only tests on the real are comparisons with rational endpoints. Number and
finite-word quantifiers suffice, relative to T. The proof also verifies the
existence of a double pointwise limit of continuous functions on the whole real
line. Testing at 1/2 already detects arbitrary ill-foundedness.
-/

namespace OMA.S_mo_489362
open Set BoxIntegral

abbrev Oracle := List ℕ → Bool

def HasBranch (T : Oracle) : Prop :=
  ∃ a : ℕ → ℕ, ∀ k, T (List.ofFn (fun i : Fin k => a i)) = true

/-- The endpoints of an ambient open rational interval isolating one finite binary prefix. -/
def endpoint (base : ℚ) : List Bool → ℚ
  | [] => base
  | d :: s => ((if d then 2 else 0) + endpoint base s) / 3

def cylinder (s : List Bool) : Set ℝ :=
  Set.Ioo (endpoint (-1/2) s : ℝ) (endpoint (3/2) s : ℝ)

/-- A test on a real input using only a finite word and an open rational interval. -/
def realBit (x : ℝ) (j : ℕ) (c : Bool) : Prop :=
  ∃ s : List Bool, s.length = j+1 ∧ s[j]? = some c ∧ x ∈ cylinder s

/-- An arithmetical lower-cut predicate on ordinary real input. Each `realBit`
and `cylinder` is a finite word plus strict rational bounds on x. -/
def realAbove (T : Oracle) (x : ℝ) (q : ℚ) : Prop :=
  q < 0 ∨
  (∀ n, ∃ s : List Bool, s.length = n ∧ x ∈ cylinder s) ∧
  (∀ k, ∃ s : Fin k → ℕ, T (List.ofFn s) = true ∧
    ∀ i : Fin k, realBit x (2 * Nat.pair i (s i)) true ∧
      ∀ l < s i, realBit x (2 * Nat.pair i l) false) ∧
  (∀ c : Bool, ∀ N : ℕ, ∃ k ≥ N, realBit x (2*k+1) c) ∧
  ∃ s : Finset ℕ, q < ∑ j ∈ s, ((2 : ℚ) ^ (j+1))⁻¹ ∧
    ∀ j ∈ s, ∀ N : ℕ, ∃ k ≥ N, realBit x (2*Nat.pair (j+1) k+1) true

def RiemannOnIntervals (f : ℝ → ℝ) : Prop :=
  ∀ I : Box Unit, BoxIntegral.Integrable I IntegrationParams.Riemann
    (fun x => f (x ())) BoxAdditiveMap.volume

def IntermediateValues (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → ∀ r ∈ uIcc (f x) (f y), ∃ z ∈ Icc x y, f z = r

open Filter Topology in
def HasDoubleLimit (f : ℝ → ℝ) : Prop :=
  ∃ (g : ℕ → ℝ → ℝ) (u : ℕ → ℕ → ℝ → ℝ),
    (∀ n m, Continuous (u n m)) ∧
    (∀ n x, Tendsto (fun m => u n m x) atTop (𝓝 (g n x))) ∧
    ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))

/-- A uniformly coded family in the stated class reduces ill-foundedness
to a single rational threshold on the real line. -/
theorem main :
    ∃ F : Oracle → ℝ → ℝ, ∀ T,
      (∀ x, F T x ∈ Icc 0 1) ∧ (∀ x ∉ cantorSet, F T x = 0) ∧
      RiemannOnIntervals (F T) ∧ IntermediateValues (F T) ∧ HasDoubleLimit (F T) ∧
      (∀ (x : ℝ) (q : ℚ), (q : ℝ) < F T x ↔ realAbove T x q) ∧
      ((∃ x, 1/2 < F T x) ↔ HasBranch T) := by
  sorry

end OMA.S_mo_489362

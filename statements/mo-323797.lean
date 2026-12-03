import Mathlib

/-!
# Uniform bounds for Mercer eigenfunctions

Source: Henry, https://mathoverflow.net/questions/323797
Credit: @Skywardeyes

The two concrete kernels in the question already fail in dimension one.
Use Lebesgue measure on the solid unit ball [-1,1]. We quantify over real
orthonormal eigenbases in decreasing eigenvalue order. Completeness is
expressed by polarized Parseval on continuous tests. Continuous functions on
the interval can always be extended constantly beyond the two endpoints.
Pointwise and essential bounds coincide for these representatives.
-/

namespace OMA.S_mo_323797
open Set MeasureTheory
noncomputable section

def moment (f g : ℝ → ℝ) : ℝ := ∫ x in Icc (-1:ℝ) 1, f x * g x

def Eigenbasis (K : ℝ → ℝ → ℝ) (e : ℕ → ℝ → ℝ) (μ : ℕ → ℝ) : Prop :=
  (∀ j, Continuous (e j)) ∧
  (∀ i j, moment (e i) (e j) = if i = j then 1 else 0) ∧
  (∀ f g : ℝ → ℝ, Continuous f → Continuous g →
    HasSum (fun j => moment f (e j) * moment g (e j)) (moment f g)) ∧
  Antitone μ ∧ (∀ j, 0 ≤ μ j) ∧
  ∀ j x, x ∈ Icc (-1:ℝ) 1 → (∫ y in Icc (-1:ℝ) 1, K x y * e j y) = μ j * e j x

def UnboundedFor (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ e μ, Eigenbasis K e μ → ∀ M : ℝ, ∃ j x, x ∈ Icc (-1:ℝ) 1 ∧ M < |e j x|

theorem main :
    UnboundedFor (fun x y => 1 / (2 - x*y)) ∧
    ∀ a : ℝ, 0 < a → UnboundedFor (fun x y => Real.exp (-a * (x-y)^2 / 2)) := by
  sorry

end
end OMA.S_mo_323797

import Mathlib

/-!
# Packing and covering the ranges of maps

Source: Sébastien Loisel, https://mathoverflow.net/questions/425614
Credit: @Skywardeyes

This statement isolates two quantitative ingredients of the Hausdorff entropy
answer. The first separates ranges by decoding a grid of sample values. The
second covers ranges by quantizing bounded coefficients of local approximants.
The analytic construction of the compact holomorphic family and the passage
from compact-open bounds to local Taylor models are discussed in the paper.
-/

namespace OMA.S_mo_425614
open Set Real Metric
noncomputable section

variable {S : Type*} [MetricSpace S]
abbrev Box (S : Type*) := ℝ × S × ℝ

def domain (s : Set S) : Set (Box S) := Icc (0:ℝ) 1 ×ˢ s ×ˢ Icc (0:ℝ) 1

def encode (m a η : ℝ) (g : Box S → ℝ) (x : Box S) : Box S :=
  (x.2.2+x.1/(4*m), x.2.1, a*(-sin (π*(m*x.2.2))^2+η*g x))

structure Scales (m a η M σ ρ h : ℝ) : Prop where
  hm : 1 ≤ m
  ha : 0 < a
  he : 0 < η
  hM : 0 ≤ M
  hs : 0 < σ
  hr : 0 < ρ
  hh : 0 ≤ h
  small : m*ρ+1/4+h < 1
  height : a*η*M+ρ ≤ a*h^2
  cost : ρ ≤ a*η*(σ/4)
  lip : M*(4*(m*ρ+h)) ≤ σ/4

def imageSet (s : Set S) (m a η : ℝ) (g : Box S → ℝ) :=
  encode m a η g '' domain s

structure LocalModel {P X : Type*} {d : ℕ} (F : P → X → Fin d → ℝ) (S : Set X)
    (J I : Type*) [Fintype I] (M ε : ℝ) where
  piece : X → J
  basis : X → I → ℝ
  coef : P → J → Fin d → I → ℝ
  err_nonneg : 0 ≤ ε
  basis_le : ∀ x ∈ S, ∀ n, |basis x n| ≤ 1
  coef_le : ∀ p j b n, |coef p j b n| ≤ M
  approx_le : ∀ p, ∀ x ∈ S, ∀ b,
    |F p x b - ∑ n, coef p (piece x) b n * basis x n| ≤ ε


theorem main :
    (∀ {S I : Type*} [MetricSpace S] {s : Set S} {m a η M σ ρ h : ℝ} {q : ℕ}
    (b : Scales m a η M σ ρ h)
    (hs : IsCompact s) (grid : I → Box S)
    (hx : ∀ i, grid i ∈ domain s)
    (hj : ∀ i, ∃ j : ℤ, m*(grid i).2.2 = j)
    (g : (I → Fin q) → Box S → ℝ)
    (hc : ∀ p, Continuous (g p))
    (hb : ∀ p, ∀ y ∈ domain s, g p y ≤ M)
    (hl : ∀ p i, ∀ y ∈ domain s, g p y - g p (grid i) ≤ M*dist (grid i) y)
    (hv : ∀ p i, g p (grid i) = (p i).val * σ),
    ∀ p r, p ≠ r → ρ ≤ hausdorffDist (imageSet s m a η (g p)) (imageSet s m a η (g r))) ∧
    (∀ {P X J I : Type*} [Fintype I] [Fintype J] {d : ℕ}
    {F : P → X → Fin d → ℝ} {S : Set X} {M ε τ : ℝ}
    (L : LocalModel F S J I M ε) (ht : 0 < τ),
    ∃ T : Finset P, T.card ≤ (⌊2*M/τ⌋₊+1)^(Fintype.card J*d*Fintype.card I) ∧
      ∀ p, ∃ q ∈ T, hausdorffDist (F p '' S) (F q '' S) ≤ 2*ε+Fintype.card I*τ) := by
  sorry

end
end OMA.S_mo_425614

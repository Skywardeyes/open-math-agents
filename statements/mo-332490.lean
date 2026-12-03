import Mathlib

/-!
# A volume-integrality test for a family of integral H-polytopes

Source: Turbo, https://mathoverflow.net/questions/332490
Credit: @Skywardeyes

This is the geometric and arithmetic part of a counting reduction for the
question about complexity. All dimensions vary. The half-spaces are the
coordinate bounds and a single sum inequality. Volume is ordinary ambient
Lebesgue measure. The complexity-class consequences are separate.
-/

namespace OMA.S_mo_332490
open MeasureTheory Set
noncomputable section
variable {n m : ℕ}

def cut (a : Fin n → ℝ) (B : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ a i) ∧ ∑ i, x i ≤ B}

def prism (a : Fin n → ℝ) (B L : ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  cut a B ×ˢ Icc 0 L

def padded (w : Fin m → ℕ) : Fin (m+1) → ℕ := Fin.cons 1 w

def edge (M : ℕ) (w : Fin m → ℕ) (i : Fin (m+1)) : ℝ :=
  (M:ℝ) * padded w i

def cutoff (M b : ℕ) : ℝ := (M:ℝ)*b+1

def encoded (M : ℕ) (w : Fin m → ℕ) (b : ℕ) :=
  prism (edge M w) (cutoff M b) (((m+1).factorial/M:ℕ):ℝ)

def solutions (w : Fin m → ℕ) (b : ℕ) :=
  Finset.univ.filter (fun s : Finset (Fin m) => ∑ i ∈ s, w i = b)

def solutionCount (w : Fin m → ℕ) (b : ℕ) := (solutions w b).card

def signedCount (w : Fin m → ℕ) (b : ℕ) : ℤ :=
  ∑ s : Finset (Fin m), if ∑ i ∈ s, w i = b then (-1:ℤ)^s.card else 0

def integralVolume (P : Set ((Fin n → ℝ) × ℝ)) : Prop :=
  ∃ z : ℤ, volume.real P = z

def integralPolytope (P : Set ((Fin n → ℝ) × ℝ)) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧
  (P.extremePoints ℝ).Finite ∧ convexHull ℝ (P.extremePoints ℝ) = P ∧
  ∀ x ∈ P.extremePoints ℝ, (∀ i, ∃ z : ℕ, x.1 i = z) ∧ ∃ z : ℕ, x.2 = z

theorem main :
    ∀ (m : ℕ) (w : Fin m → ℕ) (b : ℕ), (∀ i, 0 < w i) →
      (∀ M : ℕ, 0 < M → M ∣ (m+1).factorial →
        integralPolytope (encoded M w b) ∧
        (integralVolume (encoded M w b) ↔ (M:ℤ) ∣ signedCount w b) ∧
        ∀ k : ℕ, (∀ s ∈ solutions w b, s.card = k) →
          (integralVolume (encoded M w b) ↔ M ∣ solutionCount w b)) ∧
      (0 < m → (integralVolume (encoded 2 w b) ↔ Even (solutionCount w b))) := by
  sorry

end
end OMA.S_mo_332490

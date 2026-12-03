import Mathlib

/-!
# Metric projection on a flat in a CAT(0) tangent cone

Source: https://mathoverflow.net/questions/349164
Credit: @Skywardeyes

We use the squared-distance characterization of CAT(0) spaces and the radial
scaling identity of metric cones. The flat is parametrized isometrically with
the origin at the tip. The original plane is the case V = EuclideanSpace ℝ (Fin 2).
The last assertion realizes every allowed value in a complete separable CAT(0)
metric cone, hence also in the tangent cone at its tip.
-/

namespace OMA.S_mo_349164

open Set
open scoped InnerProductSpace

variable {X : Type*} [MetricSpace X]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def bracket (o x y : X) : ℝ :=
  (dist o x ^ 2 + dist o y ^ 2 - dist x y ^ 2) / 2

def CAT (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ z : X, ∀ w : X,
    dist z w ^ 2 ≤ (1-t)*dist x w ^ 2 + t*dist y w ^ 2 - t*(1-t)*dist x y ^ 2

def Cone (o : X) : Prop :=
  ∀ x : X, ∀ t : ℝ, 0 ≤ t → ∃ z : X, dist o z = t * dist o x ∧
    dist z x = |1-t| * dist o x ∧ ∀ y, bracket o z y = t * bracket o x y

noncomputable def F (o : X) (i : V → X) (v : X) (h : V) : ℝ := bracket o (i h) v

def Projects (i : V → X) (v : X) (p : V) : Prop :=
  ∀ h, dist v (i p) ≤ dist v (i h)

def cap (r : ℝ) (p : V) : Set V :=
  {q | ‖q‖ ≤ r ∧ ‖p‖ ^ 2 ≤ ⟪p,q⟫_ℝ}

def majorants (f : V → ℝ) : Set V := {q | ∀ h, f h ≤ ⟪h,q⟫_ℝ}

noncomputable def sharpLower (r : ℝ) (p h : V) : ℝ :=
  if ‖p‖^2 * ‖h‖ ≤ -r * ⟪p,h⟫_ℝ then -r * ‖h‖ else
    ⟪p,h⟫_ℝ - Real.sqrt (r^2-‖p‖^2) * ‖h - (⟪p,h⟫_ℝ / ‖p‖^2) • p‖

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    (∀ (X : Type) [MetricSpace X] (o v : X) (i : V → X) (p : V),
      CAT X → Cone o → Isometry i → i 0 = o → Projects i v p →
      let C := majorants (F o i v)
      IsCompact C ∧ Convex ℝ C ∧ p ∈ C ∧ C ⊆ cap (dist o v) p ∧
      (∀ h, IsLeast ((fun q => ⟪h,q⟫_ℝ) '' C) (F o i v h)) ∧
      ∀ h, sharpLower (dist o v) p h ≤ F o i v h ∧ F o i v h ≤ ⟪h,p⟫_ℝ) ∧
    (∀ (r : ℝ) (p h : V) (t : ℝ), ‖p‖ ≤ r → sharpLower r p h ≤ t → t ≤ ⟪h,p⟫_ℝ →
      ∃ (X : Type) (_ : MetricSpace X), CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧
        CAT X ∧ ∃ (o v : X) (i : V → X), Cone o ∧ Isometry i ∧ i 0 = o ∧
          dist o v = r ∧ Projects i v p ∧ F o i v h = t) := by
  sorry

end OMA.S_mo_349164

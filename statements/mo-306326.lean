import Mathlib

/-!
# Clustering critical points of spherical harmonics

Source: https://mathoverflow.net/questions/306326
Credit: @Skywardeyes

The comments by fedja already give the negative answer by equatorial interpolation.
Here we prescribe a regular polygon at every sufficiently small colatitude.
A smooth homogeneous function of nonnegative integer degree on all of Euclidean
space is a polynomial by Taylor expansion at the origin. We impose the ordinary
Laplacian identity. At the selected nonpolar points the two spherical coordinate
derivatives test criticality, and the last coordinate tests the angular radius.
-/

namespace OMA.S_mo_306326
open Real
open scoped ContDiff
noncomputable section

def point (t u : ℝ) : ℝ × ℝ × ℝ := (sin t*cos u,sin t*sin u,cos t)
def angle (d : ℕ) (j : ℤ) : ℝ := 2*π*j/d
def polar (f : ℝ → ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  f (point t u).1 (point t u).2.1 (point t u).2.2

def Harmonic (d : ℕ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  f ≠ 0 ∧ ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) ∧
  (∀ t x y z, f (t*x) (t*y) (t*z) = t^d * f x y z) ∧
  ∀ x y z, deriv (deriv (fun t => f t y z)) x + deriv (deriv (fun t => f x t z)) y +
    deriv (deriv (fun t => f x y t)) z = 0

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ t : ℝ, 0 < t → t ≤ 1/(2*(d:ℝ)^2) →
    ∃ f : ℝ → ℝ → ℝ → ℝ, Harmonic d f ∧
      Function.Injective (fun j : Fin d => point t (angle d j.val)) ∧
      ∀ j : Fin d, let u := angle d j.val
        (point t u).1^2+(point t u).2.1^2+(point t u).2.2^2=1 ∧
        cos (1/(d:ℝ)^2) < (point t u).2.2 ∧
        HasDerivAt (fun s => polar f s u) 0 t ∧
        HasDerivAt (polar f t) 0 u := by
  sorry

end
end OMA.S_mo_306326

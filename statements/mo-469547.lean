import Mathlib

/-!
# Convergence of integral operators' inverses

Source: https://mathoverflow.net/questions/469547
Credit: @Skywardeyes

We interpret convergence in L² and use the canonical continuous representative for sampling.
Both endpoints belong to the mesh, with the source's weight 1/n. On a singular sampled
matrix, the inverse square root on its range is the minimum-norm solution of the square-root
equation. This agrees with ordinary inversion when the matrix is invertible.

Write S for the positive square root of the integral operator. Dense range of S expresses
injectivity. Taking every g is precisely taking every f = Sg in the inverse-square-root domain.
The conclusion provides the continuous representative as well as the convergence result.
-/

namespace OMA.S_mo_469547
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

def unitVol : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitVol := by
  constructor
  simp [unitVol, Real.volume_Ioc]

abbrev H := Lp ℂ 2 unitVol
abbrev I := Icc (0:ℝ) 1
abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))

def node {n : ℕ} (i : Fin (n+1)) : I :=
  ⟨(i.val:ℝ)/n, by
    refine ⟨by positivity, ?_⟩
    by_cases hn : n=0
    · simp [hn]
    have hp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (div_le_one hp).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

def tent (n : ℕ) (j : Fin (n+1)) (x : ℝ) : ℝ := max 0 (1-|n*x-j.val|)

def interpValue (n : ℕ) (z : Fin (n+1) → ℂ) (x : ℝ) : ℂ :=
  ∑ j, tent n j x • z j

def interpolate (n : ℕ) (z : Fin (n+1) → ℂ) : H := by
  have h : MemLp (interpValue n z) 2 unitVol := by
    have hc : Continuous (interpValue n z) := by unfold interpValue tent; fun_prop
    apply MemLp.of_bound hc.aestronglyMeasurable (∑ j, ‖z j‖)
    filter_upwards with x
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tent n j x from le_max_left _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (max_le (by norm_num) (by linarith [abs_nonneg ((n:ℝ)*x-j.val)]))
  exact h.toLp _

def FiniteOutput (K : I → I → ℂ) (f : I → ℂ) (n : ℕ) (y : E n) : Prop :=
  let b : E n := WithLp.toLp 2 (fun i => f (node i))
  ∃ G : E n →L[ℂ] E n,
    (∀ z i, G z i = (n:ℂ)⁻¹ * ∑ j, K (node i) (node j) * z j) ∧
    CFC.sqrt G y = b ∧ ∀ z, CFC.sqrt G z = b → ‖y‖ ≤ ‖z‖

def Conclusion (K : I → I → ℂ) (f : I → ℂ) (g : H) : Prop :=
  (∀ n : ℕ, 0 < n → ∃! y : E n, FiniteOutput K f n y) ∧
  ∀ y : (n : ℕ) → E n, (∀ n : ℕ, 0 < n → FiniteOutput K f n (y n)) →
    Tendsto (fun n => interpolate n (y n)) atTop (𝓝 g)

theorem main :
    ∀ K : I → I → ℂ, Continuous (fun p : I × I => K p.1 p.2) →
    ∀ S : H →L[ℂ] H, S.IsPositive → DenseRange S →
    (∀ g : H, ∀ᵐ t ∂unitVol, ∀ ht : t ∈ Icc (0:ℝ) 1,
      S (S g) t = ∫ y, K ⟨t,ht⟩ (Set.projIcc 0 1 zero_le_one y) * g y ∂unitVol) →
    ∀ g : H,
    ∃ f : I → ℂ, Continuous f ∧
      (∀ᵐ t ∂unitVol, ∀ ht : t ∈ Icc (0:ℝ) 1, S g t = f ⟨t,ht⟩) ∧
      Conclusion K f g := by
  sorry

end
end OMA.S_mo_469547

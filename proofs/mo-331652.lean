import OMAStatements.S_mo_331652
import Mathlib

/-!
# Strong convergence of support projections

Source: MathOverflow question 331652
https://mathoverflow.net/questions/331652

Formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- Sigma
section
open Filter Topology
open scoped InnerProductSpace
namespace MO331652

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- On contractions, strong convergence to zero controls every square-summable
family simultaneously in the sum of squared output norms. -/
theorem sigma_strong_zero (Q : ℕ → H →L[ℂ] H) (hc : ∀ n, ‖Q n‖ ≤ 1)
    (hs : ∀ x, Tendsto (fun n => Q n x) atTop (𝓝 0))
    (ξ : ℕ → H) (hξ : Summable (fun j => ‖ξ j‖^2)) :
    Tendsto (fun n => ∑' j, ‖Q n (ξ j)‖^2) atTop (𝓝 0) := by
  have hb (n j : ℕ) : ‖Q n (ξ j)‖ ≤ ‖ξ j‖ :=
    ((Q n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hc n))
  have ht (j : ℕ) : Tendsto (fun n => ‖Q n (ξ j)‖^2) atTop (𝓝 0) := by
    simpa using (hs (ξ j)).norm.pow 2
  have hdom (n j : ℕ) : ‖‖Q n (ξ j)‖^2‖ ≤ ‖ξ j‖^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb n j) 2
  simpa using tendsto_tsum_of_dominated_convergence (g:=fun _ => 0) (f:=fun n j => ‖Q n (ξ j)‖^2) hξ ht (Eventually.of_forall hdom)

/-- The matrix coefficients converge to zero, with no norm bound needed. -/
theorem wot_zero (Q : ℕ → H →L[ℂ] H)
    (hs : ∀ x, Tendsto (fun n => Q n x) atTop (𝓝 0)) (x y : H) :
    Tendsto (fun n => ⟪y, Q n x⟫_ℂ) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x:=y)).inner (𝕜:=ℂ) (hs x)

end MO331652
end

-- Ultraweak
section
open Filter Topology
open scoped InnerProductSpace
namespace MO331652

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem square_summable (T : H →L[ℂ] H) (hc : ‖T‖ ≤ 1)
    (ξ : ℕ → H) (hξ : Summable (fun j => ‖ξ j‖^2)) :
    Summable (fun j => ‖T (ξ j)‖^2) :=
  hξ.of_nonneg_of_le (fun _ => sq_nonneg _) fun j =>
    pow_le_pow_left₀ (norm_nonneg _) ((T.le_opNorm (ξ j)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hc)) 2

/-- The sums defining ultraweak tests converge absolutely and tend to zero. -/
theorem ultraweak_zero (Q : ℕ → H →L[ℂ] H) (hc : ∀ n, ‖Q n‖ ≤ 1)
    (hs : ∀ x, Tendsto (fun n => Q n x) atTop (𝓝 0))
    (ξ η : ℕ → H) (hξ : Summable (fun j => ‖ξ j‖^2))
    (hη : Summable (fun j => ‖η j‖^2)) :
    (∀ n, Summable (fun j => ‖⟪η j, Q n (ξ j)⟫_ℂ‖)) ∧
    Tendsto (fun n => ∑' j, ⟪η j, Q n (ξ j)⟫_ℂ) atTop (𝓝 0) := by
  have hb (n j : ℕ) : ‖⟪η j, Q n (ξ j)⟫_ℂ‖ ≤ ‖ξ j‖^2 + ‖η j‖^2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h := ((Q n).le_opNorm (ξ j)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hc n))
    apply (mul_le_mul_of_nonneg_left h (norm_nonneg (η j))).trans
    nlinarith [sq_nonneg (‖ξ j‖ - ‖η j‖)]
  have hsum : Summable (fun j => ‖ξ j‖^2 + ‖η j‖^2) := hξ.add hη
  refine ⟨fun n => hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (hb n),?_⟩
  simpa using tendsto_tsum_of_dominated_convergence
    (f:=fun n j => ⟪η j, Q n (ξ j)⟫_ℂ) (g:=fun _ => 0) hsum
    (fun j => wot_zero Q hs (ξ j) (η j)) (Eventually.of_forall hb)

end MO331652
end

-- Support
section
open Filter Topology Submodule
open scoped InnerProductSpace
noncomputable section
namespace MO331652
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def space (b : H →L[ℂ] H) := (LinearMap.range b.toLinearMap).topologicalClosure

theorem space_has (b : H →L[ℂ] H) : (space b).HasOrthogonalProjection := by
  have hc : IsClosed (space b : Set H) := (LinearMap.range b.toLinearMap).isClosed_topologicalClosure
  have : CompleteSpace (space b) := hc.completeSpace_coe
  exact HasOrthogonalProjection.ofCompleteSpace _

def supportProj (b : H →L[ℂ] H) : H →L[ℂ] H := by
  have := space_has b
  exact (space b).starProjection

omit [CompleteSpace H] in
theorem nested_error (U V : Submodule ℂ H) [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (hu : U ≤ V) (x : H) (y : U) :
    ‖V.starProjection x - U.starProjection x‖ ≤ ‖V.starProjection x - y‖ := by
  have he : U.starProjection (V.starProjection x) = U.starProjection x :=
    DFunLike.congr_fun (starProjection_comp_starProjection_of_le hu) x
  rw [← he,starProjection_minimal]
  exact ciInf_le (show BddBelow (Set.range fun z : U => ‖V.starProjection x - z‖) from
    ⟨0,by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩) y

theorem support_convergence (b : H →L[ℂ] H) (a : ℕ → H →L[ℂ] H)
    (hle : ∀ n, space (a n) ≤ space b)
    (hs : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    ∀ x, Tendsto (fun n => supportProj (a n) x) atTop (𝓝 (supportProj b x)) := by
  have hb := space_has b
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hx : supportProj b x ∈ space b := by
    rw [supportProj,starProjection_apply]
    exact Subtype.coe_prop _
  unfold space at hx
  rw [← SetLike.mem_coe,topologicalClosure_coe] at hx
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp hx (ε/2) (half_pos he)
  change dist (supportProj b x) (b y) < ε/2 at hy
  filter_upwards [Metric.tendsto_nhds.mp (hs y) (ε/2) (half_pos he)] with n hn
  have hm : a n y ∈ space (a n) :=
    (LinearMap.range (a n).toLinearMap).le_topologicalClosure ⟨y,rfl⟩
  have ha := space_has (a n)
  have ht := nested_error _ _ (hle n) x ⟨a n y,hm⟩
  rw [dist_comm,dist_eq_norm]
  refine ht.trans_lt ?_
  change ‖supportProj b x - a n y‖ < ε
  rw [← dist_eq_norm]
  exact (dist_triangle _ (b y) _).trans_lt (by rw [dist_comm (b y)]; linarith)

theorem support_sigma (b : H →L[ℂ] H) (a : ℕ → H →L[ℂ] H)
    (hle : ∀ n, space (a n) ≤ space b)
    (hs : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (b x)))
    (ξ : ℕ → H) (hξ : Summable (fun j => ‖ξ j‖^2)) :
    Tendsto (fun n => ∑' j, ‖supportProj b (ξ j) - supportProj (a n) (ξ j)‖^2)
      atTop (𝓝 0) := by
  let Q := fun n => supportProj b - supportProj (a n)
  have hc (n : ℕ) : ‖Q n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    have hb := space_has b
    have ha := space_has (a n)
    have h := nested_error _ _ (hle n) x 0
    simpa [Q,supportProj] using h.trans (by simpa using norm_starProjection_apply_le (space b) x :
      ‖(space b).starProjection x - ((0 : space (a n)) : H)‖ ≤ ‖x‖)
  have hz (x : H) : Tendsto (fun n => Q n x) atTop (𝓝 0) := by
    simpa [Q] using (tendsto_const_nhds (x := supportProj b x)).sub (support_convergence b a hle hs x)
  exact sigma_strong_zero Q hc hz ξ hξ

end MO331652
end
end

-- Package
section
theorem OMA.solution : type_of% @OMA.S_mo_331652.main := by
  exact @MO331652.support_convergence
end

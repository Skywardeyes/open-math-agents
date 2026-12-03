import OMAStatements.S_mo_387118
import Mathlib

/-!
# Motion of the nearest point admitting a perturbed normal

Source: user176426, MathOverflow question 387118
https://mathoverflow.net/questions/387118

Formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- Geometry
section
open Filter Topology Set MeasureTheory
noncomputable section
namespace MO387118
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped RealInnerProductSpace
open ContinuousLinearMap

omit [FiniteDimensional ℝ E] in
private theorem lower_of_form (A : E →L[ℝ] E) {a : ℝ}
    (ha : ∀ x, a * ‖x‖^2 ≤ ⟪A x,x⟫) (x : E) : a * ‖x‖ ≤ ‖A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  simpa [sq, mul_assoc] using (ha x).trans (real_inner_le_norm (A x) x)

theorem invert_shape (A : E →L[ℝ] E) {a : ℝ} (ha : 0 < a)
    (hc : ∀ x, a * ‖x‖^2 ≤ ⟪A x,x⟫) :
    ∃ S : E ≃L[ℝ] E, S.toContinuousLinearMap = A ∧ ∀ y, a * ‖S.symm y‖ ≤ ‖y‖ := by
  have hi : Function.Injective A.toLinearMap := by
    intro x y h
    change A x = A y at h
    by_contra hn
    have hp := mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    have he := lower_of_form A hc (x-y)
    rw [map_sub,h,sub_self,norm_zero] at he
    exact hp.not_ge he
  let S := (LinearEquiv.ofInjectiveEndo A.toLinearMap hi).toContinuousLinearEquiv
  refine ⟨S, ?_, fun y => ?_⟩
  · ext x
    rfl
  · have he := lower_of_form A hc (S.symm y)
    change a * ‖S.symm y‖ ≤ ‖S (S.symm y)‖ at he
    simpa using he

theorem tangent_bound (P : E →ₗᵢ[ℝ] V) (v : V) :
    ‖P.toContinuousLinearMap.adjoint v‖ ≤ ‖v‖ := by
  let x := P.toContinuousLinearMap.adjoint v
  change ‖x‖ ≤ ‖v‖
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  calc
    _ = ⟪x,x⟫ := by rw [real_inner_self_eq_norm_sq, sq]
    _ = ⟪v,P x⟫ := adjoint_inner_left _ _ _
    _ ≤ ‖v‖ * ‖P x‖ := real_inner_le_norm _ _
    _ = _ := by rw [P.norm_map]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem normal_deriv (G : E → V →L[ℝ] E) (T : E →L[ℝ] V →L[ℝ] E)
    (ν : V) (ht : HasStrictFDerivAt G T 0) :
    HasStrictFDerivAt (Function.uncurry (fun v x => G x (ν+v)))
      ((T.flip ν).comp (ContinuousLinearMap.snd ℝ V E) +
       (G 0).comp (ContinuousLinearMap.fst ℝ V E)) (0,0) := by
  have ht' : HasStrictFDerivAt G T (Prod.snd ((0:V),(0:E))) := ht
  have hx := ht'.comp ((0:V),(0:E)) (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((0:V),(0:E))))
  have hv := (hasStrictFDerivAt_const ν ((0:V),(0:E)) (𝕜 := ℝ)).add hasStrictFDerivAt_fst
  convert hx.clm_apply hv using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro z
  simp [add_comm]
end MO387118
end
end

-- Nearest
section
open Filter Topology Set MeasureTheory
noncomputable section
namespace MO387118
variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E]

def Closest (N : V → V → Prop) (p w y : V) : Prop :=
  N y w ∧ ∀ z, N z w → ‖y-p‖ ≤ ‖z-p‖

theorem nearest_graph (N : V → V → Prop) (ν : V) (φ : E → V) (F : V → E → E)
    (cover : ∀ U ∈ 𝓝 (0:E), ∀ᶠ y in 𝓝 (φ 0), ∀ w, N y w → ∃ x ∈ U, φ x = y)
    (chart : ∀ᶠ x in 𝓝 (0:E), ∀ v, N (φ x) (ν+v) ↔ F v x = 0)
    (u : V → E) (hu : u 0 = 0) (cu : ContinuousAt u 0) (cp : ContinuousAt φ 0)
    (graph : ∀ᶠ z : V × E in 𝓝 (0,0), F z.1 z.2 = 0 ↔ z.2 = u z.1) :
    ∀ᶠ v in 𝓝 (0:V), ∀ y, Closest N (φ 0) (ν+v) y ↔ y = φ (u v) := by
  obtain ⟨S,hs,U,ht,hsub⟩ := mem_nhds_prod_iff.mp graph
  let W := U ∩ {x | ∀ v, N (φ x) (ν+v) ↔ F v x = 0}
  have hw : W ∈ 𝓝 (0:E) := inter_mem ht chart
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (cover W hw)
  have tu : Tendsto u (𝓝 0) (𝓝 0) := hu ▸ cu.tendsto
  have tp := cp.tendsto.comp tu
  filter_upwards [hs, tu hw, tp (Metric.ball_mem_nhds (φ 0) hr)] with v hv hx hy
  have hn : N (φ (u v)) (ν+v) := (hx.2 v).mpr
    ((hsub (show (v,u v) ∈ S ×ˢ U from ⟨hv,hx.1⟩)).mpr rfl)
  have unique (z : V) (hz : N z (ν+v)) (hle : ‖z-φ 0‖ ≤ ‖φ (u v)-φ 0‖) :
      z = φ (u v) := by
    have hb : z ∈ Metric.ball (φ 0) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hle.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    obtain ⟨x,hx',rfl⟩ := hball hb (ν+v) hz
    exact congrArg φ ((hsub (show (v,x) ∈ S ×ˢ U from ⟨hv,hx'.1⟩)).mp ((hx'.2 v).mp hz))
  intro y
  constructor
  · exact fun h => unique y h.1 (h.2 _ hn)
  · rintro rfl
    refine ⟨hn, fun z hz => ?_⟩
    by_contra! h
    exact h.ne (congrArg (fun t => ‖t-φ 0‖) (unique z hz h.le))
end MO387118
end
end

-- Implicit
section
open Filter Topology
namespace MO387118

theorem implicit_graph {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : V → E → E) (A : E ≃L[ℝ] E) (B : V →L[ℝ] E) (h0 : F 0 0 = 0)
    (hd : HasStrictFDerivAt (Function.uncurry F)
      (A.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ V E) +
        B.comp (ContinuousLinearMap.fst ℝ V E)) (0,0)) :
    ∃ u : V → E, u 0 = 0 ∧ HasStrictFDerivAt u (-(A.symm.toContinuousLinearMap.comp B)) 0 ∧
      (∀ᶠ z : V × E in 𝓝 (0,0), F z.1 z.2 = 0 ↔ z.2 = u z.1) := by
  let := FiniteDimensional.complete ℝ V
  let := FiniteDimensional.complete ℝ E
  let D := A.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ V E) +
    B.comp (ContinuousLinearMap.fst ℝ V E)
  have hA : D.comp (ContinuousLinearMap.inr ℝ V E) = A.toContinuousLinearMap := by
    ext
    simp [D]
  have hB : D.comp (ContinuousLinearMap.inl ℝ V E) = B := by
    ext
    simp [D]
  have hi : (D.comp (ContinuousLinearMap.inr ℝ V E)).IsInvertible := ⟨A,hA.symm⟩
  have he := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
  refine ⟨hd.implicitFunctionOfProdDomain hi,he.self_of_nhds.mp rfl,?_,?_⟩
  · have h := hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hi
    change HasStrictFDerivAt _ (-((D.comp (ContinuousLinearMap.inr ℝ V E)).inverse.comp
      (D.comp (ContinuousLinearMap.inl ℝ V E)))) 0 at h
    simpa only [hA,hB,ContinuousLinearMap.inverse_equiv] using h
  · filter_upwards [he] with z hz
    exact ⟨fun h => (hz.mp (h.trans h0.symm)).symm,fun h => (hz.mpr h.symm).trans h0⟩

end MO387118
end

-- Average
section
open MeasureTheory Set Filter Topology
namespace MO387118

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem sphere_integrable (μ : Measure V) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ e ∂μ, ‖e‖ = 1) {f : V → ℝ}
    (hf : ContinuousOn f (Metric.sphere (0:V) 1)) : Integrable f μ := by
  have hm : ∀ᵐ e ∂μ, e ∈ Metric.sphere (0:V) 1 := by
    simpa [Metric.mem_sphere] using hs
  have hi : IntegrableOn f (Metric.sphere (0:V) 1) μ :=
    hf.integrableOn_compact (isCompact_sphere _ _)
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] using hi

theorem average_le (μ : Measure V) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ e ∂μ, ‖e‖ = 1) (L : V →L[ℝ] V) {c : ℝ}
    (hc : ∀ e, ‖L e‖ ≤ c * ‖e‖) : (∫ e, ‖L e‖ ∂μ) ≤ c := by
  have hi := sphere_integrable μ hs L.continuous.norm.continuousOn
  calc
    _ ≤ ∫ _ : V, c ∂μ := integral_mono_ae hi (integrable_const _) (by
      filter_upwards [hs] with e he
      simpa only [he, mul_one] using hc e)
    _ = c := by simp

theorem average_linearization (μ : Measure V) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ e ∂μ, ‖e‖ = 1) {q : V → V} {L : V →L[ℝ] V}
    (h : HasStrictFDerivAt q L 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, |(∫ e, ‖q (δ • e) - q 0‖ ∂μ) -
      δ * ∫ e, ‖L e‖ ∂μ| ≤ ε * δ := by
  obtain ⟨K,s,hs₀,hK⟩ := h.exists_lipschitzOnWith
  have ho := h.hasFDerivAt.isLittleO.bound he
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp (inter_mem hs₀ ho)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with δ (hδ : 0 < δ) (hδr : δ < r)
  have hball (e : V) (he : ‖e‖ = 1) : δ • e ∈ Metric.ball (0:V) r := by
    simpa [Metric.mem_ball,norm_smul,abs_of_pos hδ,he] using hδr
  have hc : ContinuousOn (fun e : V => q (δ • e)) (Metric.sphere (0:V) 1) :=
    hK.continuousOn.comp (continuous_const.smul continuous_id).continuousOn
      (fun e he => (hrb (hball e (by simpa [Metric.mem_sphere] using he))).1)
  have hi : Integrable (fun e => ‖q (δ • e) - q 0‖) μ := sphere_integrable μ hs (hc.sub (continuousOn_const (c := q 0))).norm
  have hj := (sphere_integrable μ hs L.continuous.norm.continuousOn).const_mul δ
  rw [← integral_const_mul, ← integral_sub hi hj, ← Real.norm_eq_abs]
  have hp : ∀ᵐ e ∂μ, ‖‖q (δ • e) - q 0‖ - δ * ‖L e‖‖ ≤ ε * δ := by
    filter_upwards [hs] with e he
    have hx := (hrb (hball e he)).2
    have hy : ‖q (δ • e) - q 0 - L (δ • e)‖ ≤ ε * δ := by
      change ‖q (δ • e) - q 0 - L (δ • e - 0)‖ ≤ ε * ‖δ • e - 0‖ at hx
      simpa [norm_smul, abs_of_pos hδ, he] using hx
    simpa [norm_smul,abs_of_pos hδ] using (abs_norm_sub_norm_le ..).trans hy
  simpa using norm_integral_le_of_norm_le_const hp

end MO387118
end

-- Entry
section
open Filter Topology Set MeasureTheory
noncomputable section
namespace MO387118
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped RealInnerProductSpace

theorem normal_variation [MeasurableSpace V] [BorelSpace V]
    (N : V → V → Prop) (ν : V) (φ : E → V) (P : E →ₗᵢ[ℝ] V)
    (T : E →L[ℝ] V →L[ℝ] E) (a : ℝ) (ha : 0 < a)
    (hp : HasStrictFDerivAt φ P.toContinuousLinearMap 0)
    (ht : HasStrictFDerivAt (fun x => (fderiv ℝ φ x).adjoint) T 0)
    (hn : P.toContinuousLinearMap.adjoint ν = 0)
    (hc : ∀ x, a * ‖x‖^2 ≤ ⟪T x ν,x⟫)
    (cover : ∀ U ∈ 𝓝 (0:E), ∀ᶠ y in 𝓝 (φ 0), ∀ w, N y w → ∃ x ∈ U, φ x = y)
    (chart : ∀ᶠ x in 𝓝 (0:E), ∀ w, N (φ x) w ↔ (fderiv ℝ φ x).adjoint w = 0)
    (μ : Measure V) [IsProbabilityMeasure μ] (hs : ∀ᵐ e ∂μ, ‖e‖ = 1) :
    ∃ (q : V → V) (L : V →L[ℝ] V) (S : E ≃L[ℝ] E),
      S.toContinuousLinearMap = T.flip ν ∧
      (∀ v, L v = P (-(S.symm (P.toContinuousLinearMap.adjoint v)))) ∧
      q 0 = φ 0 ∧ HasStrictFDerivAt q L 0 ∧
      (∀ᶠ v in 𝓝 (0:V), ∀ y, Closest N (φ 0) (ν+v) y ↔ y = q v) ∧
      (∀ v, ‖L v‖ ≤ (1/a) * ‖P.toContinuousLinearMap.adjoint v‖) ∧
      (∫ e, ‖L e‖ ∂μ) ≤ 1/a ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ δ : ℝ in 𝓝[>] 0,
        |(∫ e, ‖q (δ • e) - φ 0‖ ∂μ) - δ * ∫ e, ‖L e‖ ∂μ| ≤ ε * δ ∧
        (∫ e, ‖q (δ • e) - φ 0‖ ∂μ) ≤ (1/a + ε) * δ := by
  obtain ⟨S,hS,hb⟩ := invert_shape (T.flip ν) ha hc
  let B := P.toContinuousLinearMap.adjoint
  let F := fun v x => (fderiv ℝ φ x).adjoint (ν+v)
  have hD := normal_deriv _ T ν ht
  rw [hp.hasFDerivAt.fderiv, ← hS] at hD
  have h0 : F 0 0 = 0 := by simpa [F,hp.hasFDerivAt.fderiv] using hn
  obtain ⟨u,hu,du,hg⟩ := implicit_graph F S B h0 hD
  let q := φ ∘ u
  let L := P.toContinuousLinearMap.comp (-(S.symm.toContinuousLinearMap.comp B))
  have hq : q 0 = φ 0 := by simp [q,hu]
  have hp' : HasStrictFDerivAt φ P.toContinuousLinearMap (u 0) := hu.symm ▸ hp
  have dq : HasStrictFDerivAt q L 0 := hp'.comp 0 du
  have hL (v : V) : L v = P (-(S.symm (B v))) := rfl
  have hbound (v : V) : ‖L v‖ ≤ (1/a) * ‖B v‖ := by
    rw [hL,P.norm_map,norm_neg,one_div,inv_mul_eq_div,le_div_iff₀ ha,mul_comm]
    exact hb _
  have hav := average_le μ hs L (c := 1/a) (fun v => (hbound v).trans
    (mul_le_mul_of_nonneg_left (tangent_bound P v) (by positivity)))
  refine ⟨q,L,S,hS,hL,hq,dq,?_,hbound,hav,?_⟩
  · apply nearest_graph N ν φ F cover _ u hu du.continuousAt hp.continuousAt hg
    filter_upwards [chart] with x hx v
    exact hx (ν+v)
  · intro ε he
    have ht' := average_linearization μ hs dq he
    rw [hq] at ht'
    filter_upwards [ht', self_mem_nhdsWithin] with δ hδ hd
    change 0 < δ at hd
    exact ⟨hδ, by nlinarith [(abs_le.mp hδ).2, mul_le_mul_of_nonneg_left hav hd.le]⟩
end MO387118
end
end

-- Isotropic
section
open MeasureTheory Set Module Finset
open scoped InnerProductSpace

namespace MO387118

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem frame_sq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ W) (v : W) :
    ∑ i, ⟪v,b i⟫_ℝ ^ 2 = ‖v‖^2 := by
  calc
    _ = ∑ i, ⟪v,b i⟫_ℝ * ⟪b i,v⟫_ℝ := by
      apply sum_congr rfl
      intro i _
      rw [real_inner_comm (b i) v, sq]
    _ = _ := by rw [b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]

theorem isotropic_coordinate (μ : Measure V) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ e ∂μ, ‖e‖ = 1)
    (rot : ∀ T : V ≃ₗᵢ[ℝ] V, MeasurePreserving T μ μ)
    (x : V) (hx : ‖x‖ = 1) :
    (∫ e, ⟪e,x⟫_ℝ ^ 2 ∂μ) = 1 / finrank ℝ V := by
  let b := stdOrthonormalBasis ℝ V
  have hi (v : V) : Integrable (fun e => ⟪e,v⟫_ℝ ^ 2) μ :=
    sphere_integrable μ hs (by fun_prop)
  have eq (i) : (∫ e, ⟪e,b i⟫_ℝ ^ 2 ∂μ) = ∫ e, ⟪e,x⟫_ℝ ^ 2 ∂μ := by
    let T := (ℝ ∙ (x - b i))ᗮ.reflection
    have ht : T x = b i := Submodule.reflection_sub (hx.trans (b.norm_eq_one i).symm)
    have he := (rot T).integral_comp T.toHomeomorph.measurableEmbedding
      (fun e => ⟪e,T x⟫_ℝ ^ 2)
    simp only [T.inner_map_map] at he
    rw [ht] at he
    exact he.symm
  have he : (finrank ℝ V : ℝ) * (∫ e, ⟪e,x⟫_ℝ ^ 2 ∂μ) = 1 := by
    calc
      _ = ∫ e, ∑ i, ⟪e,b i⟫_ℝ ^ 2 ∂μ := by
        rw [integral_finsetSum _ (fun i _ => hi (b i))]
        simp_rw [eq]
        simp
      _ = ∫ _ : V, (1:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hs] with e he
        simp [frame_sq,he]
      _ = 1 := by simp
  exact (eq_div_iff (left_ne_zero_of_mul (he.symm ▸ one_ne_zero))).mpr
    ((mul_comm ..).trans he)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [CompleteSpace V]

theorem isotropic_projection_sq (μ : Measure V) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ e ∂μ, ‖e‖ = 1)
    (rot : ∀ T : V ≃ₗᵢ[ℝ] V, MeasurePreserving T μ μ)
    (P : E →ₗᵢ[ℝ] V) :
    (∫ e, ‖P.toContinuousLinearMap.adjoint e‖^2 ∂μ) =
      (finrank ℝ E : ℝ) / finrank ℝ V := by
  let b := stdOrthonormalBasis ℝ E
  have he (v : V) : ‖P.toContinuousLinearMap.adjoint v‖^2 =
      ∑ i, ⟪v,P (b i)⟫_ℝ ^ 2 := by
    rw [← frame_sq b]
    simp only [ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hi (i) : Integrable (fun e => ⟪e,P (b i)⟫_ℝ ^ 2) μ :=
    sphere_integrable μ hs (by fun_prop)
  have eq (i) := isotropic_coordinate μ hs rot (P (b i)) (by simp)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [eq]
  simp [div_eq_mul_inv]

theorem isotropic_bound (μ : Measure V) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ e ∂μ, ‖e‖ = 1)
    (rot : ∀ T : V ≃ₗᵢ[ℝ] V, MeasurePreserving T μ μ)
    (P : E →ₗᵢ[ℝ] V) (L : V →L[ℝ] V) {c : ℝ} (hc : 0 ≤ c)
    (hL : ∀ v, ‖L v‖ ≤ c * ‖P.toContinuousLinearMap.adjoint v‖) :
    (∫ e, ‖L e‖ ∂μ) ≤ c * Real.sqrt ((finrank ℝ E : ℝ) / finrank ℝ V) := by
  let f := fun e => ‖P.toContinuousLinearMap.adjoint e‖
  let m := ∫ e, f e ∂μ
  have hf : Continuous f := P.toContinuousLinearMap.adjoint.continuous.norm
  have hi := sphere_integrable μ hs hf.continuousOn
  have hi2 : Integrable (fun e => f e ^ 2) μ :=
    sphere_integrable μ hs ((hf.pow 2).continuousOn)
  calc
    _ ≤ ∫ e, c * f e ∂μ := integral_mono
      (sphere_integrable μ hs L.continuous.norm.continuousOn) (hi.const_mul _) hL
    _ = c * m := integral_const_mul ..
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply Real.le_sqrt_of_sq_le
      rw [← isotropic_projection_sq μ hs rot P]
      have he : (∫ e, (2*m)*f e ∂μ) ≤ ∫ e, f e ^ 2 + m^2 ∂μ :=
        integral_mono (hi.const_mul _) (hi2.add (integrable_const _))
          (fun e => by change (2*m)*f e ≤ f e ^ 2 + m^2; nlinarith [sq_nonneg (f e-m)])
      rw [integral_const_mul, integral_add hi2 (integrable_const _), integral_const] at he
      simp only [probReal_univ, one_smul] at he
      change m^2 ≤ ∫ e, f e ^ 2 ∂μ
      change 2*m*m ≤ (∫ e, f e ^ 2 ∂μ) + m^2 at he
      linarith

end MO387118
end

-- Package
section
theorem OMA.solution : type_of% @OMA.S_mo_387118.main := by
  exact @MO387118.normal_variation
end

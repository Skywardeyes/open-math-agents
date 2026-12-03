import OMAStatements.S_mo_469547
import Mathlib

/-!
# Convergence of sampled inverse square roots

Source: tsnao, MathOverflow question 469547
https://mathoverflow.net/questions/469547

Formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- Hilbert
section
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace MO469547
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def MinSol (B : H →L[ℂ] H) (y x : H) : Prop :=
  B x = y ∧ ∀ z, B z = y → ‖x‖ ≤ ‖z‖

def rootAA (A : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt (A * A.adjoint)


open ContinuousLinearMap

lemma rootAA_self (A : H →L[ℂ] H) : (rootAA A).adjoint = rootAA A :=
  (CFC.sqrt_nonneg (A * A.adjoint)).star_eq

lemma rootAA_norm (A : H →L[ℂ] H) (x : H) : ‖A.adjoint x‖ = ‖rootAA A x‖ := by
  have hs : rootAA A * rootAA A = A * A.adjoint :=
    CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg A)
  have e : ⟪A.adjoint x, A.adjoint x⟫_ℂ = ⟪rootAA A x, rootAA A x⟫_ℂ := by
    rw [adjoint_inner_left, ← mul_apply_eq_comp A A.adjoint, ← hs, mul_apply_eq_comp,
      ← adjoint_inner_left, rootAA_self]
  simpa using congrArg norm e

private theorem bounded_preimage (A : H →L[ℂ] H) (g : H) :
    ∃ x, rootAA A x = A g ∧ ‖x‖ ≤ ‖g‖ := by
  let B := (rootAA A).toLinearMap
  obtain ⟨r, hr⟩ := B.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr B.surjective_rangeRestrict)
  have right (v : B.range) : rootAA A (r v) = (v : H) :=
    congrArg Subtype.val (LinearMap.congr_fun hr v)
  let L := (InnerProductSpace.toDual ℂ H (A g)).toLinearMap.comp r
  have bound (v : B.range) : ‖L v‖ ≤ ‖g‖ * ‖v‖ := by
    change ‖⟪A g, r v⟫_ℂ‖ ≤ _
    rw [← adjoint_inner_right]
    simpa only [rootAA_norm, right] using! norm_inner_le_norm (𝕜 := ℂ) g (A.adjoint (r v))
  obtain ⟨F, hf, he⟩ := exists_extension_norm_eq B.range (L.mkContinuous _ bound)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm F, ext_inner_right ℂ fun y => ?_, ?_⟩
  · have hy : A.adjoint (r (B.rangeRestrict y)) = A.adjoint y := by
      rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, rootAA_norm, map_sub, right]
      simp [B]
    rw [← rootAA_self A, adjoint_inner_left, InnerProductSpace.toDual_symm_apply]
    change F (B.rangeRestrict y : H) = _
    rw [hf]
    change ⟪A g, r (B.rangeRestrict y)⟫_ℂ = _
    rw [← adjoint_inner_right, hy, adjoint_inner_right]
  · rw [LinearIsometryEquiv.norm_map, he]
    exact L.mkContinuous_norm_le (norm_nonneg _) bound

omit [CompleteSpace H] in
lemma MinSol.unique {B : H →L[ℂ] H} {y x z : H}
    (hx : MinSol B y x) (hz : MinSol B y z) : x = z := by
  have hm := hx.2 ((2:ℂ)⁻¹ • (x+z)) (by rw [map_smul, map_add, hx.1, hz.1, ← two_smul ℂ]; simp)
  rw [norm_smul] at hm
  norm_num at hm
  have h := hz.2 x hx.1
  have he := parallelogram_law_with_norm ℂ x z
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (x-z), norm_nonneg z, norm_nonneg x, norm_nonneg (x+z)]

theorem minSol_rootAA (A : H →L[ℂ] H) (g : H) :
    ∃! x, MinSol (rootAA A) (A g) x := by
  let K := (rootAA A).ker
  have : CompleteSpace K := (rootAA A).isClosed_ker.completeSpace_coe
  obtain ⟨w, hw, _⟩ := bounded_preimage A g
  have hk : K.starProjection w ∈ K := (K.orthogonalProjectionOnto w).property
  have he : MinSol (rootAA A) (A g) (w - K.starProjection w) := by
    refine ⟨by rw [map_sub, hw, show rootAA A (K.starProjection w) = 0 from hk, sub_zero], fun z hz => ?_⟩
    have hz' : w-z ∈ K := show rootAA A (w-z) = 0 by rw [map_sub, hw, hz, sub_self]
    rw [Submodule.starProjection_minimal]
    have h := ciInf_le (f := fun v : K => ‖w - (v:H)‖)
      ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ ⟨w-z,hz'⟩
    simpa using h
  exact ⟨_, he, fun _ hz => hz.unique he⟩

theorem norm_minSol_rootAA {A : H →L[ℂ] H} {g x : H}
    (hx : MinSol (rootAA A) (A g) x) : ‖x‖ ≤ ‖g‖ := by
  obtain ⟨w, hw, hl⟩ := bounded_preimage A g
  exact (hx.2 w hw).trans hl


lemma tendsto_rootAA {S : H →L[ℂ] H} (hS : S.IsPositive)
    {A : ℕ → H →L[ℂ] H} (ha : Tendsto A atTop (𝓝 S)) :
    Tendsto (fun n => rootAA (A n)) atTop (𝓝 S) := by
  have hs := (nonneg_iff_isPositive S).2 hS
  have hcont : Continuous (fun T : H →L[ℂ] H => rootAA T) :=
    CFC.continuousOn_sqrt.comp_continuous
      (show Continuous (fun T : H →L[ℂ] H => T * star T) by fun_prop)
      (fun T => mul_star_self_nonneg T)
  have he : rootAA S = S := by
    unfold rootAA
    rw [← star_eq_adjoint, hS.isSelfAdjoint.star_eq, CFC.sqrt_mul_self S hs]
  simpa only [he, Function.comp_def] using (hcont.tendsto S).comp ha

omit [CompleteSpace H] in
private lemma tendsto_apply_fixed {S : H →L[ℂ] H} {A : ℕ → H →L[ℂ] H}
    (ha : Tendsto A atTop (𝓝 S)) (v : H) : Tendsto (fun n => A n v) atTop (𝓝 (S v)) :=
  ((show Continuous (fun T : H →L[ℂ] H => T v) by fun_prop).tendsto S).comp ha

theorem tendsto_minSol {S : H →L[ℂ] H} (hS : S.IsPositive) (hd : DenseRange S)
    {A : ℕ → H →L[ℂ] H} (ha : Tendsto A atTop (𝓝 S)) (g : H)
    {x : ℕ → H} (hx : ∀ n, MinSol (rootAA (A n)) (A n g) (x n)) :
    Tendsto x atTop (𝓝 g) := by
  have hb := tendsto_rootAA hS ha
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε^2 / (8*(‖g‖+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd' : δ * (8*(‖g‖+1)) = ε^2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨y,hy⟩ := hd.exists_dist_lt g (half_pos hδ)
  have h1 : ∀ᶠ n in atTop, ‖g - rootAA (A n) y‖ < δ :=
    (tendsto_const_nhds.sub (tendsto_apply_fixed hb y)).norm.eventually
      (gt_mem_nhds (by rw [← dist_eq_norm]; linarith))
  have h2 : Tendsto (fun n => ‖⟪A n g - rootAA (A n) g, y⟫_ℂ‖) atTop (𝓝 0) := by
    simpa only [sub_self, inner_zero_left, norm_zero] using
      (((tendsto_apply_fixed ha g).sub (tendsto_apply_fixed hb g)).inner
        (tendsto_const_nhds (x := y)) (𝕜 := ℂ)).norm
  filter_upwards [h1, h2.eventually (gt_mem_nhds (show 0 < ε^2/8 by positivity))] with n hn hn'
  have hnorm := norm_minSol_rootAA (hx n)
  have hv : ‖x n-g‖ ≤ 2*‖g‖ := by linarith [norm_sub_le (x n) g]
  have e : ⟪x n-g,g⟫_ℂ =
      ⟪x n-g,g-rootAA (A n) y⟫_ℂ + ⟪A n g - rootAA (A n) g,y⟫_ℂ := by
    rw [← (hx n).1, ← map_sub, ← rootAA_self (A n), adjoint_inner_left,
      rootAA_self, inner_sub_right, sub_add_cancel]
  have hv' : ‖⟪x n-g,g⟫_ℂ‖ ≤ 2*‖g‖*δ + ε^2/8 := by
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul hv hn.le (norm_nonneg _) (by positivity))) hn'.le)
  have hr := (abs_le.mp (Complex.abs_re_le_norm ⟪x n-g,g⟫_ℂ)).1
  have hr' : Complex.re ⟪x n-g,g⟫_ℂ = Complex.re ⟪x n,g⟫_ℂ - ‖g‖^2 := by
    rw [inner_sub_left, Complex.sub_re, inner_self_eq_norm_sq_to_K]
    congr 1
    change ((‖g‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hr'] at hr
  rw [dist_eq_norm]
  have he := norm_sub_sq (𝕜 := ℂ) (x n) g
  change ‖x n-g‖^2 = ‖x n‖^2 - 2*Complex.re ⟪x n,g⟫_ℂ + ‖g‖^2 at he
  nlinarith [norm_nonneg (x n), norm_nonneg g, norm_nonneg (x n-g)]
end MO469547
end
end

-- GridDefs
section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section
namespace MO469547

def unitVol : Measure ℝ := volume.restrict (Ioc 0 1)

instance unitVol_probability : IsProbabilityMeasure unitVol := by
  constructor
  simp [unitVol, Real.volume_Ioc]

abbrev H := Lp ℂ 2 unitVol

def node {n : ℕ} (i : Fin (n+1)) : Icc (0:ℝ) 1 :=
  ⟨(i.val:ℝ)/n, by
    refine ⟨by positivity, ?_⟩
    by_cases hn : n=0
    · simp [hn]
    have hp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (div_le_one hp).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

def cell {m : ℕ} (i : Fin m) : Set ℝ :=
  Ioc ((i.val:ℝ)/m) (((i.val:ℝ)+1)/m)

def cellVector {m : ℕ} (i : Fin m) : H :=
  indicatorConstLp 2 (s := cell i) measurableSet_Ioc (measure_ne_top unitVol _) 1

def step (n : ℕ) (z : Fin (n+1) → ℂ) : H := ∑ i, z i • cellVector i

theorem step_add (n : ℕ) (x y : Fin (n+1) → ℂ) : step n (x+y) = step n x + step n y := by
  simp [step, add_smul, Finset.sum_add_distrib]

theorem step_smul (n : ℕ) (c : ℂ) (x : Fin (n+1) → ℂ) :
    step n (c • x) = c • step n x := by
  simp [step, Finset.smul_sum, smul_smul]

def scale (n : ℕ) : ℝ := Real.sqrt (((n:ℝ)+1)/n)

def sample (Φ : Icc (0:ℝ) 1 → H) (n : ℕ) (g : H) (i : Fin (n+1)) : ℂ :=
  ⟪Φ (node i),g⟫_ℂ

def approxOp (Φ : Icc (0:ℝ) 1 → H) (n : ℕ) : H →L[ℂ] H :=
  (scale n : ℂ) • ∑ i : Fin (n+1), InnerProductSpace.rankOne ℂ (cellVector i) (Φ (node i))

theorem approxOp_apply (Φ : Icc (0:ℝ) 1 → H) (n : ℕ) (g : H) :
    approxOp Φ n g = (scale n : ℂ) • step n (sample Φ n g) := by
  simp only [approxOp,smul_apply, sum_apply, InnerProductSpace.rankOne_apply, step, sample]

end MO469547
end
end

-- GridInner
section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section
namespace MO469547

theorem cell_subset {m : ℕ} (i : Fin m) : cell i ⊆ Ioc (0:ℝ) 1 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast i.pos
  intro x hx
  refine ⟨lt_of_le_of_lt (by positivity) hx.1,hx.2.trans ((div_le_one hm).mpr ?_)⟩
  exact_mod_cast i.isLt

theorem cell_disjoint {m : ℕ} {i j : Fin m} (h : i ≠ j) : Disjoint (cell i) (cell j) := by
  have aux {i j : Fin m} (h : i < j) : Disjoint (cell i) (cell j) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact hy.1.not_ge (hx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)))
  exact (lt_or_gt_of_ne h).elim aux fun h' => (aux h').symm

theorem cell_volume {m : ℕ} (i : Fin m) : unitVol.real (cell i) = (m:ℝ)⁻¹ := by
  rw [Measure.real,unitVol,Measure.restrict_apply (show MeasurableSet (cell i) from measurableSet_Ioc),
    inter_eq_left.mpr (cell_subset i),cell,Real.volume_Ioc]
  have hp : 0 < (m:ℝ) := by exact_mod_cast i.pos
  rw [← sub_div,add_sub_cancel_left,one_div,ENNReal.toReal_ofReal (by positivity)]

theorem cellVector_inner {m : ℕ} (i j : Fin m) :
    ⟪cellVector i,cellVector j⟫_ℂ = if i=j then (m:ℂ)⁻¹ else 0 := by
  trans ((unitVol.real (cell i ∩ cell j)):ℂ)
  · exact MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
      (s := cell i) (t := cell j) (μ := unitVol) measurableSet_Ioc measurableSet_Ioc
  by_cases h : i=j
  · subst j
    simp [Set.inter_self,cell_volume]
  · simp [h, (cell_disjoint h).inter_eq]

theorem stepInner (n : ℕ) (x y : Fin (n+1) → ℂ) :
    ⟪step n x,step n y⟫_ℂ = ((n:ℂ)+1)⁻¹ * ∑ i, conj (x i) * y i := by
  simp [step,sum_inner,inner_sum,inner_smul_left,inner_smul_right,cellVector_inner,
    Finset.mul_sum,mul_comm,mul_left_comm]

end MO469547
end
end

-- Compression
section
open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
namespace MO469547

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem isom_left (V : E →ₗᵢ[ℂ] F) (x : E) :
    V.toContinuousLinearMap.adjoint (V x) = x :=
  DFunLike.congr_fun V.adjoint_comp_self x

theorem isom_contract (V : E →ₗᵢ[ℂ] F) (x : F) :
    ‖V.toContinuousLinearMap.adjoint x‖ ≤ ‖x‖ := by
  have hv : ‖V.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [adjoint.norm_map]
    exact V.norm_toContinuousLinearMap_le
  simpa using (V.toContinuousLinearMap.adjoint.le_of_opNorm_le hv x)

def compressed (V : E →ₗᵢ[ℂ] F) (A : F →L[ℂ] F) : E →L[ℂ] E :=
  let B := V.toContinuousLinearMap.adjoint.comp A
  B.comp B.adjoint

theorem compressed_pos (V : E →ₗᵢ[ℂ] F) (A : F →L[ℂ] F) : 0 ≤ compressed V A := by
  rw [nonneg_iff_isPositive]
  let B := V.toContinuousLinearMap.adjoint.comp A
  have hI : (1 : F →L[ℂ] F).IsPositive := (nonneg_iff_isPositive _).mp zero_le_one
  exact hI.conj_adjoint B

theorem compressed_sqrt (V : E →ₗᵢ[ℂ] F) (A : F →L[ℂ] F)
    (h : ∀ x, V (V.toContinuousLinearMap.adjoint (A x)) = A x) :
    CFC.sqrt (A * A.adjoint) =
      V.toContinuousLinearMap.comp ((CFC.sqrt (compressed V A)).comp V.toContinuousLinearMap.adjoint) := by
  have hA : 0 ≤ A * A.adjoint := mul_star_self_nonneg A
  have hC := compressed_pos V A
  have hS := (nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg (compressed V A))
  apply (CFC.sqrt_eq_iff _ _ hA ((nonneg_iff_isPositive _).mpr (hS.conj_adjoint _))).mpr
  have ha (x : F) : A.adjoint (V (V.toContinuousLinearMap.adjoint x)) = A.adjoint x := by
    apply ext_inner_right ℂ
    intro y
    rw [adjoint_inner_left, adjoint_inner_left]
    change ⟪V.toContinuousLinearMap (V.toContinuousLinearMap.adjoint x), A y⟫_ℂ = _
    rw [← adjoint_inner_right, adjoint_inner_left]
    exact congrArg (fun v => ⟪x,v⟫_ℂ) (h y)
  ext x : 1
  let z := V.toContinuousLinearMap.adjoint x
  let T := CFC.sqrt (compressed V A)
  change V (T (V.toContinuousLinearMap.adjoint (V (T z)))) = A (A.adjoint x)
  rw [isom_left]
  have ht : T (T z) = compressed V A z := DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self _ hC) z
  rw [ht]
  unfold compressed
  simp only [adjoint_comp, adjoint_adjoint, comp_apply]
  change V (V.toContinuousLinearMap.adjoint (A (A.adjoint (V (V.toContinuousLinearMap.adjoint x))))) = _
  rw [ha, h]

end MO469547
end
end

-- GridGram
section
open Set ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace MO469547

abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))

def meshNorm (n : ℕ) : ℂ := (Real.sqrt ((n:ℝ)+1) : ℝ)
def gridFactor (n : ℕ) : ℂ := (scale n : ℂ) / meshNorm n

theorem mesh_sq (n : ℕ) : meshNorm n ^ 2 = (n : ℂ)+1 := by
  unfold meshNorm
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem mesh_ne (n : ℕ) : meshNorm n ≠ 0 := by
  unfold meshNorm
  exact_mod_cast (show Real.sqrt ((n:ℝ)+1) ≠ 0 from by positivity)

theorem gridFactor_sq (n : ℕ) : gridFactor n ^ 2 = (n:ℂ)⁻¹ := by
  unfold gridFactor scale
  rw [div_pow, mesh_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1≠0 from by omega)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hn, one_mul]

theorem gridFactor_ne {n : ℕ} (hn : 0 < n) : gridFactor n ≠ 0 := by
  unfold gridFactor scale
  apply div_ne_zero _ (mesh_ne n)
  exact_mod_cast (show Real.sqrt (((n:ℝ)+1)/n) ≠ 0 from by positivity)

def stepLinear (n : ℕ) : E n →ₗ[ℂ] H where
  toFun z := meshNorm n • step n z
  map_add' x y := by
    change meshNorm n • step n (x.ofLp + y.ofLp) = _
    rw [step_add, smul_add]
  map_smul' c x := by
    change meshNorm n • step n (c • x.ofLp) = c • (meshNorm n • step n x)
    rw [step_smul, smul_comm]

theorem stepLinear_inner (n : ℕ) (x y : E n) :
    ⟪stepLinear n x, stepLinear n y⟫_ℂ = ⟪x, y⟫_ℂ := by
  change ⟪meshNorm n • step n x, meshNorm n • step n y⟫_ℂ = _
  have hc : conj (meshNorm n) = meshNorm n := by simp [meshNorm]
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1≠0 from by omega)
  rw [inner_smul_left, inner_smul_right, hc, ← mul_assoc, ← sq, mesh_sq, stepInner,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul, PiLp.inner_apply]
  simp [RCLike.inner_apply, mul_comm]

def gridIso (n : ℕ) : E n →ₗᵢ[ℂ] H :=
  (stepLinear n).isometryOfInner (stepLinear_inner n)

theorem iso_scaled (n : ℕ) (z : E n) :
    gridIso n (gridFactor n • z) = (scale n : ℂ) • step n z := by
  rw [map_smul]
  change gridFactor n • meshNorm n • step n z = _
  rw [smul_smul, gridFactor, div_mul_cancel₀ _ (mesh_ne n)]

variable (Φ : Icc (0:ℝ) 1 → H)

abbrev samples (n : ℕ) (g : H) : E n := WithLp.toLp 2 (sample Φ n g)

def sampled (n : ℕ) : H →L[ℂ] E n :=
  (gridIso n).toContinuousLinearMap.adjoint.comp (approxOp Φ n)

theorem sampled_apply (n : ℕ) (g : H) :
    sampled Φ n g = gridFactor n • samples Φ n g := by
  change (gridIso n).toContinuousLinearMap.adjoint (approxOp Φ n g) = _
  rw [approxOp_apply]
  exact (congrArg (gridIso n).toContinuousLinearMap.adjoint (iso_scaled n (samples Φ n g))).symm.trans
    (isom_left _ _)

theorem sampled_range (n : ℕ) (g : H) :
    gridIso n ((gridIso n).toContinuousLinearMap.adjoint (approxOp Φ n g)) = approxOp Φ n g := by
  change gridIso n (sampled Φ n g) = _
  rw [sampled_apply, iso_scaled, approxOp_apply]

theorem sampled_adjoint (n : ℕ) (z : E n) :
    (sampled Φ n).adjoint z = gridFactor n • ∑ i, z i • Φ (node i) := by
  apply ext_inner_right ℂ
  intro g
  have hc : conj (gridFactor n) = gridFactor n := by simp [gridFactor,meshNorm]
  rw [adjoint_inner_left, sampled_apply, inner_smul_right, inner_smul_left, hc, sum_inner,
    PiLp.inner_apply]
  simp [sample, inner_smul_left, RCLike.inner_apply, mul_comm]

def gram (n : ℕ) : E n →L[ℂ] E n :=
  compressed (gridIso n) (approxOp Φ n)

theorem gram_apply (n : ℕ) (z : E n) (i : Fin (n+1)) :
    gram Φ n z i = (n : ℂ)⁻¹ * ∑ j, ⟪Φ (node i), Φ (node j)⟫_ℂ * z j := by
  change (sampled Φ n ((sampled Φ n).adjoint z)) i = _
  rw [sampled_apply, sampled_adjoint]
  change gridFactor n * ⟪Φ (node i),gridFactor n • ∑ j, z j • Φ (node j)⟫_ℂ = _
  rw [inner_smul_right, ← mul_assoc, ← sq, gridFactor_sq, inner_sum]
  simp only [inner_smul_right]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end MO469547
end
end

-- MatrixBridge
section
open Set ContinuousLinearMap
noncomputable section
namespace MO469547

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem MinSol.scaled {B : F →L[ℂ] F} {y x : F} (hx : MinSol B y x)
    {c : ℂ} (hc : c ≠ 0) : MinSol B (c • y) (c • x) := by
  refine ⟨by rw [map_smul,hx.1], ?_⟩
  intro z hz
  have hs := hx.2 (c⁻¹ • z) (by rw [map_smul,hz,inv_smul_smul₀ hc])
  calc
    ‖c • x‖ = ‖c‖ * ‖x‖ := norm_smul _ _
    _ ≤ ‖c‖ * ‖c⁻¹ • z‖ := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = ‖z‖ := by rw [← norm_smul,smul_inv_smul₀ hc]

theorem MinSol.unscaled {B : F →L[ℂ] F} {y x : F} {c : ℂ} (hc : c ≠ 0)
    (hx : MinSol B (c • y) x) : MinSol B y (c⁻¹ • x) := by
  simpa only [inv_smul_smul₀ hc] using hx.scaled (inv_ne_zero hc)

variable (Φ : Icc (0:ℝ) 1 → H)

theorem root_lift (n : ℕ) (v : E n) :
    rootAA (approxOp Φ n) (gridIso n v) = gridIso n (CFC.sqrt (gram Φ n) v) := by
  rw [rootAA, compressed_sqrt _ _ (sampled_range Φ n)]
  change gridIso n (CFC.sqrt (gram Φ n) ((gridIso n).toContinuousLinearMap.adjoint
    (gridIso n v))) = _
  rw [isom_left]

theorem root_restrict (n : ℕ) (v : H) :
    (gridIso n).toContinuousLinearMap.adjoint (rootAA (approxOp Φ n) v) =
      CFC.sqrt (gram Φ n) ((gridIso n).toContinuousLinearMap.adjoint v) := by
  rw [rootAA, compressed_sqrt _ _ (sampled_range Φ n)]
  exact isom_left _ _

theorem lift_solution (n : ℕ) {v y : E n} (hy : MinSol (CFC.sqrt (gram Φ n)) v y) :
    MinSol (rootAA (approxOp Φ n)) (gridIso n v) (gridIso n y) := by
  refine ⟨by rw [root_lift,hy.1], ?_⟩
  intro z hz
  rw [LinearIsometry.norm_map]
  apply le_trans _ (isom_contract (gridIso n) z)
  apply hy.2
  rw [← root_restrict,hz,isom_left]

theorem restrict_solution (n : ℕ) {v : E n} {x : H}
    (hx : MinSol (rootAA (approxOp Φ n)) (gridIso n v) x) :
    MinSol (CFC.sqrt (gram Φ n)) v ((gridIso n).toContinuousLinearMap.adjoint x) := by
  refine ⟨by rw [← root_restrict,hx.1,isom_left], ?_⟩
  intro y hy
  have h := hx.2 (gridIso n y) (by rw [root_lift,hy])
  rw [LinearIsometry.norm_map] at h
  exact (isom_contract _ _).trans h

theorem discrete_exists_unique {n : ℕ} (hn : 0 < n) (g : H) :
    ∃! y : E n, MinSol (CFC.sqrt (gram Φ n)) (samples Φ n g) y := by
  obtain ⟨x,hx,_⟩ := minSol_rootAA (approxOp Φ n) g
  have eq : approxOp Φ n g = gridIso n (gridFactor n • samples Φ n g) := by
    rw [iso_scaled,approxOp_apply]
  rw [eq] at hx
  have hy := (restrict_solution Φ n hx).unscaled (gridFactor_ne hn)
  exact ⟨_,hy,fun _ hz => hz.unique hy⟩

theorem discrete_lift {n : ℕ} (hn : 0 < n) (g : H) {y : E n}
    (hy : MinSol (CFC.sqrt (gram Φ n)) (samples Φ n g) y) :
    MinSol (rootAA (approxOp Φ n)) (approxOp Φ n g)
      ((scale n : ℂ) • step n (fun i => y i)) := by
  have h := lift_solution Φ n (hy.scaled (gridFactor_ne hn))
  rw [iso_scaled,iso_scaled] at h
  rw [approxOp_apply]
  exact h

end MO469547
end
end

-- GridInterpolation
section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace MO469547

def tent (n : ℕ) (j : Fin (n+1)) (x : ℝ) : ℝ := max 0 (1-|n*x-j.val|)

def interpValue (n : ℕ) (z : Fin (n+1) → ℂ) (x : ℝ) : ℂ := ∑ j, tent n j x • z j

theorem continuous_interpValue (n : ℕ) (z : Fin (n+1) → ℂ) : Continuous (interpValue n z) := by
  unfold interpValue tent
  fun_prop

theorem interpValue_mem (n : ℕ) (z : Fin (n+1) → ℂ) : MemLp (interpValue n z) 2 unitVol := by
  apply MemLp.of_bound (continuous_interpValue n z).aestronglyMeasurable (∑ j, ‖z j‖)
  filter_upwards with x
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tent n j x from le_max_left _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (max_le (by norm_num) (by linarith [abs_nonneg ((n:ℝ)*x-j.val)]))

def interpolate (n : ℕ) (z : Fin (n+1) → ℂ) : H := (interpValue_mem n z).toLp _

theorem interpolate_ae (n : ℕ) (z : Fin (n+1) → ℂ) :
    ⇑(interpolate n z) =ᵐ[unitVol] interpValue n z :=
  (interpValue_mem n z).coeFn_toLp

theorem interpValue_node {n : ℕ} (hn : 0 < n) (z : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    interpValue n z (node i) = z i := by
  have hx : (n:ℝ)*(node i).val = i.val := by
    change (n:ℝ)*((i.val:ℝ)/n)=i.val
    field_simp
  unfold interpValue
  rw [Finset.sum_eq_single i]
  · simp [tent,hx]
  · intro j _ hji
    have hh : 1 ≤ |(i.val:ℝ)-j.val| := by
      rcases lt_or_gt_of_ne hji with h|h
      · exact le_trans (by have hh : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
                           linarith) (le_abs_self _)
      · exact le_trans (by have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
                           linarith) (neg_le_abs _)
    simp [tent,hx,max_eq_left (sub_nonpos.mpr hh)]
  · simp

theorem cell_parameter {n : ℕ} (i : Fin n) {x : ℝ} (hx : x ∈ cell i) :
    0 < (n:ℝ)*x-i.val ∧ (n:ℝ)*x-i.val ≤ 1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast i.pos
  have h₁ := (div_lt_iff₀ hp).mp hx.1
  have h₂ := (le_div_iff₀ hp).mp hx.2
  constructor <;> linarith

theorem interpValue_cell {n : ℕ} (z : Fin (n+1) → ℂ) (i : Fin n) {x : ℝ} (hx : x ∈ cell i) :
    let t := (n:ℝ)*x-i.val
    interpValue n z x = (1-t) • z i.castSucc + t • z i.succ := by
  have hp := cell_parameter i hx
  have hne : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  dsimp only
  unfold interpValue
  rw [← Finset.sum_subset (Finset.subset_univ {i.castSucc,i.succ}) ?_]
  · rw [Finset.sum_pair hne]
    have h₁ : tent n i.castSucc x = 1-((n:ℝ)*x-i.val) := by
      simp [tent,abs_of_nonneg hp.1.le,max_eq_right (sub_nonneg.mpr hp.2)]
    have h₂ : tent n i.succ x = (n:ℝ)*x-i.val := by
      have hl : (n:ℝ)*x-(i.val+1) ≤ 0 := by linarith
      simp only [tent,Fin.val_succ,Nat.cast_add,Nat.cast_one,abs_of_nonpos hl]
      rw [max_eq_right (by linarith)]
      ring
    rw [h₁,h₂]
  · intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hj
    have h : 1 ≤ |(n:ℝ)*x-j.val| := by
      rcases lt_or_ge j.val i.val with h|h
      · have hh : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
      · have hh : (i.val:ℝ)+2 ≤ j.val := by exact_mod_cast (show i.val+2 ≤ j.val by omega)
        exact le_trans (by linarith) (neg_le_abs _)
    simp [tent,max_eq_left (sub_nonpos.mpr h)]

end MO469547
end
end

-- StatementBridge
section
open Set Filter Topology
open scoped InnerProductSpace

namespace MO469547

theorem finiteOutput_iff (Φ : Icc (0:ℝ) 1 → H) (g : H) (n : ℕ) (y : E n) :
    OMA.S_mo_469547.FiniteOutput (fun x z => ⟪Φ x, Φ z⟫_ℂ) (fun x => ⟪Φ x,g⟫_ℂ) n y ↔
    MinSol (CFC.sqrt (gram Φ n)) (samples Φ n g) y := by
  constructor
  · rintro ⟨G,hG,hy⟩
    have he : G = gram Φ n := by
      ext z i
      exact (hG z i).trans (gram_apply Φ n z i).symm
    subst G
    exact hy
  · intro hy
    exact ⟨gram Φ n,gram_apply Φ n,hy⟩

theorem frame_conclusion (Φ : Icc (0:ℝ) 1 → H) (g : H)
    (hc : ∀ y : (n : ℕ) → E n,
      (∀ n : ℕ, 0 < n → MinSol (CFC.sqrt (gram Φ n)) (samples Φ n g) (y n)) →
      Tendsto (fun n => interpolate n (y n)) atTop (𝓝 g)) :
    OMA.S_mo_469547.Conclusion (fun x z => ⟪Φ x, Φ z⟫_ℂ) (fun x => ⟪Φ x,g⟫_ℂ) g := by
  constructor
  · intro n hn
    obtain ⟨y,hy,huniq⟩ := discrete_exists_unique Φ hn g
    exact ⟨y,(finiteOutput_iff Φ g n y).mpr hy,
      fun z hz => huniq z ((finiteOutput_iff Φ g n z).mp hz)⟩
  · intro y hy
    exact hc y (fun n hn => (finiteOutput_iff Φ g n (y n)).mp (hy n hn))

end MO469547
end

-- GridApprox
section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section
namespace MO469547

theorem ae_unit_interval : ∀ᵐ x ∂unitVol, x ∈ Ioc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

theorem cell_cover {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    ∃ i : Fin m, x ∈ cell i := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hxy := mul_pos hx.1 hp
  let k := ⌈x*(m:ℝ)⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr hxy
  have hle : k ≤ m := Nat.ceil_le.mpr (by nlinarith [hx.2])
  let i : Fin m := ⟨k-1,by omega⟩
  have he : (i.val:ℝ)+1=k := by exact_mod_cast (show i.val+1=k by dsimp [i]; omega)
  have h₁ : x*m ≤ (k:ℝ) := Nat.le_ceil _
  have h₂ : (k:ℝ) < x*m+1 := Nat.ceil_lt_add_one hxy.le
  exact ⟨i,(div_lt_iff₀ hp).mpr (by linarith), (le_div_iff₀ hp).mpr (by linarith)⟩

theorem step_on (n : ℕ) (z : Fin (n+1) → ℂ) :
    ∀ᵐ x ∂unitVol, ∀ i, x ∈ cell i → step n z x = z i := by
  have h (i : Fin (n+1)) : ∀ᵐ x ∂unitVol, (z i • cellVector i : H) x =
      z i * (cell i).indicator (fun _ => (1:ℂ)) x := by
    have hh : ⇑(cellVector i) =ᵐ[unitVol] (cell i).indicator (fun _ => (1:ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_smul (z i) (cellVector i),hh] with x hx he
    simp [hx,he]
  filter_upwards [ae_all_iff.mpr h,Lp.coeFn_finsetSum Finset.univ (fun i => z i • cellVector i)]
    with x hx he
  intro i hi
  unfold step
  rw [he,Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [hx,Set.indicator_of_mem hi]
  · intro j _ hji
    have hnot := Set.disjoint_left.mp (cell_disjoint hji.symm) hi
    simp [hx,Set.indicator_of_notMem hnot]
  · simp

theorem norm_H_bound {g : H} {B : ℝ} (hb : 0 ≤ B) (h : ∀ᵐ x ∂unitVol, ‖g x‖ ≤ B) : ‖g‖ ≤ B := by
  rw [Lp.norm_def]
  have he : eLpNorm g 2 unitVol ≤ ENNReal.ofReal B := by simpa using eLpNorm_le_of_ae_bound (p:=2) h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hb)

theorem step_mesh {n : ℕ} (hn : 0<n) (i : Fin (n+1)) {x : ℝ} (hx : x ∈ cell i) :
    dist ((node i).val) x ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hle : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hx' := cell_subset i hx
  obtain ⟨hl,hr⟩ := hx
  push_cast at hl hr
  rw [Real.dist_eq,abs_le]
  change -(1/(n:ℝ)) ≤ (i.val:ℝ)/n-x ∧ (i.val:ℝ)/n-x ≤ 1/n
  have h₁ := (div_lt_iff₀ (by positivity : (0:ℝ)<n+1)).mp hl
  have h₂ := (le_div_iff₀ (by positivity : (0:ℝ)<n+1)).mp hr
  constructor <;> field_simp <;> linarith [hx'.1,hx'.2]

theorem scale_tendsto : Tendsto scale atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  have he : scale =ᶠ[atTop] (fun n : ℕ => Real.sqrt (1+1/(n:ℝ))) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [scale,add_div,(show (n:ℝ) ≠ 0 by positivity)]
  rw [tendsto_congr' he]
  simpa using h.sqrt

def plainOp (Φ : Icc (0:ℝ) 1 → H) (n : ℕ) : H →L[ℂ] H :=
  ∑ i : Fin (n+1), InnerProductSpace.rankOne ℂ (cellVector i) (Φ (node i))

theorem plainOp_apply (Φ : Icc (0:ℝ) 1 → H) (n : ℕ) (g : H) :
    plainOp Φ n g = step n (sample Φ n g) := by
  simp only [plainOp, sum_apply, InnerProductSpace.rankOne_apply, step, sample]

theorem approxOp_tendsto (Φ : Icc (0:ℝ) 1 → H) (hΦ : Continuous Φ) (S : H →L[ℂ] H)
    (hs : ∀ g : H, ∀ᵐ x ∂unitVol, ∀ hx : x ∈ Icc (0:ℝ) 1, S g x = ⟪Φ ⟨x,hx⟩,g⟫_ℂ) :
    Tendsto (approxOp Φ) atTop (𝓝 S) := by
  have hp : Tendsto (plainOp Φ) atTop (𝓝 S) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hΦ) (ε/2) (by positivity)
    have hlim : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [hlim.eventually_lt_const hδ,eventually_gt_atTop 0] with n hn hn'
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le ?_) (half_lt_self hε)
    intro g
    rw [sub_apply,plainOp_apply]
    apply norm_H_bound (by positivity)
    filter_upwards [ae_unit_interval,hs g,step_on n (sample Φ n g),
      Lp.coeFn_sub (step n (sample Φ n g)) (S g)] with x hx he ht hsub
    obtain ⟨i,hi⟩ := cell_cover (Nat.succ_pos n) hx
    let u : Icc (0:ℝ) 1 := ⟨x,hx.1.le,hx.2⟩
    have hdist : dist (node i) u < δ := lt_of_le_of_lt (step_mesh hn' i hi) hn
    rw [hsub,Pi.sub_apply,ht i hi,he (show x∈Icc (0:ℝ) 1 from u.property)]
    unfold sample
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [dist_eq_norm] using (hd hdist).le) (norm_nonneg _))
  have ht : Tendsto (fun n => (scale n : ℂ)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp scale_tendsto
  change Tendsto (fun n => (scale n : ℂ) • plainOp Φ n) atTop (𝓝 S)
  simpa only [one_smul] using ht.smul hp

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale
  positivity

theorem step_tendsto_of_scaled (z : ∀ n : ℕ, Fin (n+1) → ℂ) (g : H)
    (h : Tendsto (fun n => (scale n : ℂ) • step n (z n)) atTop (𝓝 g)) :
    Tendsto (fun n => step n (z n)) atTop (𝓝 g) := by
  have hs : Tendsto (fun n => (scale n : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (((Complex.continuous_ofReal.tendsto 1).comp scale_tendsto).inv₀ (by simp))
  have hh := hs.smul h
  rw [one_smul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact inv_smul_smul₀ (show (scale n : ℂ) ≠ 0 by exact_mod_cast (scale_pos hn).ne') _

end MO469547
end
end

-- Converse
section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
namespace MO469547
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The dual boundedness criterion for membership in the range of a self-adjoint operator. -/
theorem range_of_dual_bound {S : V →L[ℂ] V} (hS : IsSelfAdjoint S)
    {f : V} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ y, ‖⟪f,y⟫_ℂ‖ ≤ C * ‖S y‖) : ∃ x, S x = f ∧ ‖x‖ ≤ C := by
  let B := S.toLinearMap
  obtain ⟨r,hr⟩ := B.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr B.surjective_rangeRestrict)
  have right (v : B.range) : S (r v) = (v : V) :=
    congrArg Subtype.val (LinearMap.congr_fun hr v)
  let L := (InnerProductSpace.toDual ℂ V f).toLinearMap.comp r
  have bound (v : B.range) : ‖L v‖ ≤ C * ‖v‖ := by
    change ‖⟪f,r v⟫_ℂ‖ ≤ _
    simpa only [right] using! h (r v)
  obtain ⟨F,hf,he⟩ := exists_extension_norm_eq B.range (L.mkContinuous _ bound)
  refine ⟨(InnerProductSpace.toDual ℂ V).symm F, ext_inner_right ℂ fun y => ?_, ?_⟩
  · have hy : ⟪f,r (B.rangeRestrict y)⟫_ℂ = ⟪f,y⟫_ℂ := by
      rw [← sub_eq_zero, ← inner_sub_right, ← norm_eq_zero]
      refine le_antisymm ((h _).trans ?_) (norm_nonneg _)
      rw [map_sub, right]
      simp [B]
    rw [← hS.star_eq, star_eq_adjoint, adjoint_inner_left, InnerProductSpace.toDual_symm_apply]
    change F (B.rangeRestrict y : V) = _
    rw [hf]
    exact hy
  · rw [LinearIsometryEquiv.norm_map, he]
    exact L.mkContinuous_norm_le hc bound

theorem range_of_frequent_bound {S : V →L[ℂ] V} (hS : S.IsPositive)
    {A : ℕ → V →L[ℂ] V} (ha : Tendsto A atTop (𝓝 S))
    {f : V} {u : ℕ → V} (hu : Tendsto u atTop (𝓝 f))
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∃ᶠ n in atTop, ∃ x, rootAA (A n) x = u n ∧ ‖x‖ ≤ C) :
    ∃ x, S x = f ∧ ‖x‖ ≤ C := by
  apply range_of_dual_bound hS.isSelfAdjoint hc
  intro y
  have hy : Tendsto (fun n => rootAA (A n) y) atTop (𝓝 (S y)) :=
    ((show Continuous (fun T : V →L[ℂ] V => T y) by fun_prop).tendsto S).comp
      (tendsto_rootAA hS ha)
  apply le_of_tendsto_of_tendsto_of_frequently
    (hu.inner (tendsto_const_nhds (x := y))).norm (tendsto_const_nhds.mul hy.norm)
  refine h.mono ?_
  rintro n ⟨x,hx,hb⟩
  rw [← hx, ← rootAA_self (A n), adjoint_inner_left, rootAA_self]
  exact (norm_inner_le_norm x _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- Outside the domain, every exact discrete reconstruction costs arbitrarily much.
This includes singular grids for which there may be no exact solution. -/
theorem outside_range_blowup {S : V →L[ℂ] V} (hS : S.IsPositive)
    {A : ℕ → V →L[ℂ] V} (ha : Tendsto A atTop (𝓝 S))
    {f : V} {u : ℕ → V} (hu : Tendsto u atTop (𝓝 f))
    (hf : f ∉ Set.range S) (C : ℝ) :
    ∀ᶠ n in atTop, ∀ x, rootAA (A n) x = u n → C < ‖x‖ := by
  by_contra h
  have hh : ∃ᶠ n in atTop, ∃ x, rootAA (A n) x = u n ∧ ‖x‖ ≤ C := by
    simpa only [Filter.Frequently, not_exists, not_and, not_le] using h
  obtain ⟨x,hx,_⟩ := range_of_frequent_bound hS ha hu (le_max_left 0 C)
    (hh.mono fun _ ⟨z,hz,hc⟩ => ⟨z,hz,hc.trans (le_max_right _ _)⟩)
  exact hf ⟨x,hx⟩
end MO469547
end
end

-- GridConverse
section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace MO469547

theorem sample_step_tendsto (f : Icc (0:ℝ) 1 → ℂ) (hf : Continuous f) (u : H)
    (hu : ∀ᵐ x ∂unitVol, ∀ h : x ∈ Icc (0:ℝ) 1, u x = f ⟨x,h⟩) :
    Tendsto (fun n : ℕ => step n (fun i => f (node i))) atTop (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (by positivity)
  have hl : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [hl.eventually_lt_const hδ,eventually_gt_atTop 0] with n hn hn'
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_H_bound (half_pos hε).le ?_) (half_lt_self hε)
  filter_upwards [ae_unit_interval,hu,step_on n (fun i => f (node i)),
    Lp.coeFn_sub (step n (fun i => f (node i))) u] with x hx he ht hsub
  obtain ⟨i,hi⟩ := cell_cover (Nat.succ_pos n) hx
  let v : Icc (0:ℝ) 1 := ⟨x,hx.1.le,hx.2⟩
  have hdist : dist (node i) v < δ := lt_of_le_of_lt (step_mesh hn' i hi) hn
  rw [hsub,Pi.sub_apply,ht i hi,he v.property]
  simpa only [dist_eq_norm] using (hd hdist).le

theorem outside_domain_grid {S : H →L[ℂ] H} (hs : S.IsPositive)
    (Φ : Icc (0:ℝ) 1 → H) (ha : Tendsto (approxOp Φ) atTop (𝓝 S))
    (f : Icc (0:ℝ) 1 → ℂ) (hf : Continuous f) (u : H)
    (hu : ∀ᵐ x ∂unitVol, ∀ h : x ∈ Icc (0:ℝ) 1, u x = f ⟨x,h⟩)
    (hout : u ∉ Set.range S) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : E n,
      CFC.sqrt (gram Φ n) y = WithLp.toLp 2 (fun i => f (node i)) →
      C < ‖y‖ / Real.sqrt n := by
  have ht : Tendsto (fun n => (scale n : ℂ)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp scale_tendsto
  have hb := outside_range_blowup hs ha
    (show Tendsto (fun n => (scale n : ℂ) • step n (fun i => f (node i))) atTop (𝓝 u) by
      simpa only [one_smul] using ht.smul (sample_step_tendsto f hf u hu)) hout C
  filter_upwards [hb] with n hn
  intro y hy
  have h := hn (gridIso n (gridFactor n • y)) (by
    rw [root_lift, map_smul, hy, iso_scaled])
  have hnorm : ‖gridFactor n‖ = (Real.sqrt n)⁻¹ := by
    have he := congrArg norm (gridFactor_sq n)
    rw [norm_pow,norm_inv,Complex.norm_natCast] at he
    rw [← Real.sqrt_sq (norm_nonneg (gridFactor n)), he, Real.sqrt_inv]
  rwa [LinearIsometry.norm_map, norm_smul, hnorm, inv_mul_eq_div] at h
end MO469547
end
end

-- GridStability
section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace MO469547

theorem step_norm_sq (n : ℕ) (z : Fin (n+1) → ℂ) :
    ‖step n z‖^2 = ((n:ℝ)+1)⁻¹ * ∑ i, ‖z i‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  have h := stepInner n z z
  rw [inner_self_eq_norm_sq_to_K] at h
  simpa only [Complex.conj_mul'] using! h

theorem blend_le {x y z w : ℂ} {t B : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : ‖x-z‖ ≤ B) (h₂ : ‖y-w‖ ≤ B) :
    ‖((1-t) • x+t • y)-((1-t) • z+t • w)‖ ≤ B := by
  rw [show ((1-t) • x+t • y)-((1-t) • z+t • w) = (1-t) • (x-z)+t • (y-w) by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,
    abs_of_nonneg (sub_nonneg.mpr ht')]
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left h₂ ht]

private theorem adjacent_sum {n : ℕ} (d : Fin (n+1) → ℂ) :
    (∑ i : Fin n, (max ‖d i.castSucc‖ ‖d i.succ‖)^2) ≤ 2 * ∑ i, ‖d i‖^2 := by
  calc
    _ ≤ ∑ i : Fin n, (‖d i.castSucc‖^2 + ‖d i.succ‖^2) := by
      apply Finset.sum_le_sum
      intro i _
      rcases max_choice ‖d i.castSucc‖ ‖d i.succ‖ with h|h <;> rw [h] <;>
        linarith [sq_nonneg ‖d i.castSucc‖,sq_nonneg ‖d i.succ‖]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      linarith [Fin.sum_univ_castSucc (fun j => ‖d j‖^2),Fin.sum_univ_succ (fun j => ‖d j‖^2),
        sq_nonneg ‖d (Fin.last n)‖,sq_nonneg ‖d 0‖]

theorem interpolate_dist_le {n : ℕ} (hn : 0<n) (z w : Fin (n+1) → ℂ) :
    ‖interpolate n z-interpolate n w‖ ≤ 2 * ‖step n z-step n w‖ := by
  cases n with
  | zero => omega
  | succ k =>
    let d := z-w
    let p : Fin (k+1) → ℂ := fun i => (max ‖d i.castSucc‖ ‖d i.succ‖ : ℝ)
    have hp (i : Fin (k+1)) : ‖p i‖ = max ‖d i.castSucc‖ ‖d i.succ‖ := by
      change ‖((max ‖d i.castSucc‖ ‖d i.succ‖ : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))]
    apply le_trans (b := ‖step k p‖)
    · rw [← one_mul ‖step k p‖]
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [ae_unit_interval,Lp.coeFn_sub (interpolate _ z) (interpolate _ w),
        interpolate_ae _ z,interpolate_ae _ w,step_on k p] with x hx hsub hz hw hs
      obtain ⟨i,hi⟩ := cell_cover hn hx
      rw [hsub,Pi.sub_apply,hz,hw,interpValue_cell z i hi,interpValue_cell w i hi,hs i hi,one_mul,hp]
      exact blend_le (cell_parameter i hi).1.le (cell_parameter i hi).2 (le_max_left _ _) (le_max_right _ _)
    · have he : step _ z-step _ w = step _ d := by simp [step,d,sub_smul,Finset.sum_sub_distrib]
      rw [he]
      have hh : ‖step k p‖^2 ≤ (2 * ‖step (k+1) d‖)^2 := by
        rw [mul_pow,step_norm_sq,step_norm_sq]
        simp only [hp,Nat.cast_add,Nat.cast_one]
        have hs := adjacent_sum d
        have hnn : 0 ≤ ∑ i, ‖d i‖^2 := by positivity
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) k),
          mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hnn]
      exact le_of_sq_le_sq hh (by positivity)

end MO469547
end
end

-- GridLimit
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MO469547

private theorem adjacent_mesh {n : ℕ} (i : Fin n) {x : ℝ} (hx : x ∈ cell i) :
    dist (node i.castSucc).val x ≤ 1/(n:ℝ) ∧ dist (node i.succ).val x ≤ 1/(n:ℝ) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast i.pos
  have hp := cell_parameter i hx
  simp only [node,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one,Real.dist_eq,abs_le]
  constructor <;> constructor <;> field_simp <;> linarith [hp.1,hp.2]

private theorem continuous_grid_limit (f : BoundedContinuousFunction ℝ ℂ) :
    let u := BoundedContinuousFunction.toLp 2 unitVol ℂ f
    let w := fun (n : ℕ) (i : Fin (n+1)) => f (node i).val
    Tendsto (fun n => step n (w n)) atTop (𝓝 u) ∧
    Tendsto (fun n => interpolate n (w n)) atTop (𝓝 u) := by
  intro u w
  have hrep : ⇑u =ᵐ[unitVol] ⇑f := BoundedContinuousFunction.coeFn_toLp 2 unitVol ℂ f
  have hc : Continuous (fun x : Icc (0:ℝ) 1 => f x.val) := f.continuous.comp continuous_subtype_val
  have hlim : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hmesh (ε : ℝ) (hε : 0<ε) : ∀ᶠ n : ℕ in atTop, 0<n ∧
      ∀ x ∈ Ioc (0:ℝ) 1, ∀ i : Fin (n+1), dist (node i).val x ≤ 1/(n:ℝ) → ‖w n i-f x‖ ≤ ε := by
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hc) ε hε
    filter_upwards [hlim.eventually_lt_const hδ,eventually_gt_atTop 0] with n hn hn'
    refine ⟨hn',fun x hx i hi => ?_⟩
    have he : dist (node i) (⟨x,hx.1.le,hx.2⟩ : Icc (0:ℝ) 1) < δ := hi.trans_lt hn
    rw [← dist_eq_norm]
    exact (hd he).le
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hmesh _ (half_pos hε)] with n hn
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (norm_H_bound (half_pos hε).le ?_) (half_lt_self hε)
    filter_upwards [ae_unit_interval,hrep,Lp.coeFn_sub (step n (w n)) u,step_on n (w n)] with x hx he hs ht
    obtain ⟨i,hi⟩ := cell_cover (Nat.succ_pos n) hx
    rw [hs,Pi.sub_apply,ht i hi,he]
    exact hn.2 x hx i (step_mesh hn.1 i hi)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hmesh _ (half_pos hε)] with n hn
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (norm_H_bound (half_pos hε).le ?_) (half_lt_self hε)
    filter_upwards [ae_unit_interval,hrep,Lp.coeFn_sub (interpolate n (w n)) u,
      interpolate_ae n (w n)] with x hx he hs ht
    obtain ⟨i,hi⟩ := cell_cover hn.1 hx
    rw [hs,Pi.sub_apply,he,ht,interpValue_cell _ i hi]
    have hp := cell_parameter i hi
    have hh := blend_le hp.1.le hp.2 (hn.2 x hx i.castSucc (adjacent_mesh i hi).1)
      (hn.2 x hx i.succ (adjacent_mesh i hi).2)
    rw [show (1-((n:ℝ)*x-i.val)) • f x+((n:ℝ)*x-i.val) • f x = f x by module] at hh
    exact hh

theorem interpolate_tendsto (z : ∀ n : ℕ, Fin (n+1) → ℂ) (g : H)
    (hz : Tendsto (fun n => step n (z n)) atTop (𝓝 g)) :
    Tendsto (fun n => interpolate n (z n)) atTop (𝓝 g) := by
  have hd := BoundedContinuousFunction.toLp_denseRange ℂ unitVol ℂ (p:=2) (by norm_num)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε/16 := by positivity
  obtain ⟨f,hf⟩ := hd.exists_dist_lt g hp
  let u := BoundedContinuousFunction.toLp 2 unitVol ℂ f
  let w := fun (n : ℕ) (i : Fin (n+1)) => f (node i).val
  change dist g u < ε/16 at hf
  obtain ⟨hs,hi⟩ := continuous_grid_limit f
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp hz _ hp,
    Metric.tendsto_nhds.mp hs _ hp,Metric.tendsto_nhds.mp hi _ hp] with n hn hz' hs' hi'
  change dist (step n (w n)) u < ε/16 at hs'
  change dist (interpolate n (w n)) u < ε/16 at hi'
  have hb := interpolate_dist_le hn (z n) (w n)
  simp only [← dist_eq_norm] at hb
  linarith [dist_triangle (interpolate n (z n)) (interpolate n (w n)) g,
    dist_triangle (interpolate n (w n)) u g,dist_triangle (step n (z n)) g (step n (w n)),
    dist_triangle g u (step n (w n)),dist_comm g u,dist_comm u (step n (w n))]

theorem interpolate_tendsto_of_scaled (z : ∀ n : ℕ, Fin (n+1) → ℂ) (g : H)
    (h : Tendsto (fun n => (scale n : ℂ) • step n (z n)) atTop (𝓝 g)) :
    Tendsto (fun n => interpolate n (z n)) atTop (𝓝 g) :=
  interpolate_tendsto z g (step_tendsto_of_scaled z g h)

end MO469547
end
end

-- DenseRep
section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace MO469547

/-- Pointwise representation on a dense range extends by taking an almost everywhere
convergent subsequence in the output space. -/
theorem extend_rep (S : H →L[ℂ] H) (hd : DenseRange S) (Φ : Icc (0:ℝ) 1 → H)
    (h : ∀ v : H, ∀ᵐ t ∂unitVol, ∀ ht : t ∈ Icc (0:ℝ) 1,
      S (S v) t = ⟪Φ ⟨t,ht⟩, S v⟫_ℂ) (g : H) :
    ∀ᵐ t ∂unitVol, ∀ ht : t ∈ Icc (0:ℝ) 1, S g t = ⟪Φ ⟨t,ht⟩, g⟫_ℂ := by
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (hd g)
  have hall (n : ℕ) : ∀ᵐ t ∂unitVol, ∀ ht : t ∈ Icc (0:ℝ) 1,
      S (u n) t = ⟪Φ ⟨t,ht⟩, u n⟫_ℂ := by
    obtain ⟨v,hv⟩ := hu n
    rw [← hv]
    exact h v
  have hlim : Tendsto (fun n => S (u n)) atTop (𝓝 (S g)) :=
    (S.continuous.tendsto g).comp lim
  obtain ⟨σ,hσ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [ha,ae_all_iff.mpr hall] with t ht he
  intro hi
  apply tendsto_nhds_unique ht
  have hp : Tendsto (fun n => ⟪Φ ⟨t,hi⟩, u (σ n)⟫_ℂ) atTop (𝓝 ⟪Φ ⟨t,hi⟩,g⟫_ℂ) :=
    tendsto_const_nhds.inner (lim.comp hσ.tendsto_atTop)
  exact hp.congr (fun n => (he (σ n) hi).symm)

end MO469547
end

-- Feature
section
open Filter Topology
open scoped InnerProductSpace
namespace MO469547
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem gram_dist (u v : V) :
    dist u v = Real.sqrt ((⟪u,u⟫_ℂ).re - 2 * (⟪u,v⟫_ℂ).re + (⟪v,v⟫_ℂ).re) := by
  have self (z : V) : (⟪z,z⟫_ℂ).re = ‖z‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖z‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [dist_eq_norm, self, self]
  change _ = Real.sqrt (‖u‖^2 - 2 * RCLike.re ⟪u,v⟫_ℂ + ‖v‖^2)
  rw [← norm_sub_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Limits of localized kernel averages give continuous feature vectors. -/
theorem continuous_features {X : Type*} [TopologicalSpace X] (K : X → X → ℂ)
    (hk : Continuous (fun p : X × X => K p.1 p.2)) (u : X → ℕ → V)
    (hu : ∀ x y, Tendsto (fun p : ℕ × ℕ => ⟪u x p.1,u y p.2⟫_ℂ) atTop (𝓝 (K x y))) :
    ∃ Φ : X → V, Continuous Φ ∧ (∀ x, Tendsto (u x) atTop (𝓝 (Φ x))) ∧
      ∀ x y, ⟪Φ x,Φ y⟫_ℂ = K x y := by
  have hd : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    apply tendsto_atTop.2
    intro p
    filter_upwards [eventually_ge_atTop (max p.1 p.2)] with n hn
    exact ⟨(le_max_left _ _).trans hn,(le_max_right _ _).trans hn⟩
  have hf : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n,n)] with p hp using hp.1
  have hs : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n,n)] with p hp using hp.2
  have hc (x : X) : CauchySeq (u x) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h := (Complex.continuous_re.tendsto _).comp (hu x x)
    have t := (((h.comp (hd.comp hf)).sub ((tendsto_const_nhds (x := (2:ℝ))).mul h)).add
      (h.comp (hd.comp hs)))
    simp only [gram_dist]
    have hz : (K x x).re - 2 * (K x x).re + (K x x).re = 0 := by ring
    simpa only [hz,Real.sqrt_zero,Function.comp_def] using t.sqrt
  choose Φ hΦ using fun x => cauchySeq_tendsto_of_complete (hc x)
  have he (x y : X) : ⟪Φ x,Φ y⟫_ℂ = K x y :=
    tendsto_nhds_unique ((hΦ x).inner (hΦ y)) ((hu x y).comp hd)
  refine ⟨Φ,continuous_iff_continuousAt.mpr ?_,hΦ,he⟩
  intro x
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have hd0 := Complex.continuous_re.comp (hk.comp (continuous_id.prodMk continuous_id))
  have hx := Complex.continuous_re.comp (hk.comp (continuous_id.prodMk (continuous_const (y := x))))
  have ht := ((hd0.sub ((continuous_const (y := (2:ℝ))).mul hx)).add
    (continuous_const (y := (K x x).re))).sqrt
  simp only [gram_dist,he]
  have hz : (K x x).re - 2 * (K x x).re + (K x x).re = 0 := by ring
  simpa only [Function.comp_def,id_eq,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,hz,Real.sqrt_zero] using ht.tendsto x
end MO469547
end

-- KernelContinuity
section
open MeasureTheory Set Filter Topology
noncomputable section
namespace MO469547

theorem continuous_kernel_integral {K : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 → ℂ}
    (hk : Continuous (fun p : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 => K p.1 p.2)) (g : H) :
    Continuous (fun x => ∫ y, K x (Set.projIcc 0 1 zero_le_one y) * g y ∂unitVol) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hi := (Lp.memLp g).integrable (by norm_num)
  apply continuous_of_dominated (bound := fun y => C * ‖g y‖)
  · intro x
    have hf : Continuous (fun y : ℝ => K x (projIcc 0 1 zero_le_one y)) :=
      hk.comp (continuous_const.prodMk (continuous_projIcc (h:=zero_le_one)))
    exact hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  · intro x
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (x,projIcc 0 1 zero_le_one y) (mem_univ _)) (norm_nonneg _)
  · exact hi.norm.const_mul C
  · filter_upwards with y
    exact (hk.comp (continuous_id.prodMk continuous_const)).mul continuous_const

theorem continuous_rep_unique {f g : Icc (0:ℝ) 1 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ᵐ t ∂unitVol, ∀ ht : t ∈ Icc (0:ℝ) 1, f ⟨t,ht⟩ = g ⟨t,ht⟩) : f=g := by
  let π := projIcc (0:ℝ) 1 zero_le_one
  have ha : f ∘ π =ᵐ[volume.restrict (Icc (0:ℝ) 1)] g ∘ π := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [he,ae_unit_interval] with t h ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    simpa only [Function.comp_apply,π,projIcc_of_mem zero_le_one ht'] using h ht'
  have hp : Continuous π := continuous_projIcc
  have hh := Measure.eqOn_of_ae_eq ha (hf.comp hp).continuousOn (hg.comp hp).continuousOn
    (by rw [closure_interior_Icc zero_ne_one])
  funext x
  simpa only [Function.comp_apply,π,projIcc_of_mem zero_le_one x.property] using hh x.property

end MO469547
end
end

-- LocalAverage
section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace MO469547

def localRadius (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def localCell (x : Icc (0:ℝ) 1) (n : ℕ) : Set ℝ :=
  Ioc (max 0 (x.val - localRadius n)) (min 1 (x.val + localRadius n))

def localVec (x : Icc (0:ℝ) 1) (n : ℕ) : H :=
  ((unitVol.real (localCell x n))⁻¹ : ℝ) •
    indicatorConstLp 2 (s := localCell x n) measurableSet_Ioc (measure_ne_top unitVol _) (1:ℂ)

lemma localCell_subset (x : Icc (0:ℝ) 1) (n : ℕ) : localCell x n ⊆ Ioc (0:ℝ) 1 :=
  fun _ h => ⟨(le_max_left _ _).trans_lt h.1, h.2.trans (min_le_left _ _)⟩

lemma localCell_pos (x : Icc (0:ℝ) 1) (n : ℕ) : 0 < unitVol.real (localCell x n) := by
  have hd : 0 < localRadius n := by unfold localRadius; positivity
  have hx := x.property
  have hl : max 0 (x.val - localRadius n) < min 1 (x.val + localRadius n) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    exact ⟨⟨zero_lt_one,by linarith [hx.1]⟩,by linarith [hx.2],by linarith⟩
  rw [Measure.real,unitVol, Measure.restrict_apply (show MeasurableSet (localCell x n) from measurableSet_Ioc),
    inter_eq_left.mpr (localCell_subset x n),localCell,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hl.le)]
  exact sub_pos.mpr hl

lemma localCell_dist (x : Icc (0:ℝ) 1) (n : ℕ) {t : ℝ} (ht : t ∈ localCell x n)
    (h : t ∈ Icc (0:ℝ) 1) : dist (⟨t,h⟩ : Icc (0:ℝ) 1) x ≤ localRadius n := by
  have h₁ := (le_max_right _ _).trans_lt ht.1
  have h₂ := ht.2.trans (min_le_right _ _)
  change dist t x.val ≤ _
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

private theorem local_mean_bound (x : Icc (0:ℝ) 1) (n : ℕ) (f : ℝ → ℂ)
    (hf : Integrable f unitVol) (c : ℂ) (ε : ℝ)
    (h : ∀ᵐ t ∂unitVol, t ∈ localCell x n → ‖f t - c‖ ≤ ε) :
    ‖(unitVol.real (localCell x n))⁻¹ • (∫ t in localCell x n, f t ∂unitVol) - c‖ ≤ ε := by
  have hp := localCell_pos x n
  have hb := norm_setIntegral_le_of_norm_le_const_ae (f := fun t => f t - c)
    (measure_lt_top unitVol (localCell x n)) ((ae_restrict_iff' measurableSet_Ioc).mpr h)
  have he := integral_sub (hf.restrict (s := localCell x n)) (integrable_const c)
  rw [he,setIntegral_const] at hb
  have he' := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hp.le)
  rw [← Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← norm_smul, smul_sub,
    inv_smul_smul₀ hp.ne',Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one] at he'
  exact he'

lemma local_inner (x : Icc (0:ℝ) 1) (n : ℕ) (g : H) :
    ⟪localVec x n,g⟫_ℂ =
      (unitVol.real (localCell x n))⁻¹ • (∫ t in localCell x n, g t ∂unitVol) := by
  rw [localVec,inner_smul_left_eq_smul]
  exact congrArg (fun z : ℂ => (unitVol.real (localCell x n))⁻¹ • z)
    (L2.inner_indicatorConstLp_one (s := localCell x n) measurableSet_Ioc (measure_ne_top unitVol _) g)

lemma local_kernel (x : Icc (0:ℝ) 1) (n : ℕ) (f : ℝ → ℂ) :
    (∫ t, f t * localVec x n t ∂unitVol) =
      (unitVol.real (localCell x n))⁻¹ • (∫ t in localCell x n, f t ∂unitVol) := by
  rw [← integral_indicator (show MeasurableSet (localCell x n) from measurableSet_Ioc),
    ← integral_smul]
  apply integral_congr_ae
  let v : H := indicatorConstLp 2 (s := localCell x n) measurableSet_Ioc (measure_ne_top unitVol _) 1
  have hv : v =ᵐ[unitVol] (localCell x n).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_smul ((unitVol.real (localCell x n))⁻¹) v,hv] with t ht he
  change f t * (((unitVol.real (localCell x n))⁻¹ • v : H) t) = _
  rw [ht,Pi.smul_apply,he]
  by_cases h : t ∈ localCell x n <;> simp [h,mul_comm]

theorem local_eval (f : Icc (0:ℝ) 1 → ℂ) (hf : Continuous f) (g : H)
    (hg : ∀ᵐ t ∂unitVol, ∀ ht : t ∈ Icc (0:ℝ) 1, g t = f ⟨t,ht⟩)
    (x : Icc (0:ℝ) 1) : Tendsto (fun n => ⟪localVec x n,g⟫_ℂ) atTop (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε/2) (by positivity)
  have hl : Tendsto localRadius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hl.eventually_lt_const hδ] with n hn
  rw [dist_eq_norm, local_inner]
  refine lt_of_le_of_lt (local_mean_bound x n g ((Lp.memLp g).integrable (by norm_num))
    (f x) (ε/2) ?_) (half_lt_self hε)
  filter_upwards [hg] with t he ht
  have h := Ioc_subset_Icc_self (localCell_subset x n ht)
  rw [he h, ← dist_eq_norm]
  exact (hd ((localCell_dist x n ht h).trans_lt hn)).le

theorem local_pair (K : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 → ℂ)
    (hc : Continuous (fun p : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 => K p.1 p.2))
    (S : H →L[ℂ] H) (hs : S.IsPositive)
    (hk : ∀ g : H, ∀ᵐ t ∂unitVol, ∀ ht : t ∈ Icc (0:ℝ) 1,
      S (S g) t = ∫ y, K ⟨t,ht⟩ (projIcc 0 1 zero_le_one y) * g y ∂unitVol)
    (x y : Icc (0:ℝ) 1) :
    Tendsto (fun p : ℕ × ℕ => ⟪S (localVec x p.1),S (localVec y p.2)⟫_ℂ)
      atTop (𝓝 (K x y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := (x,y))) (ε/2) (by positivity)
  have hl : Tendsto localRadius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually_lt_const hδ)
  filter_upwards [eventually_ge_atTop (N,N)] with p hp
  have hsym : S.adjoint = S := hs.isSelfAdjoint
  have he := S.adjoint_inner_left (S (localVec y p.2)) (localVec x p.1)
  rw [hsym] at he
  rw [dist_eq_norm,he,local_inner]
  refine lt_of_le_of_lt (local_mean_bound x p.1 _ ((Lp.memLp _).integrable (by norm_num))
    (K x y) (ε/2) ?_) (half_lt_self hε)
  filter_upwards [hk (localVec y p.2)] with t ht htx
  have h := Ioc_subset_Icc_self (localCell_subset x p.1 htx)
  rw [ht h,local_kernel]
  have hcont : Continuous (fun z : ℝ => K ⟨t,h⟩ (projIcc 0 1 zero_le_one z)) :=
    hc.comp (continuous_const.prodMk (continuous_projIcc (h := zero_le_one)))
  have hi : Integrable (fun z : ℝ => K ⟨t,h⟩ (projIcc 0 1 zero_le_one z)) unitVol :=
    (hcont.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := 1))).mono_set
      Ioc_subset_Icc_self
  apply local_mean_bound y p.2 _ hi
  filter_upwards with z hzy
  have hz := Ioc_subset_Icc_self (localCell_subset y p.2 hzy)
  rw [projIcc_of_mem _ hz, ← dist_eq_norm]
  have hdist : dist ((⟨t,h⟩,⟨z,hz⟩) : Icc (0:ℝ) 1 × Icc (0:ℝ) 1) (x,y) < δ := by
    rw [Prod.dist_eq]
    exact max_lt ((localCell_dist x p.1 htx h).trans_lt (hN _ hp.1))
      ((localCell_dist y p.2 hzy hz).trans_lt (hN _ hp.2))
  exact (hd hdist).le
end MO469547
end
end

-- KernelFrame
section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace MO469547

/-- Recover continuous evaluation vectors directly from the integral identity for S². -/
theorem kernel_frame (K : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 → ℂ)
    (hc : Continuous (fun p : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 => K p.1 p.2))
    (S : H →L[ℂ] H) (hS : S.IsPositive) (hd : DenseRange S)
    (hk : ∀ g : H, ∀ᵐ t ∂unitVol, ∀ ht : t ∈ Icc (0:ℝ) 1,
      S (S g) t = ∫ y, K ⟨t,ht⟩ (Set.projIcc 0 1 zero_le_one y) * g y ∂unitVol) :
    ∃ Φ : Icc (0:ℝ) 1 → H, Continuous Φ ∧
      (∀ x y, ⟪Φ x,Φ y⟫_ℂ = K x y) ∧
      ∀ g : H, ∀ᵐ t ∂unitVol, ∀ ht : t ∈ Icc (0:ℝ) 1, S g t = ⟪Φ ⟨t,ht⟩,g⟫_ℂ := by
  obtain ⟨Φ,hΦ,lim,gram_eq⟩ := continuous_features K hc
    (fun x n => S (localVec x n)) (local_pair K hc S hS hk)
  refine ⟨Φ,hΦ,gram_eq,extend_rep S hd Φ ?_⟩
  intro v
  let F := fun x => ∫ y, K x (Set.projIcc 0 1 zero_le_one y) * v y ∂unitVol
  have he (x : Icc (0:ℝ) 1) : F x = ⟪Φ x,S v⟫_ℂ := by
    have ha := local_eval F (continuous_kernel_integral hc v) (S (S v)) (hk v) x
    have hb : Tendsto (fun n => ⟪S (localVec x n),S v⟫_ℂ) atTop (𝓝 ⟪Φ x,S v⟫_ℂ) :=
      (lim x).inner tendsto_const_nhds
    exact tendsto_nhds_unique ha (hb.congr (fun n => hS.isSymmetric (localVec x n) (S v)))
  filter_upwards [hk v] with t ht
  exact fun hi => (ht hi).trans (he ⟨t,hi⟩)

end MO469547
end

-- GridInverse
section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
namespace MO469547

private def largeQuarter {n : ℕ} (z : Fin (n+1) → ℂ) (i : Fin n) : Fin (4*n) :=
  ⟨if ‖z i.succ‖ ≤ ‖z i.castSucc‖ then 4*i.val else 4*i.val+3, by split <;> omega⟩

private def edgePeak {n : ℕ} (z : Fin (n+1) → ℂ) (i : Fin n) : ℝ :=
  max ‖z i.castSucc‖ ‖z i.succ‖

private theorem largeQuarter_inj {n : ℕ} (z : Fin (n+1) → ℂ) : Function.Injective (largeQuarter z) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  simp only [largeQuarter] at he
  split_ifs at he <;> omega

private theorem quarter_bound {x y : ℂ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (h : ‖y‖ ≤ ‖x‖) : ‖x‖ ≤ 2 * ‖(1-t) • x + t • y‖ := by
  have hb := norm_sub_le ((1-t) • x + t • y) (t • y)
  rw [add_sub_cancel_right,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht,abs_of_nonneg (by linarith : 0 ≤ 1-t)] at hb
  nlinarith [mul_le_mul_of_nonneg_left h ht,norm_nonneg x]

private theorem on_largeQuarter {n : ℕ} (z : Fin (n+1) → ℂ) (i : Fin n) {x : ℝ}
    (hx : x ∈ cell (largeQuarter z i)) : edgePeak z i ≤ 2 * ‖interpValue n z x‖ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast i.pos
  have hp := cell_parameter _ hx
  simp only [largeQuarter,Nat.cast_mul,Nat.cast_ofNat] at hp
  have he (h : 0 < (n:ℝ)*x-i.val) (h' : (n:ℝ)*x-i.val ≤ 1) : x ∈ cell i :=
    ⟨(div_lt_iff₀ hn).mpr (by linarith),(le_div_iff₀ hn).mpr (by linarith)⟩
  unfold edgePeak
  split_ifs at hp with h
  · push_cast at hp
    rw [max_eq_left h,interpValue_cell z i (he (by linarith [hp.1]) (by linarith [hp.2]))]
    exact quarter_bound (by linarith [hp.1]) (by linarith [hp.2]) h
  · push_cast at hp
    have h' := (lt_of_not_ge h).le
    rw [max_eq_right h',interpValue_cell z i (he (by linarith [hp.1]) (by linarith [hp.2])),add_comm]
    have hb := quarter_bound (t:=1-((n:ℝ)*x-i.val)) (by linarith [hp.2]) (by linarith [hp.1]) h'
    rwa [sub_sub_cancel] at hb

private def peakVector {n : ℕ} (z : Fin (n+1) → ℂ) : H :=
  ∑ i : Fin n, (edgePeak z i : ℂ) • cellVector (largeQuarter z i)

private theorem peak_sq {n : ℕ} (z : Fin (n+1) → ℂ) :
    ‖peakVector z‖^2 = (4*(n:ℝ))⁻¹ * ∑ i, (edgePeak z i)^2 := by
  have he : ⟪peakVector z,peakVector z⟫_ℂ =
      ((4:ℂ)*n)⁻¹ * ∑ i, (edgePeak z i : ℂ)^2 := by
    simp only [peakVector,sum_inner,inner_sum,inner_smul_left,inner_smul_right,cellVector_inner]
    simp [
      (largeQuarter_inj z).eq_iff,Finset.mul_sum,sq,mul_comm,mul_left_comm]
  rw [inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  push_cast
  exact he

private theorem peak_bound {n : ℕ} (z : Fin (n+1) → ℂ) :
    ‖peakVector z‖ ≤ 2 * ‖interpolate n z‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have h (i : Fin n) : ∀ᵐ x ∂unitVol, ((edgePeak z i : ℂ) • cellVector (largeQuarter z i) : H) x =
      (edgePeak z i : ℂ) * (cell (largeQuarter z i)).indicator (fun _ => (1:ℂ)) x := by
    have hh : ⇑(cellVector (largeQuarter z i)) =ᵐ[unitVol]
        (cell (largeQuarter z i)).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_smul (edgePeak z i : ℂ) (cellVector (largeQuarter z i)),hh] with x hx he
    rw [hx,Pi.smul_apply,he,smul_eq_mul]
  filter_upwards [ae_all_iff.mpr h,Lp.coeFn_finsetSum Finset.univ
    (fun i => (edgePeak z i : ℂ) • cellVector (largeQuarter z i)),interpolate_ae n z] with x hx he hy
  unfold peakVector
  rw [he,Finset.sum_apply,hy]
  by_cases hb : ∃ i, x ∈ cell (largeQuarter z i)
  · obtain ⟨i,hi⟩ := hb
    rw [Finset.sum_eq_single i]
    · rw [hx i,indicator_of_mem hi,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ edgePeak z i from (norm_nonneg _).trans (le_max_left _ _))]
      exact on_largeQuarter z i hi
    · intro j _ hji
      have hnot := Set.disjoint_left.mp (cell_disjoint ((largeQuarter_inj z).ne hji.symm)) hi
      rw [hx j,indicator_of_notMem hnot,mul_zero]
    · simp
  · push Not at hb
    simp only [hx,indicator_of_notMem (hb _),mul_zero,Finset.sum_const_zero,norm_zero]
    positivity

private theorem peak_sum {n : ℕ} (hn : 0<n) (z : Fin (n+1) → ℂ) :
    (∑ i, ‖z i‖^2) ≤ 2 * ∑ i, (edgePeak z i)^2 := by
  have h : (∑ i : Fin n, ‖z i.castSucc‖^2) ≤ ∑ i, (edgePeak z i)^2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
  let j : Fin n := ⟨n-1,by omega⟩
  have he : j.succ = Fin.last n := Fin.ext (by simp [j]; omega)
  have hh : ‖z (Fin.last n)‖^2 ≤ ∑ i, (edgePeak z i)^2 := by
    rw [← he]
    apply le_trans (b := (edgePeak z j)^2)
    · exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
    · exact Finset.single_le_sum (f:=fun i => (edgePeak z i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [Fin.sum_univ_castSucc]
  linarith

theorem step_le_interpolate {n : ℕ} (hn : 0<n) (z : Fin (n+1) → ℂ) :
    ‖step n z‖ ≤ 6 * ‖interpolate n z‖ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : ‖step n z‖^2 ≤ 9 * ‖peakVector z‖^2 := by
    rw [step_norm_sq,peak_sq]
    have h := peak_sum hn z
    have hp : 0 ≤ ∑ i, (edgePeak z i)^2 := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h hn'.le,mul_nonneg hn'.le hp]
  have hb : ‖step n z‖ ≤ 3 * ‖peakVector z‖ :=
    le_of_sq_le_sq (by linarith) (by positivity)
  linarith [peak_bound z]

theorem outside_domain_interpolate {S : H →L[ℂ] H} (hs : S.IsPositive)
    (Φ : Icc (0:ℝ) 1 → H) (ha : Tendsto (approxOp Φ) atTop (𝓝 S))
    (f : Icc (0:ℝ) 1 → ℂ) (hf : Continuous f) (u : H)
    (hu : ∀ᵐ x ∂unitVol, ∀ h : x ∈ Icc (0:ℝ) 1, u x = f ⟨x,h⟩)
    (hout : u ∉ Set.range S) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : E n,
      CFC.sqrt (gram Φ n) y = WithLp.toLp 2 (fun i => f (node i)) → C < ‖interpolate n y‖ := by
  filter_upwards [outside_domain_grid hs Φ ha f hf u hu hout (12*C),eventually_gt_atTop 0,
    scale_tendsto.eventually_lt_const (by norm_num : (1:ℝ)<2)] with n hh hn hscale
  intro y hy
  have he := congrArg norm (iso_scaled n y)
  have hnorm : ‖gridFactor n‖ = (Real.sqrt n)⁻¹ := by
    have h := congrArg norm (gridFactor_sq n)
    rw [norm_pow,norm_inv,Complex.norm_natCast] at h
    rw [← Real.sqrt_sq (norm_nonneg (gridFactor n)), h, Real.sqrt_inv]
  rw [LinearIsometry.norm_map,norm_smul,hnorm,inv_mul_eq_div,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (scale_pos hn)] at he
  have h := hh y hy
  rw [he] at h
  linarith [step_le_interpolate hn y,mul_le_mul_of_nonneg_right hscale.le (norm_nonneg (step n y))]

end MO469547
end
end

-- Entry
section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace
namespace MO469547

theorem frame_limit (S : H →L[ℂ] H) (Φ : Icc (0:ℝ) 1 → H)
    (hS : S.IsPositive) (hd : DenseRange S) (hc : Continuous Φ)
    (hs : ∀ g : H, ∀ᵐ x ∂unitVol, ∀ hx : x ∈ Icc (0:ℝ) 1,
      S g x = ⟪Φ ⟨x,hx⟩,g⟫_ℂ) (g : H) :
    OMA.S_mo_469547.Conclusion (fun x y => ⟪Φ x, Φ y⟫_ℂ) (fun x => ⟪Φ x,g⟫_ℂ) g := by
  apply frame_conclusion
  intro y hy
  apply interpolate_tendsto_of_scaled
  choose u hu using fun n => (minSol_rootAA (approxOp Φ n) g).exists
  apply (tendsto_minSol hS hd (approxOp_tendsto Φ hc S hs) g hu).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (minSol_rootAA (approxOp Φ n) g).unique (hu n) (discrete_lift Φ hn g (hy n hn))

/-- Bounded interpolants along even one unbounded sequence of solvable meshes
characterize the full inverse-square-root domain for continuous data. -/
theorem grid_domain_iff (K : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 → ℂ)
    (hc : Continuous (fun p : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 => K p.1 p.2))
    (S : H →L[ℂ] H) (hS : S.IsPositive) (hd : DenseRange S)
    (hk : ∀ g : H, ∀ᵐ t ∂unitVol, ∀ ht : t ∈ Icc (0:ℝ) 1,
      S (S g) t = ∫ y, K ⟨t,ht⟩ (Set.projIcc 0 1 zero_le_one y) * g y ∂unitVol)
    (f : Icc (0:ℝ) 1 → ℂ) (hf : Continuous f) (u : H)
    (hu : ∀ᵐ x ∂unitVol, ∀ h : x ∈ Icc (0:ℝ) 1, u x = f ⟨x,h⟩) :
    u ∈ range S ↔ ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, ∃ y : E n,
      OMA.S_mo_469547.FiniteOutput K f n y ∧ ‖interpolate n y‖ ≤ C := by
  classical
  obtain ⟨Φ,hΦ,he,hs⟩ := kernel_frame K hc S hS hd hk
  have eqK : (fun x y => ⟪Φ x,Φ y⟫_ℂ) = K := funext fun x => funext (he x)
  rw [← eqK]
  constructor
  · rintro ⟨g,rfl⟩
    have ef : f = (fun x => ⟪Φ x,g⟫_ℂ) := by
      apply continuous_rep_unique hf (hΦ.inner continuous_const)
      filter_upwards [hu,hs g] with x h₁ h₂
      exact fun hx => (h₁ hx).symm.trans (h₂ hx)
    rw [ef]
    obtain ⟨hex,hlim⟩ := frame_limit S Φ hS hd hΦ hs g
    choose y hy using fun n hn => (hex n hn).exists
    let z : ∀ n, E n := fun n => if h : 0 < n then y n h else 0
    have hz (n : ℕ) (hn : 0 < n) :
        OMA.S_mo_469547.FiniteOutput (fun x w => ⟪Φ x,Φ w⟫_ℂ) (fun x => ⟪Φ x,g⟫_ℂ) n (z n) := by
      simpa only [z,dif_pos hn] using hy n hn
    refine ⟨‖g‖ + 1, Filter.Eventually.frequently ?_⟩
    filter_upwards [eventually_gt_atTop 0,
      (hlim z hz).norm.eventually_lt_const (show ‖g‖ < ‖g‖ + 1 by linarith)] with n hn hb
    exact ⟨z n,hz n hn,hb.le⟩
  · rintro ⟨C,hfreq⟩
    by_contra hout
    have hdiv := outside_domain_interpolate hS Φ (approxOp_tendsto Φ hΦ S hs) f hf u hu hout C
    obtain ⟨n,⟨y,⟨G,hG,hsolve,_⟩,hb⟩,hn⟩ := (hfreq.and_eventually hdiv).exists
    have eg : G = gram Φ n := by
      ext z i
      exact (hG z i).trans (gram_apply Φ n z i).symm
    subst G
    exact (hn y hsolve).not_ge hb

end MO469547

theorem OMA.solution : type_of% @OMA.S_mo_469547.main := by
  intro K hc S hS hd hk g
  obtain ⟨Φ,hΦ,he,hs⟩ := MO469547.kernel_frame K hc S hS hd hk
  refine ⟨fun x => ⟪Φ x,g⟫_ℂ, hΦ.inner continuous_const, hs g, ?_⟩
  have eqK : (fun x y => ⟪Φ x,Φ y⟫_ℂ) = K := funext fun x => funext (he x)
  rw [← eqK]
  exact MO469547.frame_limit S Φ hS hd hΦ hs g
end

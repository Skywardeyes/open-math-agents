import OMAStatements.S_mo_353782
import Mathlib

/-!
# Approximation of relative first jets by finite sums of scalar tensors

Source: ipreferpi, https://mathoverflow.net/questions/353782
Credit: @Skywardeyes with OpenAI Codex.

The proof integrates a finite partition of unity to approximate the derivative,
controls the residual on interval components, and uses finitely many clopen pieces
to repair the values. A differentiable approximation to the norm made from
finitely many norm-one functionals provides truncation on locally compact sets.
The local derivative-sum observation was already made in the original comments.
-/

section
open Set Metric
noncomputable section
namespace MO353782

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]





/-- Both the values and relative derivatives take values in one finite-dimensional subspace. -/
def FiniteJet (K : Set ℝ) (f d : ℝ → X) : Prop :=
  ∃ V : Submodule ℝ X, Module.Finite ℝ V ∧ ∀ x∈K, f x∈V ∧ d x∈V

/-- The supports relative to K lie in a common compact subset of K. -/
def CompactJet (K : Set ℝ) (f d : ℝ → X) : Prop :=
  ∃ C : Set ℝ, IsCompact C ∧ C ⊆ K ∧ ∀ x ∈ K, x ∉ C → f x=0 ∧ d x=0



omit [NormedSpace ℝ X] in
theorem compactJet_vanish {K : Set ℝ} {f d : ℝ → X} (h : CompactJet K f d) :
    VanishesOn K f ∧ VanishesOn K d := by
  obtain ⟨C,hC,hCK,hz⟩ := h
  constructor
  · intro ε hε
    exact ⟨C,hC,hCK,fun x hx hnx => by rw [(hz x hx hnx).1,norm_zero]; exact hε.le⟩
  · intro ε hε
    exact ⟨C,hC,hCK,fun x hx hnx => by rw [(hz x hx hnx).2,norm_zero]; exact hε.le⟩

end MO353782
end
end

section
open Set
namespace MO353782

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]




theorem testPath_hasDerivAt (t : ℝ) :
    HasDerivAt (testPath (E := E)) testSlope t := by
  change HasDerivAt (fun s : ℝ ↦ ((1-s,s),(0:E))) ((-1,1),0) t
  simpa only [Pi.sub_apply, zero_sub, id_eq] using
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).prodMk (hasDerivAt_id t)).prodMk
      (hasDerivAt_const t (0 : E))

theorem testPath_jet : JetOn (Icc 0 1) (testPath (E := E)) (fun _ ↦ testSlope) := by
  exact ⟨fun t _ ↦ (testPath_hasDerivAt t).continuousAt.continuousWithinAt,
    continuousOn_const, fun t _ ↦ (testPath_hasDerivAt t).hasDerivWithinAt⟩

/-- At least one endpoint has value error at least one half for every pure tensor. -/
theorem pure_endpoint_gap (u : ℝ → ℝ) (v : (ℝ × ℝ) × E) :
    1/2 ≤ max ‖testPath 0 - u 0 • v‖ ‖testPath 1 - u 1 • v‖ := by
  by_contra! h
  have h0 := max_lt_iff.mp h
  have b0 : max |1-u 0*v.1.1| |u 0*v.1.2| < 1/2 := by
    simpa [testPath, Prod.norm_def, Real.norm_eq_abs] using
      lt_of_le_of_lt (norm_fst_le (testPath 0 - u 0 • v)) h0.1
  have b1 : max |u 1*v.1.1| |1-u 1*v.1.2| < 1/2 := by
    simpa [testPath, Prod.norm_def, Real.norm_eq_abs] using
      lt_of_le_of_lt (norm_fst_le (testPath 1 - u 1 • v)) h0.2
  obtain ⟨h00,h01⟩ := max_lt_iff.mp b0
  obtain ⟨h10,h11⟩ := max_lt_iff.mp b1
  have a : |u 0*v.1.2| < |u 0*v.1.1| := by
    linarith [(abs_lt.mp h00).2, le_abs_self (u 0*v.1.1)]
  have b : |u 1*v.1.1| < |u 1*v.1.2| := by
    linarith [(abs_lt.mp h11).2, le_abs_self (u 1*v.1.2)]
  simp only [abs_mul] at a b
  exact (lt_of_mul_lt_mul_left a (abs_nonneg _)).not_gt
    (lt_of_mul_lt_mul_left b (abs_nonneg _))

/-- The affine pure tensor with the same derivative attains this value error
at all times, so the same constant is sharp for the maximum of both jet errors. -/
theorem pure_sharp (t : ℝ) :
    ‖testPath t - (t-1/2) • (testSlope (E := E))‖ = 1/2 ∧
      HasDerivAt (fun s : ℝ ↦ (s-1/2) • (testSlope (E := E))) testSlope t := by
  constructor
  · have h : testPath t - (t-1/2) • (testSlope (E := E)) = ((1/2,1/2),0) := by
      ext <;> simp [testPath, testSlope]
      ring
    rw [h]
    norm_num [Prod.norm_def, Real.norm_eq_abs]
  · simpa only [id_eq, one_smul] using
      ((hasDerivAt_id t).sub_const (1/2 : ℝ)).smul_const (testSlope (E := E))

end MO353782
end

section
open Set MeasureTheory
open scoped BigOperators

namespace MO353782

/-- A continuous derivative field prescribed only on a compact real set can be
approximated by the derivative of a global finite-dimensional primitive. -/
theorem compact_finite_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set ℝ} (hK : IsCompact K) (d : ℝ → E) (hd : ContinuousOn d K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P q : ℝ → E) (V : Submodule ℝ E), Module.Finite ℝ V ∧ Continuous q ∧
      (∀ x, HasDerivAt P (q x) x) ∧ (∀ x, P x ∈ V ∧ q x ∈ V) ∧
      ∀ x ∈ K, ‖d x - q x‖ ≤ ε := by
  classical
  have hloc (c : K) : ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ K, dist x (c : ℝ) < r → dist (d x) (d c) < ε :=
    Metric.continuousWithinAt_iff.mp (hd c c.property) ε hε
  choose r hr hnear using hloc
  let U (c : K) := Metric.ball (c : ℝ) (r c)
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hr _)⟩)
  let W (i : S) := U i.val
  have hcover : K ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hS hx)
    exact mem_iUnion.mpr ⟨⟨c,hc⟩, hxc⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hK.isClosed W
    (fun _ ↦ Metric.isOpen_ball) hcover
  let v (i : S) : E := d i.val
  let V := Submodule.span ℝ (Set.range v)
  let A (i : S) (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, ρ i u
  let P (x : ℝ) : E := ∑ i, A i x • v i
  let q (x : ℝ) : E := ∑ i, ρ i x • v i
  have hv (i : S) : v i ∈ V := Submodule.subset_span (mem_range_self i)
  refine ⟨P, q, V, Module.Finite.span_of_finite ℝ (Set.finite_range v), ?_, ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun i _ ↦ (ρ i).continuous.smul continuous_const
  · intro x
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.smul_const
    exact intervalIntegral.integral_hasDerivAt_right ((ρ i).continuous.intervalIntegrable ..)
      (ρ i).continuous.stronglyMeasurable.stronglyMeasurableAtFilter (ρ i).continuous.continuousAt
  · intro x
    exact ⟨V.sum_mem fun i _ ↦ V.smul_mem _ (hv i), V.sum_mem fun i _ ↦ V.smul_mem _ (hv i)⟩
  · intro x hx
    have hs : ∑ i, ρ i x = 1 := ρ.sum_finsupport' hx (Finset.subset_univ _)
    have he : d x - q x = ∑ i, ρ i x • (d x - v i) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul, q]
    rw [he]
    calc
      ‖∑ i, ρ i x • (d x - v i)‖ ≤ ∑ i, ‖ρ i x • (d x - v i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ρ i x * ε := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg i x)]
        by_cases hi : ρ i x = 0
        · simp [hi]
        · have hxW : x ∈ W i := hρ i (subset_closure hi)
          exact mul_le_mul_of_nonneg_left (by
            simpa [dist_eq_norm, v] using (hnear i.val x hx hxW).le) (ρ.nonneg i x)
      _ = ε := by rw [← Finset.sum_mul, hs, one_mul]

theorem compact_finite_primitive_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set ℝ} (hK : IsCompact K) (d : ℝ → E) (hd : ContinuousOn d K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P q : ℝ → E, JetOn K P q ∧ FiniteJet K P q ∧ ∀ x ∈ K, ‖d x - q x‖ ≤ ε := by
  obtain ⟨P,q,V,hV,hq,hP,hmem,herr⟩ := compact_finite_primitive hK d hd hε
  exact ⟨P, q, ⟨(fun x _ ↦ (hP x).continuousAt.continuousWithinAt), hq.continuousOn,
    fun x _ ↦ (hP x).hasDerivWithinAt⟩, ⟨V,hV,fun x _ ↦ hmem x⟩, herr⟩

end MO353782
end

section
open Set Filter Topology TopologicalSpace
open scoped Function

namespace MO353782

private theorem clopen_inside_component_open {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] {x : Y} {U : Set Y} (hU : IsOpen U) (hx : connectedComponent x ⊆ U) :
    ∃ V : Clopens Y, x ∈ V ∧ (V : Set Y) ⊆ U := by
  let I := {s : Set Y // IsClopen s ∧ x ∈ s}
  let : Nonempty I := ⟨⟨univ,isClopen_univ,mem_univ x⟩⟩
  have hdir : Directed (· ⊇ ·) (fun s : I => s.val) := by
    intro s t
    exact ⟨⟨s.val ∩ t.val,s.2.1.inter t.2.1,s.2.2,t.2.2⟩, inter_subset_left,inter_subset_right⟩
  rw [connectedComponent_eq_iInter_isClopen] at hx
  obtain ⟨s,hs⟩ := exists_subset_nhds_of_compactSpace hdir (fun s => s.2.1.isClosed)
    (fun y hy => hU.mem_nhds (hx hy))
  exact ⟨⟨s.val,s.2.1⟩,s.2.2,hs⟩

/-- Small oscillation on components gives a finite clopen partition, even when the connected
components themselves are not open. -/
theorem component_partition {Y E : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [PseudoMetricSpace E] (h : Y → E) (hc : Continuous h) (r : ℝ)
    (hosc : ∀ x y : Y, y ∈ connectedComponent x → dist (h y) (h x) < r) :
    ∃ (n : ℕ) (s : Fin n → Clopens Y) (w : Fin n → E),
      (∀ x, ∃! i, x ∈ s i) ∧ ∀ i x, x ∈ s i → dist (h x) (w i) < r := by
  classical
  choose c hcx hcs using fun x => clopen_inside_component_open
    (Metric.isOpen_ball.preimage hc) (fun y hy => hosc x y hy)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (c x : Set Y))
    (fun x => (c x).isOpen) (fun x _ => mem_iUnion.mpr ⟨x,hcx x⟩)
  let V : Fin t.card → Clopens Y := fun i => c (t.equivFin.symm i).val
  have hV : univ ⊆ ⋃ i, (V i : Set Y) := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion_of_mem (t.equivFin ⟨a,ha⟩) (by simpa [V] using hxa)
  obtain ⟨W,hWle,hWun,hWd⟩ := Fintype.exists_disjointed_le V
  simp only [← SetLike.coe_set_eq, Clopens.coe_finset_sup, Finset.mem_univ, iUnion_true] at hWun
  refine ⟨t.card,W,fun i => h (t.equivFin.symm i).val,?_,fun i x hx => hcs _ (hWle i hx)⟩
  intro x
  obtain ⟨i,hi⟩ := mem_iUnion.mp ((hWun ▸ hV) (mem_univ x))
  refine ⟨i,hi,fun j hj => hWd.eq ?_⟩
  simpa [← Clopens.coe_disjoint,not_disjoint_iff] using! ⟨x,hj,hi⟩

theorem component_derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set ℝ} {h d : ℝ → E} {δ : ℝ}
    (hd : ∀ x ∈ K, HasDerivWithinAt h (d x) K x) (hb : ∀ x ∈ K, ‖d x‖ ≤ δ)
    (x y : K) (hy : y ∈ connectedComponent x) : ‖h y-h x‖ ≤ δ*‖(y:ℝ)-x‖ := by
  let C : Set ℝ := Subtype.val '' connectedComponent x
  have hCK : C ⊆ K := by rintro _ ⟨z,-,rfl⟩; exact z.2
  have hC : Convex ℝ C :=
    (isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn).convex
  apply hC.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z (hCK hz)).mono hCK) (fun z hz => hb z (hCK hz))
  · exact ⟨x,mem_connectedComponent,rfl⟩
  · exact ⟨y,hy,rfl⟩

end MO353782
end

section
open Set Filter Topology TopologicalSpace Manifold
open scoped Classical

namespace MO353782

/-- Smooth ambient representatives of the relative indicators, constant near all points of K. -/
private theorem clopen_smooth {K : Set ℝ} (hK : IsCompact K) (s : Clopens K) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x : K,
      ∀ᶠ y in 𝓝 (x : ℝ), g y = if x ∈ s then 1 else 0 := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A := Subtype.val '' (s : Set K)
  let B := Subtype.val '' (s : Set K)ᶜ
  have hA : IsClosed A := (s.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hB : IsClosed B := (s.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have hBA : Disjoint B A := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    exact hz (Subtype.val_injective he ▸ hw)
  obtain ⟨g,hg0,hg1,-⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (n:=1) 𝓘(ℝ) hB hA hBA
  refine ⟨g,g.2.continuous,fun x => ?_⟩
  by_cases hx : x ∈ s
  · simpa only [if_pos hx] using hg1.filter_mono (nhds_le_nhdsSet (show (x : ℝ) ∈ A from ⟨x,hx,rfl⟩))
  · simpa only [if_neg hx] using hg0.filter_mono (nhds_le_nhdsSet (show (x : ℝ) ∈ B from ⟨x,hx,rfl⟩))

theorem compact_small_derivative_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set ℝ} (hK : IsCompact K) (h d : ℝ → E)
    (hd : ∀ x ∈ K, HasDerivWithinAt h (d x) K x) {δ r : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ x ∈ K, ‖d x‖ ≤ δ) (hr : δ * Metric.diam K < r) :
    ∃ (Q : ℝ → E) (V : Submodule ℝ E), Module.Finite ℝ V ∧ Continuous Q ∧
      (∀ x, Q x ∈ V) ∧ (∀ x ∈ K, HasDerivAt Q 0 x) ∧ ∀ x ∈ K, ‖h x - Q x‖ < r := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun x : K => h x) :=
    continuousOn_iff_continuous_domRestrict.mp (fun x hx => (hd x hx).continuousWithinAt)
  have hosc (x y : K) (hy : y ∈ connectedComponent x) : dist (h y) (h x) < r := by
    rw [dist_eq_norm]
    refine (component_derivative_bound hd hb x y hy).trans_lt ((mul_le_mul_of_nonneg_left ?_ hδ).trans_lt hr)
    simpa only [← dist_eq_norm] using Metric.dist_le_diam_of_mem hK.isBounded y.2 x.2
  obtain ⟨n,s,w,cover,hnear⟩ := component_partition _ hc r hosc
  choose g hg hgloc using fun i => clopen_smooth hK (s i)
  let Q (x : ℝ) : E := ∑ i, g i x • w i
  let V := Submodule.span ℝ (range w)
  refine ⟨Q,V,Module.Finite.span_of_finite ℝ (finite_range w),
    continuous_finsetSum _ (fun i _ => (hg i).smul continuous_const),
    fun x => V.sum_mem fun i _ => V.smul_mem _ (Submodule.subset_span (mem_range_self i)),?_⟩
  have aux (x : K) : ∃ j, x ∈ s j ∧ Q =ᶠ[𝓝 (x : ℝ)] (fun _ => w j) := by
    obtain ⟨j,hj,hj'⟩ := cover x
    refine ⟨j,hj,?_⟩
    have hall : ∀ᶠ y in 𝓝 (x : ℝ), ∀ i, g i y = if x ∈ s i then 1 else 0 :=
      Filter.eventually_all.mpr (fun i => hgloc i x)
    filter_upwards [hall] with y hy
    change ∑ i, g i y • w i = w j
    rw [Finset.sum_eq_single j]
    · simp [hy j,hj]
    · intro b _ hbj
      simp [hy b,show x ∉ s b from fun e => hbj (hj' b e)]
    · simp
  constructor
  · intro x hx
    obtain ⟨j,-,he⟩ := aux ⟨x,hx⟩
    exact (hasDerivAt_const x (w j)).congr_of_eventuallyEq he
  · intro x hx
    obtain ⟨j,hj,he⟩ := aux ⟨x,hx⟩
    rw [he.eq_of_nhds,← dist_eq_norm]
    exact hnear j ⟨x,hx⟩ hj

end MO353782
end

section
open Set

namespace MO353782

/-- On a compact subset of the line, both the function and its specified relative derivative
can be approximated by a single finite-dimensional jet. The derivative of the approximant at
every point of K exists even in the ambient line. -/
theorem compact_finite_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set ℝ} (hK : IsCompact K) {f d : ℝ → E} (hf : JetOn K f d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (G D : ℝ → E) (V : Submodule ℝ E), Module.Finite ℝ V ∧
      Continuous G ∧ Continuous D ∧ (∀ x, G x ∈ V ∧ D x ∈ V) ∧
      (∀ x ∈ K, HasDerivAt G (D x) x) ∧
      ∀ x ∈ K, ‖f x - G x‖ < ε ∧ ‖d x - D x‖ < ε := by
  let δ := ε / (Metric.diam K + 2)
  have hdiam := Metric.diam_nonneg (s := K)
  have hpos : 0 < Metric.diam K + 2 := by linarith
  have hδ : 0 < δ := div_pos hε hpos
  have hid : δ*(Metric.diam K+2) = ε := div_mul_cancel₀ ε hpos.ne'
  have hδsmall : δ < ε := by nlinarith [mul_nonneg hδ.le hdiam]
  have hδdiam : δ*Metric.diam K < ε := by nlinarith
  obtain ⟨P,q,V,hV,hq,hP,hPV,hder⟩ := compact_finite_primitive hK d hf.2.1 hδ
  let h (x : ℝ) := f x - P x
  let e (x : ℝ) := d x - q x
  have hderiv (x : ℝ) (hx : x ∈ K) : HasDerivWithinAt h (e x) K x :=
    (hf.2.2 x hx).sub (hP x).hasDerivWithinAt
  obtain ⟨Q,W,hW,hQ,hQW,hQd,hval⟩ :=
    compact_small_derivative_approx hK h e hderiv hδ.le hder hδdiam
  let : Module.Finite ℝ V := hV
  let : Module.Finite ℝ W := hW
  refine ⟨fun x => P x + Q x,q,V ⊔ W,inferInstance,
    (continuous_iff_continuousAt.mpr (fun x => (hP x).continuousAt)).add hQ,hq,?_,?_,?_⟩
  · intro x
    exact ⟨Submodule.add_mem_sup (hPV x).1 (hQW x), Submodule.mem_sup_left (hPV x).2⟩
  · intro x hx
    simpa only [add_zero] using (hP x).fun_add (hQd x hx)
  · intro x hx
    exact ⟨by simpa [h,sub_add_eq_sub_sub] using hval x hx, (hder x hx).trans_lt hδsmall⟩

end MO353782
end

section
open Set Metric Filter Function Topology TopologicalSpace Manifold
noncomputable section
namespace MO353782

/-- An ambient C¹ cutoff on a locally compact subspace, with a compact relative neighborhood
for every point where the cutoff can matter. -/
structure SpatialCutoff (K C : Set ℝ) where
  a : ℝ → ℝ
  L : Set ℝ
  U : Set ℝ
  bound : ℝ
  compact : IsCompact L
  sub : L ⊆ K
  openU : IsOpen U
  localIn : K ∩ U ⊆ L
  supportIn : tsupport a ⊆ U
  smooth : ContDiff ℝ 1 a
  bounds : ∀ x, a x ∈ Icc 0 1
  near : ∀ x ∈ C, a =ᶠ[𝓝 x] fun _ => 1
  bound_nonneg : 0 ≤ bound
  deriv_bound : ∀ x, |deriv a x| ≤ bound

theorem exists_spatial_cutoff {K C : Set ℝ} [LocallyCompactSpace K]
    (hC : IsCompact C) (hCK : C ⊆ K) : Nonempty (SpatialCutoff K C) := by
  let D : Set K := Subtype.val ⁻¹' C
  have him : Subtype.val '' D = C := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact hz
    · intro hx; exact ⟨⟨x,hCK hx⟩,hx,rfl⟩
  have hD : IsCompact D := IsEmbedding.subtypeVal.isCompact_iff.mpr (him ▸ hC)
  obtain ⟨L,hL,-,hDL,-⟩ := exists_compact_closed_between hD isOpen_univ (subset_univ D)
  obtain ⟨U,hU,hUL⟩ := isOpen_induced_iff.mp (isOpen_interior (s:=L))
  have hCU : C ⊆ U := by
    intro x hx
    have hh : (⟨x,hCK hx⟩ : K) ∈ interior L := hDL hx
    rwa [← hUL] at hh
  obtain ⟨V,hV,hCV,hVU,hVc⟩ := exists_open_between_and_isCompact_closure hC hU hCU
  obtain ⟨a,ha0,ha1,ha⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n:=1) 𝓘(ℝ)
    hV.isClosed_compl hC.isClosed (disjoint_left.mpr (fun _ hx hy => hx (hCV hy)))
  have hs : ContDiff ℝ 1 (a : ℝ → ℝ) := a.2.contDiff
  have hsupport : tsupport (a : ℝ → ℝ) ⊆ closure V := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply subset_closure
    by_contra hxV
    exact hx (ha0.self_of_nhdsSet x hxV)
  have hc : Continuous (fun x => |deriv (a : ℝ → ℝ) x|) := (hs.continuous_deriv (by norm_num)).abs
  obtain ⟨B,hB⟩ := (hVc.image hc).bddAbove
  refine ⟨⟨a, Subtype.val '' L,U,max B 0,hL.image continuous_subtype_val,
    fun _ ⟨z,_,e⟩ => e ▸ z.property,hU,?_,hsupport.trans hVU,hs,ha,
    fun x hx => ha1.filter_mono (nhds_le_nhdsSet hx),le_max_right _ _,?_⟩⟩
  · rintro x ⟨hx,hxU⟩
    refine ⟨⟨x,hx⟩,interior_subset ?_,rfl⟩
    rw [← hUL]
    exact hxU
  · intro x
    by_cases hx : x ∈ closure V
    · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [deriv_of_notMem_tsupport (fun h => hx (hsupport h)), abs_zero]
      exact le_max_right _ _

end MO353782
end
end

section
open Set Function Filter Topology

namespace MO353782

theorem compact_to_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set ℝ} [LocallyCompactSpace K] {f d : ℝ → E} (hj : JetOn K f d)
    (hc : CompactJet K f d) {ε : ℝ} (hε : 0 < ε) :
    ∃ G D, JetOn K G D ∧ FiniteJet K G D ∧ CompactJet K G D ∧
      ∀ x ∈ K, ‖f x-G x‖ < ε ∧ ‖d x-D x‖ < ε := by
  obtain ⟨C,hC,hCK,hout⟩ := hc
  obtain ⟨s⟩ := exists_spatial_cutoff hC hCK
  let δ := ε/(s.bound+2)
  have hpos : 0 < s.bound+2 := by linarith [s.bound_nonneg]
  have hδ : 0 < δ := div_pos hε hpos
  have hid : δ*(s.bound+2) = ε := div_mul_cancel₀ ε hpos.ne'
  have herr : δ + s.bound*δ < ε := by nlinarith
  have hδε : δ < ε := by nlinarith [mul_nonneg s.bound_nonneg hδ.le]
  have hjL : JetOn s.L f d :=
    ⟨hj.1.mono s.sub,hj.2.1.mono s.sub,fun x hx => (hj.2.2 x (s.sub hx)).mono s.sub⟩
  obtain ⟨P,q,V,hV,hP,hq,hmem,hder,happ⟩ := compact_finite_approx s.compact hjL hδ
  let G (x : ℝ) := s.a x • P x
  let D (x : ℝ) := s.a x • q x + deriv s.a x • P x
  have ha := s.smooth.continuous
  have ha' := s.smooth.continuous_deriv (by norm_num)
  have houtA (x : ℝ) (hx : x ∈ K) (hn : x ∉ s.L) : x ∉ tsupport s.a :=
    fun h => hn (s.localIn ⟨hx,s.supportIn h⟩)
  have hoff (x : ℝ) (hx : x ∈ K) (hn : x ∉ s.L) : G x = 0 ∧ D x = 0 := by
    have hs := houtA x hx hn
    have hz : s.a x = 0 := notMem_support.mp (fun e => hs (subset_closure e))
    simp [G,D,hz,deriv_of_notMem_tsupport hs]
  have hderG (x : ℝ) (hx : x ∈ K) : HasDerivAt G (D x) x := by
    by_cases hL : x ∈ s.L
    · exact (s.smooth.differentiable (by norm_num) x).hasDerivAt.fun_smul (hder x hL)
    · rw [(hoff x hx hL).2]
      exact HasDerivAt.of_notMem_tsupport (fun h => houtA x hx hL (tsupport_smul_subset_left s.a P h))
  have fixed (x : ℝ) (hx : x ∈ K) :
      s.a x • f x = f x ∧ s.a x • d x = d x ∧ deriv s.a x • f x = 0 := by
    by_cases h : x ∈ C
    · have he := s.near x h
      simp [he.eq_of_nhds,he.deriv_eq]
    · simp [(hout x hx h).1,(hout x hx h).2]
  refine ⟨G,D,⟨(ha.smul hP).continuousOn,((ha.smul hq).add (ha'.smul hP)).continuousOn,
    fun x hx => (hderG x hx).hasDerivWithinAt⟩,⟨V,hV,fun x _ =>
    ⟨V.smul_mem _ (hmem x).1,V.add_mem (V.smul_mem _ (hmem x).2) (V.smul_mem _ (hmem x).1)⟩⟩,
    ⟨s.L,s.compact,s.sub,hoff⟩,?_⟩
  intro x hx
  obtain ⟨hf,hd,hf'⟩ := fixed x hx
  by_cases hL : x ∈ s.L
  · obtain ⟨he,he'⟩ := happ x hL
    have val : f x - G x = s.a x • (f x - P x) := by rw [smul_sub,hf]
    have jet : d x - D x = s.a x • (d x - q x) + deriv s.a x • (f x - P x) := by
      simp only [D,smul_sub,hd,hf',zero_sub]
      abel
    have ctrl (w : E) : ‖s.a x • w‖ ≤ ‖w‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (s.bounds x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (s.bounds x).2
    have slope : ‖deriv s.a x • (f x-P x)‖ ≤ s.bound*δ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (s.deriv_bound x) he.le (norm_nonneg _) s.bound_nonneg
    rw [val,jet]
    exact ⟨(ctrl _).trans_lt (he.trans hδε), (norm_add_le _ _).trans_lt
      ((add_le_add ((ctrl _).trans he'.le) slope).trans_lt herr)⟩
  · have hn : x ∉ C := by
      intro he
      apply houtA x hx hL
      apply subset_closure
      change s.a x ≠ 0
      rw [(s.near x he).eq_of_nhds]
      exact one_ne_zero
    simp [(hout x hx hn).1,(hout x hx hn).2,(hoff x hx hL).1,(hoff x hx hL).2,hε]

end MO353782
end

section
open Set
open scoped BigOperators

namespace MO353782

/-- Expand a compactly supported finite-dimensional relative jet in scalar
relative jets. The same fixed vectors serve for values and derivatives. -/
theorem finiteJet_tensor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set ℝ} {f d : ℝ → X} (hf : JetOn K f d) (hfin : FiniteJet K f d)
    (hc : CompactJet K f d) :
    ∃ (n : ℕ) (u v : Fin n → ℝ → ℝ) (w : Fin n → X),
      (∀ i, ScalarTerm K (u i) (v i)) ∧
      ∀ x ∈ K, f x = ∑ i, u i x • w i ∧ d x = ∑ i, v i x • w i := by
  classical
  obtain ⟨V, hV, hmem⟩ := hfin
  let : Module.Finite ℝ V := hV
  let n := Module.finrank ℝ V
  let B := Module.finBasis ℝ V
  let coord (i : Fin n) : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (B.coord i)
  choose g hg _ using fun i : Fin n ↦ exists_extension_norm_eq V (coord i)
  let w (i : Fin n) : X := B i
  have hrepr (y : X) (hy : y ∈ V) : y = ∑ i, g i y • w i := by
    let z : V := ⟨y,hy⟩
    have hz := congrArg (fun q : V ↦ (q : X)) (B.sum_repr z)
    rw [Submodule.coe_sum] at hz
    refine hz.symm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    have hh : g i y = (B.repr z) i := hg i z
    rw [hh]
    rfl
  refine ⟨n, fun i x ↦ g i (f x), fun i x ↦ g i (d x), w, ?_, ?_⟩
  · intro i
    have hji : JetOn K (fun x ↦ g i (f x)) (fun x ↦ g i (d x)) :=
      ⟨(g i).continuous.comp_continuousOn hf.1, (g i).continuous.comp_continuousOn hf.2.1,
        fun x hx ↦ (g i).hasFDerivAt.comp_hasDerivWithinAt x (hf.2.2 x hx)⟩
    have hci : CompactJet K (fun x ↦ g i (f x)) (fun x ↦ g i (d x)) := by
      obtain ⟨C,hC,hCK,hout⟩ := hc
      refine ⟨C,hC,hCK,fun x hx hxc ↦ ?_⟩
      simp [(hout x hx hxc).1, (hout x hx hxc).2]
    exact ⟨hji, compactJet_vanish hci⟩
  · intro x hx
    exact ⟨hrepr (f x) (hmem x hx).1, hrepr (d x) (hmem x hx).2⟩

end MO353782
end

section
open Set
noncomputable section
namespace MO353782

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev UnitDual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  {ℓ : X →L[ℝ] ℝ // ‖ℓ‖ ≤ 1}

theorem finite_norming {K : Set ℝ} {f : ℝ → X} (hc : ContinuousOn f K)
    (hv : VanishesOn K f) {δ : ℝ} (hδ : 0<δ) :
    ∃ T : Finset (UnitDual X), T.Nonempty ∧
      ∀ x ∈ K, ∃ ℓ ∈ T, ‖f x‖-δ ≤ (ℓ.1) (f x) := by
  classical
  obtain ⟨C,hC,hCK,hout⟩ := hv δ hδ
  have him := hC.image_of_continuousOn (hc.mono hCK)
  let U (ℓ : UnitDual X) : Set X := {y | ‖y‖-δ < ℓ.1 y}
  have hU (ℓ : UnitDual X) : IsOpen (U ℓ) :=
    isOpen_lt (continuous_norm.sub continuous_const) ℓ.1.continuous
  have hcov : f '' C ⊆ ⋃ ℓ : UnitDual X, U ℓ := by
    intro y hy
    obtain ⟨ℓ,hℓ,he⟩ := exists_dual_vector'' ℝ y
    change ℓ y=‖y‖ at he
    apply mem_iUnion.mpr
    refine ⟨⟨ℓ,hℓ⟩,?_⟩
    change ‖y‖-δ<ℓ y
    rw [he]
    linarith
  obtain ⟨T,hT⟩ := him.elim_finite_subcover U hU hcov
  let z : UnitDual X := ⟨0,by simp⟩
  refine ⟨insert z T,Finset.insert_nonempty _ _,?_⟩
  intro x hx
  by_cases hCx : x∈C
  · obtain ⟨ℓ,hℓ⟩ := mem_iUnion.mp (hT ⟨x,hCx,rfl⟩)
    obtain ⟨hm,hy⟩ := mem_iUnion.mp hℓ
    exact ⟨ℓ,Finset.mem_insert_of_mem hm,le_of_lt hy⟩
  · refine ⟨z,Finset.mem_insert_self _ _,?_⟩
    change ‖f x‖-δ ≤ (0 : X→L[ℝ]ℝ) (f x)
    simpa using sub_nonpos.mpr (hout x hx hCx)

end MO353782
end
end

section
open Set Real Finset
noncomputable section
namespace MO353782

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem exists_soft_norm {K : Set ℝ} {f d : ℝ → X} (hj : JetOn K f d)
    (hv : VanishesOn K f) {δ : ℝ} (hδ : 0<δ) :
    ∃ h e : ℝ→ℝ, JetOn K h e ∧ ∀ x∈K,
      ‖f x‖-2*δ ≤ h x ∧ h x ≤ ‖f x‖ ∧ |e x| ≤ ‖d x‖ := by
  classical
  obtain ⟨T,hT,hnorm⟩ := finite_norming hj.1 hv hδ
  let D : ℝ := T.card
  have hD1 : 1≤D := by dsimp [D]; exact_mod_cast (show 1≤T.card from hT.card_pos)
  have hD : 0<D := by linarith
  have hlogD := Real.log_nonneg hD1
  let L := (Real.log D+1)/δ
  have hL : 0<L := by dsimp [L]; positivity
  have hLδ : L*δ=Real.log D+1 := by dsimp [L]; field_simp
  let v (ℓ : UnitDual X) (x : ℝ) := exp (L*ℓ.1 (f x))
  let Z (x : ℝ) := ∑ ℓ ∈ T,v ℓ x
  let W (x : ℝ) := ∑ ℓ ∈ T,v ℓ x*ℓ.1 (d x)
  have hvpos (ℓ : UnitDual X) (x : ℝ) : 0<v ℓ x := exp_pos _
  have hpos (x : ℝ) : 0<Z x := sum_pos (fun i _ => hvpos i x) hT
  have hcv (i : UnitDual X) : ContinuousOn (v i) K :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (i.1.continuous.comp_continuousOn hj.1))
  have hcz : ContinuousOn Z K := by
    apply continuousOn_finsetSum
    intro i _
    exact hcv i
  have hcw : ContinuousOn W K := by
    apply continuousOn_finsetSum
    intro i hi
    exact (hcv i).mul (i.1.continuous.comp_continuousOn hj.2.1)
  have hz (x : ℝ) (hx : x∈K) : HasDerivWithinAt Z (L*W x) K x := by
    have hd (i : UnitDual X) : HasDerivWithinAt (v i) (v i x*(L*i.1 (d x))) K x := by
      have h := i.1.hasFDerivAt.comp_hasDerivWithinAt x (hj.2.2 x hx)
      exact (h.const_mul L).exp
    have H := HasDerivWithinAt.fun_sum (u:=T) (fun i _ => hd i)
    have hW : L*W x=∑ i ∈ T, v i x*(L*i.1 (d x)) := by
      dsimp only [W]
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [hW]
    exact H
  let H (x : ℝ) := (log (Z x)-log D)/L
  let H' (x : ℝ) := W x/Z x
  refine ⟨H,H',⟨(hcz.log (fun x _ => (hpos x).ne')).sub continuousOn_const |>.div_const L,
    hcw.div hcz (fun x _ => (hpos x).ne'),?_⟩,?_⟩
  · intro x hx
    have h := (((hz x hx).log (hpos x).ne').sub_const (log D)).div_const L
    change HasDerivWithinAt _ (W x/Z x) K x
    rw [show W x/Z x=((L*W x)/Z x)/L by field_simp]
    exact h
  · intro x hx
    have dom (i : UnitDual X) (y : X) : |i.1 y|≤‖y‖ := by
      rw [←Real.norm_eq_abs]
      exact (i.1.le_opNorm _).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right i.2 (norm_nonneg y))
    have hup : Z x ≤ D * exp (L*‖f x‖) := by
      calc
        _ ≤ ∑ _i ∈ T,exp (L*‖f x‖) := sum_le_sum fun i _ => exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (dom i _)) hL.le)
        _ = _ := by simp [D]
    have huph := Real.log_le_log (hpos x) hup
    rw [Real.log_mul hD.ne' (exp_pos _).ne',Real.log_exp] at huph
    obtain ⟨i,hi,hlow⟩ := hnorm x hx
    have low := Real.log_le_log (hvpos i x) (single_le_sum (fun i _ => (hvpos i x).le) hi)
    change log (exp (L*i.1 (f x))) ≤ log (Z x) at low
    rw [Real.log_exp] at low
    refine ⟨(le_div_iff₀ hL).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlow hL.le]),
      (div_le_iff₀ hL).mpr (by linarith),?_⟩
    rw [show H' x=W x/Z x by rfl,abs_div,abs_of_pos (hpos x),div_le_iff₀ (hpos x)]
    calc
      |W x| ≤ ∑ i ∈ T, |v i x*i.1 (d x)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ T, v i x*‖d x‖ := by
        apply sum_le_sum
        intro j _
        rw [abs_mul,abs_of_pos (hvpos j x)]
        exact mul_le_mul_of_nonneg_left (dom j _) (hvpos j x).le
      _ = ‖d x‖*Z x := by rw [mul_comm,Finset.sum_mul]

end MO353782
end
end

section
open Set Filter Topology TopologicalSpace Manifold
noncomputable section
namespace MO353782

/-- A scalar transition constant on neighborhoods of both closed plateaus. -/
structure Transition where
  s : ℝ → ℝ
  smooth : ContDiff ℝ 1 s
  bounds : ∀ x, s x ∈ Icc 0 1
  lo : ∀ x ≤ 0, s x = 0 ∧ deriv s x = 0
  hi : ∀ x ≥ 1, s x = 1 ∧ deriv s x = 0
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  slope : ∀ x, |deriv s x| ≤ bound

theorem exists_transition : Nonempty Transition := by
  obtain ⟨s,h0,h1,hs⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n:=1) 𝓘(ℝ)
    (isClosed_Iic (a:=(0:ℝ))) (isClosed_Ici (a:=(1:ℝ)))
    (disjoint_left.mpr (fun x hx hy => by change x ≤ 0 at hx; change 1 ≤ x at hy; linarith))
  have hc : ContDiff ℝ 1 (s : ℝ → ℝ) := s.2.contDiff
  have hz (x : ℝ) (hx : x ≤ 0) : s x = 0 ∧ deriv (s : ℝ → ℝ) x = 0 := by
    have e : (s : ℝ → ℝ) =ᶠ[𝓝 x] (fun _ => 0) := h0.filter_mono (nhds_le_nhdsSet (show x ∈ Iic (0:ℝ) from hx))
    exact ⟨e.eq_of_nhds,(hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq e |>.deriv⟩
  have ho (x : ℝ) (hx : 1 ≤ x) : s x = 1 ∧ deriv (s : ℝ → ℝ) x = 0 := by
    have e : (s : ℝ → ℝ) =ᶠ[𝓝 x] (fun _ => 1) := h1.filter_mono (nhds_le_nhdsSet (show x ∈ Ici (1:ℝ) from hx))
    exact ⟨e.eq_of_nhds,(hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq e |>.deriv⟩
  have hc' : Continuous (fun x => |deriv (s : ℝ → ℝ) x|) := (hc.continuous_deriv (by norm_num)).abs
  obtain ⟨b,hb⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).image hc').bddAbove
  refine ⟨⟨s,hc,hs,hz,ho,max b 0,le_max_right _ _,fun x => ?_⟩⟩
  by_cases h : x ∈ Icc (0:ℝ) 1
  · exact (hb (mem_image_of_mem _ h)).trans (le_max_left _ _)
  · have h' : x ≤ 0 ∨ 1 ≤ x := by simp only [mem_Icc,not_and_or,not_le] at h; rcases h with h|h <;> grind
    rcases h' with hl|hr
    · rw [(hz x hl).2, abs_zero]; exact le_max_right _ _
    · rw [(ho x hr).2, abs_zero]; exact le_max_right _ _

end MO353782
end
end

section
namespace MO353782

noncomputable section

def trimK (T : Transition) (δ η h : ℝ) : ℝ :=
  η + (1-η) * T.s (h/δ-1)

def trimJ (T : Transition) (δ η η' h e : ℝ) : ℝ :=
  η' * (1 - T.s (h/δ-1)) + (1-η) * (deriv T.s (h/δ-1) * (e/δ))

theorem trim_off (T : Transition) {δ η η' h e : ℝ} (hδ : 0 < δ) (hh : h ≤ δ/2)
    (hη : η = 0) (hη' : η' = 0) : trimK T δ η h = 0 ∧ trimJ T δ η η' h e = 0 := by
  have hlow := T.lo (h/δ-1) (sub_nonpos.mpr ((div_le_one hδ).mpr (by linarith)))
  simp [trimK, trimJ, hη, hη', hlow.1, hlow.2]

theorem trim_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : Transition)
    {δ η η' h e B α : ℝ} {f d : X} (hδ : 0 < δ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη' : |η'| ≤ B) (hh0 : ‖f‖ - 2*δ ≤ h) (_hh1 : h ≤ ‖f‖)
    (he : |e| ≤ ‖d‖) (hB : 0 ≤ B) (hα : 0 ≤ α) (hcore : (η=1 ∧ η'=0) ∨ ‖d‖ ≤ α) :
    ‖f - trimK T δ η h • f‖ ≤ 4*δ ∧
    ‖d - (trimJ T δ η η' h e • f + trimK T δ η h • d)‖ ≤
      (1+4*T.bound)*α + 4*B*δ := by
  have hR : 0 ≤ (1+4*T.bound)*α + 4*B*δ := by
    have := T.bound_nonneg
    positivity
  have identity (hk : trimK T δ η h = 1) (hj : trimJ T δ η η' h e = 0) :
      ‖f - trimK T δ η h • f‖ ≤ 4*δ ∧
      ‖d - (trimJ T δ η η' h e • f + trimK T δ η h • d)‖ ≤
        (1+4*T.bound)*α + 4*B*δ := by
    simpa only [hk,hj,zero_smul,one_smul,zero_add,sub_self,norm_zero] using
      (show 0 ≤ 4*δ ∧ (0:ℝ) ≤ (1+4*T.bound)*α + 4*B*δ from ⟨by positivity,hR⟩)
  rcases hcore with ⟨rfl,rfl⟩ | hd
  · apply identity <;> simp [trimK,trimJ]
  by_cases hhigh : 2*δ ≤ h
  · have hbig := T.hi (h/δ-1) (by have := (le_div_iff₀ hδ).mpr hhigh; linarith)
    apply identity <;> simp [trimK, trimJ, hbig.1, hbig.2]
  have hf : ‖f‖ ≤ 4*δ := by linarith
  let t := h/δ-1
  have ht := T.bounds t
  have hone : 0 ≤ 1-η := sub_nonneg.mpr hη1
  have hk : 0 ≤ trimK T δ η h := add_nonneg hη0 (mul_nonneg hone ht.1)
  have hk' : trimK T δ η h ≤ 1 := by
    change η+(1-η)*T.s t ≤ 1
    nlinarith [mul_nonneg hone (sub_nonneg.mpr ht.2)]
  have hk1 : |1-trimK T δ η h| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hk')]; linarith
  have hs : |1-T.s t| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1]
  have h1η : |1-η| ≤ 1 := by rw [abs_of_nonneg hone]; linarith
  have he' : |e / δ| ≤ α/δ := by
    rw [abs_div,abs_of_pos hδ]
    exact div_le_div_of_nonneg_right (he.trans hd) hδ.le
  have hj : |trimJ T δ η η' h e| ≤ B + T.bound*(α/δ) := by
    change |η'*(1-T.s t)+(1-η)*(deriv T.s t*(e/δ))| ≤ _
    calc
      _ ≤ |η'*(1-T.s t)| + |(1-η)*(deriv T.s t*(e/δ))| := abs_add_le .. 
      _ ≤ B*1 + 1*(T.bound*(α/δ)) := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul hη' hs (abs_nonneg _) hB)
          (mul_le_mul h1η (mul_le_mul (T.slope t) he' (abs_nonneg _) T.bound_nonneg)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one)
      _ = _ := by ring
  have hb (y : X) : ‖(1-trimK T δ η h) • y‖ ≤ ‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right hk1 (norm_nonneg y)
  constructor
  · simpa only [sub_smul,one_smul] using (hb f).trans hf
  · have hx : d - (trimJ T δ η η' h e • f + trimK T δ η h • d) =
        (1-trimK T δ η h) • d - trimJ T δ η η' h e • f := by
      rw [sub_smul,one_smul]; abel
    rw [hx]
    calc
      _ ≤ ‖(1-trimK T δ η h) • d‖ + ‖trimJ T δ η η' h e • f‖ := norm_sub_le .. 
      _ ≤ α + (B+T.bound*(α/δ))*(4*δ) := by
        rw [norm_smul (trimJ ..), Real.norm_eq_abs]
        exact add_le_add ((hb d).trans hd) (mul_le_mul hj hf (norm_nonneg _) (by
          have := T.bound_nonneg
          positivity))
      _ = _ := by field_simp; ring

end
end MO353782
end

section
open Set Filter Function Topology
noncomputable section
namespace MO353782

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem jet_trim {K C : Set ℝ} {f d : ℝ → X} (hf : JetOn K f d)
    (a : SpatialCutoff K C) (T : Transition) {h e : ℝ → ℝ} (hj : JetOn K h e) (δ : ℝ) :
    JetOn K (fun x => trimK T δ (a.a x) (h x) • f x)
      (fun x => trimJ T δ (a.a x) (deriv a.a x) (h x) (e x) • f x +
        trimK T δ (a.a x) (h x) • d x) := by
  have ha := a.smooth.continuous
  have ha' := a.smooth.continuous_deriv (by norm_num)
  have hT := T.smooth.continuous
  have hT' := T.smooth.continuous_deriv (by norm_num)
  have hsc : ContinuousOn (fun x => T.s (h x / δ - 1)) K :=
    hT.comp_continuousOn ((hj.1.div_const _).sub continuousOn_const)
  have hsc' : ContinuousOn (fun x => deriv T.s (h x / δ - 1)) K :=
    hT'.comp_continuousOn ((hj.1.div_const _).sub continuousOn_const)
  have hk : ContinuousOn (fun x => trimK T δ (a.a x) (h x)) K := by
    exact ha.continuousOn.add ((continuousOn_const.sub ha.continuousOn).mul hsc)
  have hkj : ContinuousOn (fun x => trimJ T δ (a.a x) (deriv a.a x) (h x) (e x)) K := by
    exact (ha'.continuousOn.mul (continuousOn_const.sub hsc)).add
      ((continuousOn_const.sub ha.continuousOn).mul (hsc'.mul (hj.2.1.div_const _)))
  refine ⟨hk.smul hf.1, (hkj.smul hf.1).add (hk.smul hf.2.1),?_⟩
  intro x hx
  have had := ((a.smooth.differentiable (by norm_num)).differentiableAt (x:=x)).hasDerivAt.hasDerivWithinAt (s:=K)
  have ht := ((hj.2.2 x hx).div_const δ).sub_const 1
  have hs := (((T.smooth.differentiable (by norm_num)).differentiableAt
    (x:=h x / δ - 1)).hasDerivAt).comp_hasDerivWithinAt x ht
  have hk' : HasDerivWithinAt (fun x => trimK T δ (a.a x) (h x))
      (trimJ T δ (a.a x) (deriv a.a x) (h x) (e x)) K x := by
    convert had.add ((had.const_sub 1).mul hs) using 1 <;> first | rfl | (dsimp [trimK,trimJ]; ring)
  convert hk'.smul (hf.2.2 x hx) using 1 <;> first | rfl | exact add_comm _ _

/-- Relative C¹ jets vanishing with their derivative at infinity can be cut off in C¹ norm. -/
theorem approx_compact_jet {K : Set ℝ} [LocallyCompactSpace K] {f d : ℝ → X}
    (hj : JetOn K f d) (hf : VanishesOn K f) (hd : VanishesOn K d) {ε : ℝ} (hε : 0 < ε) :
    ∃ G D, JetOn K G D ∧ CompactJet K G D ∧
      ∀ x ∈ K, ‖f x-G x‖ < ε ∧ ‖d x-D x‖ < ε := by
  obtain ⟨T⟩ := exists_transition
  let α := ε / (4 * (1 + 4*T.bound))
  have ht0 := T.bound_nonneg
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨C,hC,hCK,hout⟩ := hd α hα
  obtain ⟨a⟩ := exists_spatial_cutoff hC hCK
  let δ := ε / (16*(a.bound+1))
  have hb := a.bound_nonneg
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨h,e,hj',hq⟩ := exists_soft_norm hj hf hδ
  obtain ⟨F,hF,hFK,hFo⟩ := hf (δ/2) (half_pos hδ)
  let G x := trimK T δ (a.a x) (h x) • f x
  let D x := trimJ T δ (a.a x) (deriv a.a x) (h x) (e x) • f x + trimK T δ (a.a x) (h x) • d x
  refine ⟨G,D,jet_trim hj a T hj' δ, ⟨a.L ∪ F,a.compact.union hF,union_subset a.sub hFK,?_⟩,?_⟩
  · intro x hx hxC
    have hs : x ∉ tsupport a.a := fun hs => hxC (Or.inl (a.localIn ⟨hx,a.supportIn hs⟩))
    have hsmall := (hq x hx).2.1.trans (hFo x hx (fun h => hxC (Or.inr h)))
    obtain ⟨hg,hdg⟩ := trim_off T (e:=e x) hδ hsmall (image_eq_zero_of_notMem_tsupport hs) (deriv_of_notMem_tsupport hs)
    simp [G,D,hg,hdg]
  · intro x hx
    obtain ⟨hl,hu,he⟩ := hq x hx
    have hcore : (a.a x = 1 ∧ deriv a.a x = 0) ∨ ‖d x‖ ≤ α := by
      by_cases hxc : x ∈ C
      · have hp := a.near x hxc
        exact Or.inl ⟨hp.eq_of_nhds,((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq hp).deriv⟩
      · exact Or.inr (hout x hx hxc)
    obtain ⟨hv,hw⟩ := trim_bounds T hδ (a.bounds x).1 (a.bounds x).2 (a.deriv_bound x)
      hl hu he hb hα.le hcore
    have h1 : (1+4*T.bound)*α=ε/4 := by dsimp [α]; field_simp
    have h2 : 4*(a.bound+1)*δ=ε/4 := by dsimp [δ]; field_simp; ring
    constructor
    · exact hv.trans_lt (by nlinarith [mul_nonneg hb hδ.le])
    · exact hw.trans_lt (by nlinarith)

end MO353782
end
end

section
open Set Filter Topology

namespace MO353782

theorem partition_derivative {K : Set ℝ} (hK : Preperfect K) : LocalDerivativeRule K := by
  constructor
  · intro n φ d x hx hd hsum
    have h := HasDerivWithinAt.fun_sum (u:=Finset.univ) (fun i _ => hd i)
    have hsum' : (fun y : ℝ => ∑ i, φ i y) =ᶠ[𝓝[K] x] (fun _ => 1) := hsum
    have he : HasDerivWithinAt (fun _ : ℝ => (1:ℝ)) (∑ i,d i x) K x :=
      h.congr_of_eventuallyEq_of_mem hsum'.symm hx
    have hu := (hK x hx).uniqueDiffWithinAt
    exact (he.derivWithin hu).symm.trans ((hasDerivWithinAt_const x K 1).derivWithin hu)
  · intro φ d hd
    apply closure_minimal _ isClosed_closure
    intro x hdx
    by_contra h
    have hzero := notMem_tsupport_iff_eventuallyEq.mp h
    have he : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝[K] (x:ℝ)] φ := by
      rw [← map_nhds_subtype_val x]
      exact hzero.symm
    have hu := (hd x x.2).congr_of_eventuallyEq_of_mem he x.2
    have hx := (hK x x.2).uniqueDiffWithinAt
    exact hdx ((hu.derivWithin hx).symm.trans ((hasDerivWithinAt_const (x:ℝ) K 0).derivWithin hx))

private theorem sup_half_lt {Y : Type*} (g : Y → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ x, g x ≤ ε/2) : (⨆ x, g x) < ε := by
  cases isEmpty_or_nonempty Y with
  | inl h => simpa using hε
  | inr h => exact (ciSup_le hg).trans_lt (half_lt_self hε)

theorem span_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set ℝ} [LocallyCompactSpace K] : SpanDense K E := by
  intro f d hjet hf hd ε hε
  have hq : 0 < ε/4 := by positivity
  obtain ⟨F,D,hFD,hc,hfirst⟩ := approx_compact_jet hjet hf hd hq
  obtain ⟨G,H,hGH,hfin,hcomp,hsecond⟩ := compact_to_finite hFD hc hq
  obtain ⟨n,u,v,w,hs,hr⟩ := finiteJet_tensor hGH hfin hcomp
  refine ⟨n,u,v,w,hs,sup_half_lt _ hε (fun x => ?_),sup_half_lt _ hε (fun x => ?_)⟩
  · rw [← (hr x x.2).1]
    calc
      ‖f x-G x‖ ≤ ‖f x-F x‖ + ‖F x-G x‖ := by
        simpa only [dist_eq_norm] using dist_triangle (f x) (F x) (G x)
      _ ≤ ε/2 := by linarith [(hfirst x x.2).1,(hsecond x x.2).1]
  · rw [← (hr x x.2).2]
    calc
      ‖d x-H x‖ ≤ ‖d x-D x‖ + ‖D x-H x‖ := by
        simpa only [dist_eq_norm] using dist_triangle (d x) (D x) (H x)
      _ ≤ ε/2 := by linarith [(hfirst x x.2).2,(hsecond x x.2).2]

theorem pure_gap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : PureGap E := by
  have h (f : ℝ → (ℝ × ℝ) × E) : VanishesOn (Icc 0 1) f :=
    fun _ _ => ⟨Icc 0 1,isCompact_Icc,Subset.rfl,fun _ hx hn => (hn hx).elim⟩
  exact ⟨testPath_jet,h _,h _,pure_endpoint_gap,pure_sharp⟩

end MO353782
end

theorem OMA.solution : type_of% @OMA.S_mo_353782.main := by
  intro X _ _ _ _
  exact ⟨fun K _ hK => ⟨MO353782.partition_derivative hK,MO353782.span_dense⟩,MO353782.pure_gap X⟩

import OMAStatements.S_mo_443726
import Mathlib

/-!
# All values of the double-limit gap from one to two

Source: Dongyang Chen, MathOverflow question 443726
https://mathoverflow.net/questions/443726

The statement is @jeremyfo’s original contribution in upstream PR #116954.
Proof and additional formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- WeakLimit
section
open Filter Topology
namespace MO443726

theorem weak_limit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : ℕ → StrongDual ℝ X) (hφ : ∀ m, ‖φ m‖ ≤ 1) :
    ∃ (ψ : StrongDual ℝ X) (L : Filter ℕ), L.NeBot ∧ L ≤ atTop ∧
      ∀ x, Tendsto (fun m => φ m x) L (𝓝 (ψ x)) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let f : ℕ → WeakDual ℝ X := fun n => StrongDual.toWeakDual (φ n)
  have hc := WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) 1
  obtain ⟨ψ,_,hψ⟩ := hc.ultrafilter_le_nhds (Ultrafilter.map f U) (by
    rw [Ultrafilter.coe_map, le_principal_iff]
    apply Filter.mem_map.mpr
    apply Filter.Eventually.of_forall
    intro n
    change φ n ∈ Metric.closedBall (0 : StrongDual ℝ X) 1
    simpa [Metric.mem_closedBall] using hφ n)
  rw [Ultrafilter.coe_map] at hψ
  refine ⟨WeakDual.toStrongDual ψ,U,inferInstance,Ultrafilter.of_le _,fun x => ?_⟩
  exact ((WeakDual.eval_continuous x).tendsto ψ).comp (show Tendsto f (U : Filter ℕ) (𝓝 ψ) from hψ)

end MO443726
end

-- Transport
section
open Filter Topology OMA.S_mo_443726
namespace MO443726
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Reflexivity forces every existing pair of iterated limits to agree. -/
theorem reflexive_gap (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {t : ℝ} (ht : t ∈ gammaSet E) : t = 0 := by
  obtain ⟨x,φ,f,g,a,b,hx,hφ,hf,ha,hg,hb,rfl⟩ := ht
  let J := NormedSpace.inclusionInDoubleDual ℝ E
  have hj : ∀ n, ‖J (x n)‖ ≤ 1 := by
    intro n
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun ψ => by
      change ‖ψ (x n)‖ ≤ 1 * ‖ψ‖
      rw [one_mul]
      exact (ψ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hx n)))
  obtain ⟨ψ,L,hL,hLa,hψ⟩ := weak_limit φ hφ
  obtain ⟨z,M,hM,hMa,hz⟩ := weak_limit (fun n => J (x n)) hj
  obtain ⟨v,rfl⟩ := hr z
  have ef (n : ℕ) : ψ (x n) = f n :=
    tendsto_nhds_unique (hψ _) ((hf n).mono_left hLa)
  have eg (m : ℕ) : φ m v = g m :=
    tendsto_nhds_unique (hz (φ m)) ((hg m).mono_left hMa)
  have ea : ψ v = a := tendsto_nhds_unique ((hz ψ).congr ef) (ha.mono_left hMa)
  have eb : ψ v = b := tendsto_nhds_unique ((hψ v).congr eg) (hb.mono_left hLa)
  rw [← ea,← eb,sub_self,abs_zero]

theorem transport_gap (e : E ≃ₗᵢ[ℝ] F) : gammaSet E ⊆ gammaSet F := by
  rintro t ⟨x,φ,f,g,a,b,hx,hφ,hf,ha,hg,hb,he⟩
  let ψ := fun m => (φ m).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have pair (m n : ℕ) : ψ m (e (x n)) = φ m (x n) := by
    change φ m (e.symm (e (x n))) = _
    rw [e.symm_apply_apply]
  refine ⟨fun n => e (x n),ψ,f,g,a,b,fun n => by simpa using hx n,?_,?_,ha,?_,hb,he⟩
  · intro m
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖φ m (e.symm y)‖ ≤ _
    exact ((φ m).le_opNorm _).trans (by rw [e.symm.norm_map]; gcongr; exact hφ m)
  · intro n
    simpa only [pair] using hf n
  · intro m
    simpa only [pair] using hg m

theorem isometric_gaps (e : E ≃ₗᵢ[ℝ] F) : gammaSet E = gammaSet F :=
  Set.Subset.antisymm (transport_gap e) (transport_gap e.symm)

universe u

theorem lift_maximum {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {t : ℝ} (ht : 0 < t) (hy : IsGreatest (gammaSet Y) t) :
    ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z),
      CompleteSpace Z ∧ ¬Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z) ∧
      IsGreatest (gammaSet Z) t ∧ gamma Z = t := by
  let Z := ULift.{u} Y
  let e : Z ≃ₗᵢ[ℝ] Y := LinearIsometryEquiv.ulift ℝ Y
  have hm : IsGreatest (gammaSet Z) t := by rwa [isometric_gaps e]
  refine ⟨Z,inferInstance,inferInstance,inferInstance,?_,hm,hm.csSup_eq⟩
  exact fun hr => ht.ne' (reflexive_gap hr hm.1)

end MO443726
end

-- Model
section
open Filter Topology Set
open OMA.S_mo_443726

noncomputable section
namespace MO443726

def space (a : ℝ) : Submodule ℝ ((BoundedContinuousFunction ℕ ℝ) × ℝ) where
  carrier := {x | Tendsto x.1 atTop (𝓝 (a*x.2))}
  zero_mem' := by
    change Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (a*0))
    rw [mul_zero]
    exact tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    change Tendsto x.1 atTop (𝓝 (a*x.2)) at hx
    change Tendsto y.1 atTop (𝓝 (a*y.2)) at hy
    change Tendsto (fun n => x.1 n + y.1 n) atTop (𝓝 (a*(x.2+y.2)))
    rw [mul_add]
    exact hx.add hy
  smul_mem' := by
    intro c x hx
    change Tendsto x.1 atTop (𝓝 (a*x.2)) at hx
    change Tendsto (fun n => c * x.1 n) atTop (𝓝 (a*(c*x.2)))
    rw [mul_left_comm]
    exact tendsto_const_nhds.mul hx

abbrev X (a : ℝ) := ↥(space a)

theorem mem_limit {a : ℝ} (x : X a) : Tendsto x.val.1 atTop (𝓝 (a*x.val.2)) :=
  x.property

theorem space_closed (a : ℝ) : IsClosed (space a : Set ((BoundedContinuousFunction ℕ ℝ) × ℝ)) := by
  apply isClosed_of_closure_subset
  intro x hx
  change Tendsto x.1 atTop (𝓝 (a*x.2))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε / (2*(1+|a|))
  have hd : 0 < δ := by unfold δ; positivity
  have hed : δ * (2*(1+|a|)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx δ hd
  change Tendsto y.1 atTop (𝓝 (a*y.2)) at hy
  rw [Prod.dist_eq] at hxy
  have h1 := (max_lt_iff.mp hxy).1
  have h2 := (max_lt_iff.mp hxy).2
  filter_upwards [Metric.tendsto_nhds.mp hy (ε/2) (by positivity)] with n hn
  have h₁ : dist (x.1 n) (y.1 n) < δ := by
    rw [dist_eq_norm] at h1 ⊢
    exact ((x.1-y.1).norm_coe_le_norm n).trans_lt h1
  have h₂ : dist (a*y.2) (a*x.2) ≤ |a| * δ := by
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_sub_comm,← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
  linarith [dist_triangle (x.1 n) (y.1 n) (a*x.2),dist_triangle (y.1 n) (a*y.2) (a*x.2)]

instance complete_X (a : ℝ) : CompleteSpace (X a) := (space_closed a).completeSpace_coe

def coord (a : ℝ) (m : ℕ) : StrongDual ℝ (X a) :=
  let L : X a →ₗ[ℝ] ℝ :=
    { toFun := fun x => x.val.1 m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (L.mkContinuous 1 (fun (x : X a) => by
    rw [one_mul]
    exact (x.val.1.norm_coe_le_norm m).trans (le_max_left _ _)) : X a →L[ℝ] ℝ)

theorem coord_apply (a : ℝ) (m : ℕ) (x : X a) : coord a m x = x.val.1 m := rfl

theorem dual_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : StrongDual ℝ V) (h : ∀ x, ‖f x‖ ≤ ‖x‖) : ‖f‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound f zero_le_one (fun x => by simpa using h x)

end MO443726
end
end

-- Lower
section
open Filter Topology
open OMA.S_mo_443726

noncomputable section
namespace MO443726

private lemma row_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (n m : ℕ) :
    ‖if m < n then (-1 : ℝ) else a‖ ≤ 1 := by
  split
  · simp
  · rwa [Real.norm_eq_abs,abs_of_nonneg ha]

def row {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (n : ℕ) : X a :=
  ⟨(BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun m => if m < n then -1 else a) 1 (row_bound ha ha' n),1),by
    change Tendsto (fun m => if m < n then -1 else a) atTop (𝓝 (a*1))
    rw [mul_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [if_neg (not_lt.mpr hm)]⟩

theorem row_coord {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (n m : ℕ) :
    coord a m (row ha ha' n) = if m < n then -1 else a := rfl

theorem row_norm {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (n : ℕ) : ‖row ha ha' n‖ ≤ 1 := by
  refine max_le ?_ (show ‖(1:ℝ)‖ ≤ 1 by simp)
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le continuous_of_discreteTopology
    zero_le_one (row_bound ha ha' n)

private theorem elem_witness {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) (ha : 0 ≤ a) (x : ℕ → V) (φ : ℕ → StrongDual ℝ V)
    (hx : ∀ n, ‖x n‖ ≤ 1) (hb : ∀ m v, ‖φ m v‖ ≤ ‖v‖)
    (h : ∀ n m, φ m (x n) = if m < n then -1 else a) : 1+a ∈ gammaSet V := by
  refine ⟨x,φ,fun _ => a,fun _ => -1,a,-1,hx,fun m => dual_bound (φ m) (hb m),
    ?_,tendsto_const_nhds,?_,tendsto_const_nhds,?_⟩
  · intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [h,if_neg (not_lt.mpr hm)]
  · intro m
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop m] with n hn
    rw [h,if_pos hn]
  · rw [abs_of_nonneg (by linarith : 0 ≤ a - -1)]
    ring

theorem gammaSet_lower {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : 1+a ∈ gammaSet (X a) :=
  elem_witness (V := X a) a ha (row ha ha') (coord a) (row_norm ha ha')
    (fun m x => (x.val.1.norm_coe_le_norm m).trans (le_max_left _ _)) (row_coord ha ha')

end MO443726
end
end

-- GammaTail
section
open Filter Topology Set
open OMA.S_mo_443726
noncomputable section
namespace MO443726

variable {a : ℝ}

private theorem x_coord_le (x : X a) (i : ℕ) : |x.val.1 i| ≤ ‖x‖ :=
  (x.val.1.norm_coe_le_norm i).trans (le_max_left _ _)

private theorem x_scalar_le (x : X a) : |x.val.2| ≤ ‖x‖ := le_max_right _ _

private theorem x_norm_le {x : X a} {R : ℝ} (h : ∀ i, |x.val.1 i| ≤ R) (hs : |x.val.2| ≤ R) :
    ‖x‖ ≤ R := by
  have hr := (abs_nonneg _).trans hs
  exact max_le ((BoundedContinuousFunction.norm_le hr).mpr h) hs

/-- Any fixed functional is small on bounded, sufficiently late tails.
A near-maximizer on the slightly larger ball has room for both signs of every such tail. -/
theorem late_small (ψ : (X a →ₗ[ℝ] ℝ)) (hbψ : ∀ x, |ψ x| ≤ ‖x‖) {B ε : ℝ} (hb : 0 ≤ B) (he : 0 < ε) :
    ∃ N : ℕ, ∀ y : X a, y.val.2=0 → ‖y‖ ≤ B → (∀ i<N, y.val.1 i=0) → |ψ y| ≤ ε := by
  let S : Set ℝ := {s | ∃ x : X a, x.val.2=0 ∧ ‖x‖ ≤ B+1 ∧ ψ x=s}
  have hne : S.Nonempty := ⟨ψ 0,0,rfl,x_norm_le (fun _ => by change |(0:ℝ)| ≤ _; rw [abs_zero]; linarith) (by change |(0:ℝ)| ≤ _; rw [abs_zero]; linarith),rfl⟩
  have hbd : BddAbove S := by
    refine ⟨B+1,?_⟩
    rintro _ ⟨x,_,hx,rfl⟩
    exact (le_abs_self _).trans ((hbψ x).trans hx)
  obtain ⟨_,⟨x,hx,hxb,rfl⟩,hnear⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) he)
  have hl := mem_limit x
  rw [hx,mul_zero] at hl
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hl 1 one_pos)
  have aux (y : X a) (hy : y.val.2=0) (hyb : ‖y‖ ≤ B) (hyz : ∀ i<N, y.val.1 i=0) : ψ y ≤ ε := by
    have hxy : ψ (x+y) ∈ S := by
      have hs : (x+y).val.2 = 0 := (show x.val.2+y.val.2=0 by rw [hx,hy,add_zero])
      refine ⟨x+y,hs,x_norm_le (fun i => ?_) (by rw [hs,abs_zero]; linarith),rfl⟩
      change |x.val.1 i+y.val.1 i| ≤ B+1
      rcases lt_or_ge i N with h|h
      · rw [hyz i h,add_zero]
        exact (x_coord_le x i).trans hxb
      · have hi := hN i h
        rw [Real.dist_eq,sub_zero] at hi
        exact (abs_add_le _ _).trans (by linarith [(x_coord_le y i).trans hyb])
    have h := le_csSup hbd hxy
    rw [map_add] at h
    linarith
  refine ⟨N,fun y hy hyb hyz => abs_le.mpr ⟨?_,aux y hy hyb hyz⟩⟩
  have h := aux (-y) (show -y.val.2=0 by rw [hy,neg_zero]) (by change ‖-y.val‖ ≤ B; rw [norm_neg]; exact hyb)
    (fun i hi => show -y.val.1 i=0 by rw [hyz i hi,neg_zero])
  have hneg : ψ (-y) = -ψ y := map_neg ψ y
  linarith

private def flatVec (a : ℝ) : X a :=
  ⟨(BoundedContinuousFunction.const ℕ a,1),by
    change Tendsto (fun _ : ℕ => a) atTop (𝓝 (a*1))
    rw [mul_one]
    exact tendsto_const_nhds⟩

private def spikeVec (a : ℝ) (j : ℕ) : X a :=
  ⟨(BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => if i=j then (1:ℝ) else 0) 1 (by intro i; split <;> simp),0),by
      change Tendsto (fun i => if i=j then (1:ℝ) else 0) atTop (𝓝 (a*0))
      rw [mul_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop j] with i hi
      simp [hi.ne']⟩

private def headVec (x : X a) (N : ℕ) : X a :=
  x.val.2 • flatVec a + ∑ j ∈ Finset.range N, (x.val.1 j-a*x.val.2) • spikeVec a j

private theorem head_coord (x : X a) (N i : ℕ) :
    (headVec x N).val.1 i = if i<N then x.val.1 i else a*x.val.2 := by
  rw [← coord_apply,headVec,map_add,map_smul,map_sum]
  simp only [map_smul,smul_eq_mul,show coord a i (flatVec a)=a from rfl,
    show ∀ j,coord a i (spikeVec a j)=(if i=j then (1:ℝ) else 0) from fun _ => rfl]
  simp [mul_ite]
  split <;> ring

private theorem head_scalar (x : X a) (N : ℕ) : (headVec x N).val.2=x.val.2 := by
  simp [headVec,flatVec,spikeVec,Prod.snd_sum]

private theorem coeff_bound (ha : 0 ≤ a) (x : X a) (hx : ‖x‖ ≤ 1) (i : ℕ) :
    |x.val.1 i-a*x.val.2| ≤ 1+a := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg ha]
  nlinarith [(x_coord_le x i).trans hx,(x_scalar_le x).trans hx]

private theorem tail_bound (ha : 0 ≤ a) (x : X a) (hx : ‖x‖ ≤ 1) (N : ℕ) :
    ‖x-headVec x N‖ ≤ 1+a := by
  apply x_norm_le
  · intro i
    change |x.val.1 i-(headVec x N).val.1 i| ≤ _
    rw [head_coord]
    split
    · simp only [sub_self,abs_zero]
      linarith
    · exact coeff_bound ha x hx i
  · change |x.val.2-(headVec x N).val.2| ≤ _
    rw [head_scalar,sub_self,abs_zero]
    linarith

private def headCost (N : ℕ) (φ : (X a →ₗ[ℝ] ℝ)) : ℝ :=
  |φ (flatVec a)| + ∑ i ∈ Finset.range N, (1+a)*|φ (spikeVec a i)|

private theorem head_bound (ha : 0 ≤ a) (x : X a) (hx : ‖x‖ ≤ 1) (N : ℕ)
    (φ : (X a →ₗ[ℝ] ℝ)) : |φ (headVec x N)| ≤ headCost N φ := by
  simp only [headVec,map_add,map_smul,map_sum,smul_eq_mul,headCost]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((x_scalar_le x).trans hx)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (coeff_bound ha x hx i) (abs_nonneg _)

private theorem headCost_tendsto (N : ℕ) {L : Filter ℕ} {φ : ℕ → (X a →ₗ[ℝ] ℝ)}
    {ψ : (X a →ₗ[ℝ] ℝ)} (h : ∀ x, Tendsto (fun m => φ m x) L (𝓝 (ψ x))) :
    Tendsto (fun m => headCost N (φ m-ψ)) L (𝓝 0) := by
  have hd (x : X a) : Tendsto (fun m => |(φ m-ψ) x|) L (𝓝 0) := by
    simpa using ((h x).sub (tendsto_const_nhds (x:=ψ x))).abs
  have hh (i : ℕ) : Tendsto (fun m => (1+a)*|(φ m-ψ) (spikeVec a i)|) L (𝓝 0) := by
    simpa using (hd (spikeVec a i)).const_mul (1+a)
  simpa only [headCost,Finset.sum_const_zero,add_zero] using
    (hd (flatVec a)).add (tendsto_finsetSum (Finset.range N) (fun i _ => hh i))

/-- Uniform control of the difference between a dual unit ball sequence and its weak-star limit. -/
theorem weak_gap (ha : 0 ≤ a) {L : Filter ℕ} {φ : ℕ → (X a →ₗ[ℝ] ℝ)}
    {ψ : (X a →ₗ[ℝ] ℝ)} [L.NeBot] (hb : ∀ m x, |φ m x| ≤ ‖x‖)
    (h : ∀ x, Tendsto (fun m => φ m x) L (𝓝 (ψ x))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in L, ∀ x : X a, ‖x‖ ≤ 1 → |φ m x-ψ x| ≤ 1+a+ε := by
  obtain ⟨N,hn⟩ := late_small ψ (fun x => le_of_tendsto (h x).abs (Eventually.of_forall (fun m => hb m x))) (show 0 ≤ 1+a by linarith) (half_pos he)
  filter_upwards [(headCost_tendsto N h).eventually_lt_const (half_pos he)] with m hm
  intro x hx
  let y := x-headVec x N
  have hy : ‖y‖ ≤ 1+a := tail_bound ha x hx N
  have hs : |ψ y| ≤ ε/2 := by
    apply hn y _ hy
    · intro i hi
      change x.val.1 i-(headVec x N).val.1 i=0
      rw [head_coord,if_pos hi,sub_self]
    · change x.val.2-(headVec x N).val.2=0
      rw [head_scalar,sub_self]
  have hu : |φ m y| ≤ 1+a := by
    exact (hb m y).trans hy
  have hv : |φ m (headVec x N)-ψ (headVec x N)| < ε/2 :=
    lt_of_le_of_lt (head_bound ha x hx N (φ m-ψ)) hm
  have heq : φ m x-ψ x = (φ m (headVec x N)-ψ (headVec x N))+(φ m y-ψ y) := by
    have h₁ : φ m y = φ m x-φ m (headVec x N) := map_sub (φ m) x _
    have h₂ : ψ y = ψ x-ψ (headVec x N) := map_sub ψ x _
    rw [h₁,h₂]
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  linarith [abs_sub (φ m y) (ψ y)]

end MO443726
end
end

-- GammaUpper
section
open Filter Topology Set
open OMA.S_mo_443726

namespace MO443726

private theorem doubleLimit_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B t : ℝ}
    (gap : ∀ {L : Filter ℕ} {φ : ℕ → V →ₗ[ℝ] ℝ} {ψ : V →ₗ[ℝ] ℝ} [L.NeBot],
      (∀ m x, |φ m x| ≤ ‖x‖) → (∀ x, Tendsto (fun m => φ m x) L (𝓝 (ψ x))) →
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ m in L, ∀ x, ‖x‖ ≤ 1 → |φ m x-ψ x| ≤ B+ε)
    (h : t ∈ gammaSet V) : t ≤ B := by
  obtain ⟨x,φ,f,g,u,v,hx,hφ,hf,hu,hg,hv,rfl⟩ := h
  obtain ⟨ψ,L,hne,hl,hψ⟩ := weak_limit φ hφ
  let : L.NeBot := hne
  have heq (n : ℕ) : f n = ψ (x n) := tendsto_nhds_unique ((hf n).mono_left hl) (hψ (x n))
  have hb (m : ℕ) (y : V) : |φ m y| ≤ ‖y‖ :=
    ((φ m).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) (hφ m))
  apply le_of_forall_pos_le_add
  intro ε he
  rw [abs_sub_comm]
  apply le_of_tendsto (((hv.mono_left hl).sub (tendsto_const_nhds (x:=u))).abs)
  have hh := gap (L:=L) (φ:=fun m => (φ m).toLinearMap) (ψ:=ψ.toLinearMap) hb hψ he
  filter_upwards [hh] with m hm
  apply le_of_tendsto (((hg m).sub hu).abs)
  refine Eventually.of_forall fun n => ?_
  rw [heq]
  exact hm (x n) (hx n)

theorem gammaSet_upper {a t : ℝ} (ha : 0 ≤ a) (h : t ∈ gammaSet (X a)) : t ≤ 1+a :=
  doubleLimit_bound (V:=X a) (B:=1+a) (@weak_gap a ha) h

end MO443726
end

-- Spectrum
section
open OMA.S_mo_443726
namespace MO443726
universe u

theorem model_maximum {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    IsGreatest (gammaSet (X a)) (1+a) :=
  ⟨gammaSet_lower ha hb,fun _ ht => gammaSet_upper ha ht⟩

/-- Every parameter in the closed interval is attained, with a maximizing pair of sequences. -/
theorem full_interval (t : ℝ) (hl : 1 ≤ t) (hu : t ≤ 2) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      CompleteSpace E ∧ ¬Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) ∧
      IsGreatest (gammaSet E) t ∧ gamma E = t := by
  let a := t-1
  have ha : 0 ≤ a := sub_nonneg.mpr hl
  have hb : a ≤ 1 := by unfold a; linarith
  have hm := model_maximum ha hb
  rw [show 1+a = t by unfold a; ring] at hm
  exact lift_maximum (by linarith) hm

theorem refute :
    ¬ (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ¬Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) →
      gamma E = 1 ∨ gamma E = 2) := by
  intro h
  obtain ⟨E,_,_,_,hn,_,he⟩ := full_interval.{u} (3/2) (by norm_num) (by norm_num)
  rcases h E hn with h₁|h₂ <;> linarith

end MO443726
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443726.main) := MO443726.refute

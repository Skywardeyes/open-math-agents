import OMAStatements.S_mo_349164
import Mathlib

/-!
# Sharp metric projection bounds in CAT(0) cones

Source: Francesco Nobili, MathOverflow question 349164
https://mathoverflow.net/questions/349164

Formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- Model
section
open Set
open scoped InnerProductSpace
namespace MO349164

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

end MO349164
end

-- Bounds
section
open Set
open scoped InnerProductSpace
namespace MO349164
variable {X : Type*} [MetricSpace X]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {o v : X} {i : V → X} {p : V}

omit [InnerProductSpace ℝ V] in
theorem F_continuous (hi : Isometry i) (o v : X) : Continuous (F o i v) := by
  have h := hi.continuous
  unfold F bracket
  fun_prop

omit [InnerProductSpace ℝ V] in
theorem flat_radius (hi : Isometry i) (ho : i 0 = o) (h : V) : dist o (i h) = ‖h‖ := by
  rw [← ho,hi.dist_eq,dist_zero_left]

omit [InnerProductSpace ℝ V] in
theorem F_abs_le (hi : Isometry i) (ho : i 0 = o) (v : X) (h : V) :
    |F o i v h| ≤ ‖h‖ * dist o v := by
  have a := dist_triangle (i h) o v
  have b := dist_triangle o (i h) v
  have c := dist_triangle o v (i h)
  rw [dist_comm (i h) o] at a
  rw [dist_comm v (i h)] at c
  unfold F bracket
  rw [← flat_radius hi ho]
  have d := abs_le.mpr (show -dist (i h) v ≤ dist o (i h)-dist o v ∧
    dist o (i h)-dist o v ≤ dist (i h) v from ⟨by linarith,by linarith⟩)
  have e := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs] at e
  exact abs_le.mpr ⟨by nlinarith [pow_le_pow_left₀ dist_nonneg a 2],by nlinarith⟩

theorem flat_bracket (hi : Isometry i) (ho : i 0 = o) (a b : V) :
    bracket o (i a) (i b) = ⟪a,b⟫_ℝ := by
  rw [bracket,flat_radius hi ho,flat_radius hi ho,hi.dist_eq,dist_eq_norm,norm_sub_sq_real]
  ring

theorem F_smul (_hc : CAT X) (hk : Cone o) (hi : Isometry i) (ho : i 0 = o)
    (v : X) (t : ℝ) (ht : 0 ≤ t) (h : V) :
    F o i v (t • h) = t * F o i v h := by
  obtain ⟨z,hz,_,he⟩ := hk (i h) t ht
  have a := he (i (t • h))
  rw [flat_bracket hi ho,real_inner_smul_right,real_inner_self_eq_norm_sq,bracket,hz,
    flat_radius hi ho,flat_radius hi ho,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at a
  have e : z = i (t • h) := dist_eq_zero.mp (by nlinarith)
  subst z
  exact he v

/-- CN applies to every point at the specified distances. Such a point is unique. -/
theorem cn_at (hc : CAT X) {x y z : X} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : dist x z = t * dist x y) (hy : dist y z = (1-t)*dist x y) (w : X) :
    dist z w ^ 2 ≤ (1-t)*dist x w ^ 2 + t*dist y w ^ 2 - t*(1-t)*dist x y ^ 2 := by
  obtain ⟨a,ha⟩ := hc x y t ht ht'
  have h := ha z
  rw [hx,hy] at h
  have e : a = z := dist_eq_zero.mp (by nlinarith)
  exact e ▸ ha w

theorem flat_segment (hi : Isometry i) (x y : V) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (i x) (i ((1-t) • x + t • y)) = t * dist (i x) (i y) ∧
    dist (i y) (i ((1-t) • x + t • y)) = (1-t) * dist (i x) (i y) := by
  simp only [hi.dist_eq,dist_eq_norm]
  rw [show x - ((1-t) • x + t • y) = t • (x-y) by module,
    show y - ((1-t) • x + t • y) = (1-t) • (y-x) by module,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,
    abs_of_nonneg (sub_nonneg.mpr ht'),norm_sub_rev y x]
  exact ⟨rfl,rfl⟩

theorem F_concave (hc : CAT X) (hi : Isometry i) (ho : i 0 = o) (v : X) :
    ConcaveOn ℝ univ (F o i v) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have hb' : b ≤ 1 := by linarith
  have h := flat_segment hi x y hb hb'
  have cn := cn_at hc hb hb' h.1 h.2 v
  rw [hi.dist_eq,dist_eq_norm,norm_sub_sq_real] at cn
  rw [show a = 1-b by linarith]
  simp only [F,bracket,flat_radius hi ho,smul_eq_mul,norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hb,abs_of_nonneg (sub_nonneg.mpr hb')]
  nlinarith

/-- A nearest point in a geodesically convex set satisfies the distance projection
inequality. Only the segment from the minimizer to the test point is needed. -/
theorem projection_pythagoras (hc : CAT X) {C : Set X} {a b : X} 
    (hmin : ∀ z ∈ C, dist v a ≤ dist v z)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ z ∈ C,
      dist a z = t * dist a b ∧ dist b z = (1-t) * dist a b) :
    dist a v ^ 2 + dist a b ^ 2 ≤ dist b v ^ 2 := by
  by_contra! h
  let D := dist a b ^ 2
  let e := dist a v ^ 2 + D - dist b v ^ 2
  have hd : 0 ≤ D := sq_nonneg _
  have he : 0 < e := sub_pos.mpr h
  let t := min 1 (e / (D+1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos he (by linarith))
  have ht' : t ≤ 1 := min_le_left _ _
  have hte : t * (D+1) ≤ e :=
    (le_div_iff₀ (by linarith : 0 < D+1)).mp (min_le_right _ _)
  obtain ⟨z,hz,ha,hb'⟩ := hseg t ht.le ht'
  have hcn := cn_at hc ht.le ht' ha hb' v
  have hmin' := pow_le_pow_left₀ dist_nonneg (hmin z hz) 2
  rw [dist_comm v a,dist_comm v z] at hmin'
  have hn : 0 < t * (e - t*D) := mul_pos ht (by linarith)
  unfold e D at hn
  linarith

private theorem F_affine_bound (hc : CAT X) (hi : Isometry i) (ho : i 0 = o)
    (hp : Projects i v p) (h : V) :
    F o i v h ≤ F o i v p - ‖p‖^2 + ⟪h,p⟫_ℝ := by
  have hpy : dist (i p) v ^ 2 + dist (i p) (i h) ^ 2 ≤ dist (i h) v ^ 2 := by
    apply projection_pythagoras hc (C := range i)
    · rintro _ ⟨u,rfl⟩
      exact hp u
    · intro t ht ht'
      exact ⟨_,mem_range_self _,flat_segment hi p h ht ht'⟩
  rw [hi.dist_eq,dist_eq_norm,norm_sub_sq_real,real_inner_comm h p] at hpy
  simp only [F,bracket,flat_radius hi ho]
  linarith

theorem F_proj (hc : CAT X) (hk : Cone o) (hi : Isometry i) (ho : i 0 = o)
    (hp : Projects i v p) : F o i v p = ‖p‖ ^ 2 := by
  have h₀ := F_affine_bound hc hi ho hp 0
  have h₂ := F_affine_bound hc hi ho hp ((2:ℝ) • p)
  have he : F o i v 0 = 0 := by simp [F,bracket,ho]
  rw [he,inner_zero_left] at h₀
  rw [F_smul hc hk hi ho v 2 (by norm_num),real_inner_smul_left,real_inner_self_eq_norm_sq] at h₂
  linarith

theorem F_le_proj (hc : CAT X) (hk : Cone o) (hi : Isometry i) (ho : i 0 = o)
    (hp : Projects i v p) (h : V) : F o i v h ≤ ⟪h,p⟫_ℝ := by
  have hb := F_affine_bound hc hi ho hp h
  rwa [F_proj hc hk hi ho hp,sub_self,zero_add] at hb
end MO349164
end

-- Dual
section
open Set
open scoped InnerProductSpace
namespace MO349164
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def majorants (f : V → ℝ) : Set V := {q | ∀ h, f h ≤ ⟪h,q⟫_ℝ}

theorem closed_majorants (f : V → ℝ) : IsClosed (majorants f) := by
  have he : majorants f = ⋂ h : V, {q | f h ≤ ⟪h,q⟫_ℝ} := by
    ext q
    simp [majorants]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_const.inner continuous_id)

theorem convex_majorants (f : V → ℝ) : Convex ℝ (majorants f) := by
  intro x hx y hy a b ha hb hsum h
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  calc
    f h = a * f h + b * f h := by rw [← add_mul,hsum,one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx h) ha)
      (mul_le_mul_of_nonneg_left (hy h) hb)

theorem superadditive {f : V → ℝ} (hc : ConcaveOn ℝ univ f)
    (hs : ∀ a : ℝ, 0 ≤ a → ∀ x, f (a • x) = a * f x) (x y : V) :
    f x + f y ≤ f (x+y) := by
  have h := hc.2 (mem_univ x) (mem_univ y) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [← smul_add _ x y,hs _ (by norm_num)] at h
  simp only [smul_eq_mul] at h
  linarith

private theorem line_bound {f : V → ℝ}
    (hs : ∀ a : ℝ, 0 ≤ a → ∀ x, f (a • x) = a * f x)
    (ha : ∀ x y, f x + f y ≤ f (x+y)) (h : V) (t : ℝ) : f (t • h) ≤ t * f h := by
  rcases le_total 0 t with ht|ht
  · exact (hs t ht h).le
  have hz : f 0 = 0 := by simpa using hs 0 le_rfl h
  have h₁ := ha (t • h) ((-t) • h)
  rw [hs (-t) (by linarith),neg_smul,add_neg_cancel,hz] at h₁
  linarith

/-- A continuous supporting functional can be chosen separately at every nonzero direction. -/
theorem touch [CompleteSpace V] {f : V → ℝ} (hc : ConcaveOn ℝ univ f)
    (hs : ∀ a : ℝ, 0 ≤ a → ∀ x, f (a • x) = a * f x)
    {r : ℝ} (hb : ∀ x, |f x| ≤ ‖x‖ * r) {h : V} (hh : h ≠ 0) :
    ∃ q ∈ majorants f, f h = ⟪h,q⟫_ℝ := by
  let l : V →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton h (-f h) hh
  let u : l.domain := ⟨h,Submodule.mem_span_singleton_self h⟩
  have lu : l u = -f h := LinearPMap.mkSpanSingleton_apply ℝ ℝ hh _
  have ha := superadditive hc hs
  have hl (z : l.domain) : l z ≤ -f z := by
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (show z.val ∈ Submodule.span ℝ {h} from z.property)
    have he : t • u = z := Subtype.ext ht
    rw [← he]
    change l.toFun (t • u) ≤ -f (t • h)
    change l.toFun u = -f h at lu
    rw [map_smul,lu,smul_eq_mul]
    linarith [line_bound hs ha h t]
  obtain ⟨g,he,hg⟩ := exists_extension_of_le_sublinear l (fun x => -f x)
    (fun a hpos x => by rw [hs a hpos.le, mul_neg])
    (fun x y => by linarith [ha x y]) hl
  have bound (x : V) : g x ≤ r * ‖x‖ := by
    have hx := (abs_le.mp (hb x)).1
    linarith [hg x]
  let L := g.mkContinuous r (by
    intro x
    rw [Real.norm_eq_abs]
    have hn := bound (-x)
    rw [map_neg,norm_neg] at hn
    exact abs_le.mpr ⟨by linarith,bound x⟩)
  let q := (InnerProductSpace.toDual ℝ V).symm (-L)
  have eq (x : V) : ⟪x,q⟫_ℝ = -g x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨q,fun x => ?_,?_⟩
  · rw [eq]
    linarith [hg x]
  · have hval : g h = -f h := (he u).trans lu
    rw [eq,hval,neg_neg]

end MO349164
end

-- Representation
section
open Set
open scoped InnerProductSpace
namespace MO349164

variable {X : Type*} [MetricSpace X] {o v : X}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {i : V → X} {p : V}

theorem majorants_subset (hc : CAT X) (hk : Cone o) (hi : Isometry i) (ho : i 0 = o)
    (hp : Projects i v p) : majorants (F o i v) ⊆ cap (dist o v) p := by
  intro q hq
  refine ⟨?_,(F_proj hc hk hi ho hp).symm.trans_le (hq p)⟩
  rcases (norm_nonneg q).eq_or_lt with he|ht
  · rw [← he]
    exact dist_nonneg
  have h := hq (-q)
  rw [inner_neg_left,real_inner_self_eq_norm_sq] at h
  have hb := (abs_le.mp (F_abs_le hi ho v (-q))).1
  rw [norm_neg] at hb
  apply le_of_mul_le_mul_left _ ht
  nlinarith

theorem projection_body [FiniteDimensional ℝ V]
    (hc : CAT X) (hk : Cone o) (hi : Isometry i) (ho : i 0 = o) (hp : Projects i v p) :
    IsCompact (majorants (F o i v)) ∧ Convex ℝ (majorants (F o i v)) ∧
    p ∈ majorants (F o i v) ∧ majorants (F o i v) ⊆ cap (dist o v) p ∧
    ∀ h, IsLeast ((fun q => ⟪h,q⟫_ℝ) '' majorants (F o i v)) (F o i v h) := by
  have hs := majorants_subset hc hk hi ho hp
  have hmem : p ∈ majorants (F o i v) := F_le_proj hc hk hi ho hp
  refine ⟨(isCompact_closedBall (0:V) (dist o v)).of_isClosed_subset (closed_majorants _) ?_,
    convex_majorants _, hmem, hs, ?_⟩
  · intro q hq
    simpa [Metric.mem_closedBall] using (hs hq).1
  · intro h
    refine ⟨?_,?_⟩
    · by_cases hh : h = 0
      · subst h
        refine ⟨p,hmem,?_⟩
        have hz := F_abs_le hi ho v 0
        simpa using (show F o i v 0 = 0 by simpa using hz).symm
      · obtain ⟨q,hq,he⟩ := touch (F_concave hc hi ho v) (F_smul hc hk hi ho v)
          (F_abs_le hi ho v) hh
        exact ⟨q,hq,he.symm⟩
    · rintro _ ⟨q,hq,rfl⟩
      exact hq h

theorem cap_witness [FiniteDimensional ℝ V]
    (hc : CAT X) (hk : Cone o) (hi : Isometry i) (ho : i 0 = o) (hp : Projects i v p)
    (h : V) : ∃ q ∈ cap (dist o v) p, F o i v h = min ⟪h,p⟫_ℝ ⟪h,q⟫_ℝ := by
  obtain ⟨_,_,hm,hs,hmin⟩ := projection_body hc hk hi ho hp
  obtain ⟨q,hq,he⟩ := (hmin h).1
  change ⟪h,q⟫_ℝ = F o i v h at he
  exact ⟨q,hs hq,by rw [he,min_eq_right (hm h)]⟩

end MO349164
end

-- Range
section
open Set
open scoped InnerProductSpace
namespace MO349164
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem convex_cap (r : ℝ) (p : V) : Convex ℝ (cap r p) := by
  have hb : Convex ℝ {q : V | ‖q‖ ≤ r} := by
    simpa [Metric.closedBall] using convex_closedBall (0:V) r
  exact hb.inter (convex_halfSpace_ge (innerSL ℝ p).isLinear _)

/-- Every intermediate value is realized by a two-functional minimum. -/
theorem cap_interval {r : ℝ} {p h : V} (hr : ‖p‖ ≤ r) {lo t : ℝ}
    (hl : IsLeast ((fun q => ⟪h,q⟫_ℝ) '' cap r p) lo)
    (ht : lo ≤ t) (hp : t ≤ ⟪h,p⟫_ℝ) :
    ∃ q ∈ cap r p, min ⟪h,p⟫_ℝ ⟪h,q⟫_ℝ = t := by
  have hm : p ∈ cap r p := ⟨hr,by rw [real_inner_self_eq_norm_sq]⟩
  obtain ⟨q,hq,he⟩ := hl.1
  change ⟪h,q⟫_ℝ = lo at he
  have hc : ContinuousOn (fun z => ⟪h,z⟫_ℝ) (cap r p) :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨u,hu,hu'⟩ := (convex_cap r p).isPreconnected.intermediate_value hq hm hc
    (show t ∈ Icc ⟪h,q⟫_ℝ ⟪h,p⟫_ℝ from ⟨he.trans_le ht,hp⟩)
  change ⟪h,u⟫_ℝ = t at hu'
  exact ⟨u,hu,by rw [hu',min_eq_right hp]⟩

end MO349164
end

-- CapFormula
section
open Set
open scoped InnerProductSpace
namespace MO349164
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def sharpLower (r : ℝ) (p h : V) : ℝ :=
  if ‖p‖^2 * ‖h‖ ≤ -r * ⟪p,h⟫_ℝ then -r * ‖h‖ else
    ⟪p,h⟫_ℝ - Real.sqrt (r^2-‖p‖^2) * ‖h - (⟪p,h⟫_ℝ / ‖p‖^2) • p‖

private theorem cap_ball_case {r : ℝ} {p h : V} (hr : ‖p‖ ≤ r)
    (hb : ‖p‖^2 * ‖h‖ ≤ -r * ⟪p,h⟫_ℝ) :
    IsLeast ((fun q => ⟪h,q⟫_ℝ) '' cap r p) (-r * ‖h‖) := by
  have hr0 := (norm_nonneg p).trans hr
  constructor
  · by_cases hh : ‖h‖ = 0
    · refine ⟨p,⟨hr,by rw [real_inner_self_eq_norm_sq]⟩,?_⟩
      simp [norm_eq_zero.mp hh]
    have hp := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh)
    refine ⟨(-r / ‖h‖) • h,⟨?_,?_⟩,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg hr0,abs_of_pos hp,
        div_mul_cancel₀ _ hh]
    · rw [real_inner_smul_right,div_mul_eq_mul_div]
      exact (le_div_iff₀ hp).mpr hb
    · change ⟪h,(-r/‖h‖) • h⟫_ℝ = _
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp
  · rintro _ ⟨q,hq,rfl⟩
    have hm := (abs_le.mp (abs_real_inner_le_norm h q)).1
    nlinarith [mul_le_mul_of_nonneg_left hq.1 (norm_nonneg h)]

private theorem cap_tangent_case {r b L : ℝ} {p k : V} (hr : ‖p‖ ≤ r)
    (hk : ⟪p,k⟫_ℝ = 0) (hl : 0 ≤ L) (hl2 : L^2 = r^2-‖p‖^2)
    (hb : 0 ≤ b*L + ‖k‖) :
    IsLeast ((fun q => ⟪b • p+k,q⟫_ℝ) '' cap r p) (b*‖p‖^2-L*‖k‖) := by
  have hp : p ∈ cap r p := ⟨hr,by rw [real_inner_self_eq_norm_sq]⟩
  have hkp : ⟪k,p⟫_ℝ = 0 := (real_inner_comm _ _).trans hk
  have ep : ⟪b • p + k,p⟫_ℝ = b*‖p‖^2 := by
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hkp,add_zero]
  have hr0 := (norm_nonneg p).trans hr
  by_cases hL : L = 0
  · rw [hL,zero_mul,sub_zero]
    refine ⟨⟨p,hp,ep⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    have he : p=q := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have h := norm_sub_sq_real p q
      nlinarith [hq.2, pow_le_pow_left₀ (norm_nonneg q) hq.1 2]
    change _ ≤ ⟪b • p+k,q⟫_ℝ
    rw [← he,ep]
  have hLp := lt_of_le_of_ne hl (Ne.symm hL)
  by_cases hk0 : ‖k‖ = 0
  · rw [hk0,mul_zero,sub_zero]
    refine ⟨⟨p,hp,ep⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    change _ ≤ ⟪b • p+k,q⟫_ℝ
    rw [norm_eq_zero.mp hk0,add_zero,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left hq.2 (nonneg_of_mul_nonneg_left (by linarith : 0 ≤ b*L) hLp)
  let w := p - (L / ‖k‖) • k
  have hw : ‖w‖ = r := by
    have ht := norm_sub_sq_real p ((L / ‖k‖) • k)
    rw [real_inner_smul_right,hk,mul_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (div_nonneg hl (norm_nonneg _)),div_mul_cancel₀ _ hk0] at ht
    change ‖w‖^2 = _ at ht
    nlinarith [norm_nonneg w]
  have hpw : ⟪p,w⟫_ℝ = ‖p‖^2 := by
    unfold w
    rw [inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_smul_right,hk,mul_zero,sub_zero]
  have ew : ⟪b • p+k,w⟫_ℝ = b*‖p‖^2-L*‖k‖ := by
    rw [inner_add_left,real_inner_smul_left,hpw]
    unfold w
    rw [inner_sub_right,hkp,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
    ring
  refine ⟨⟨w,⟨hw.le,hpw.ge⟩,ew⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  change _ ≤ ⟪b • p+k,q⟫_ℝ
  rw [← ew]
  apply le_of_mul_le_mul_left _ hLp
  have eq : L • (b • p + k) = (b*L+‖k‖) • p - ‖k‖ • w := by
    unfold w
    rw [smul_sub,smul_smul ‖k‖,mul_div_cancel₀ _ hk0]
    module
  have hwq : ⟪w,q⟫_ℝ ≤ ⟪w,w⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq,hw,sq]
    exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hq.1
      (norm_nonneg w)).trans (by rw [hw]))
  rw [← real_inner_smul_left,← real_inner_smul_left,eq,inner_sub_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,hpw]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hq.2 hb)
    (mul_le_mul_of_nonneg_left hwq (norm_nonneg _))
theorem sharpLower_isLeast {r : ℝ} {p : V} (hr : ‖p‖ ≤ r) (h : V) :
    IsLeast ((fun q => ⟪h,q⟫_ℝ) '' cap r p) (sharpLower r p h) := by
  rw [sharpLower]
  split
  · exact cap_ball_case hr ‹_›
  rename_i hn
  have hn' := lt_of_not_ge hn
  have hp : 0 < ‖p‖^2 := by
    by_cases hz : p = 0
    · simp [hz] at hn'
    exact pow_pos (norm_pos_iff.mpr hz) _
  let b := ⟪p,h⟫_ℝ / ‖p‖^2
  let k := h - b • p
  let L := Real.sqrt (r^2-‖p‖^2)
  have he : b*‖p‖^2 = ⟪p,h⟫_ℝ := div_mul_cancel₀ _ hp.ne'
  have hk : ⟪p,k⟫_ℝ = 0 := by
    rw [show k = h - b • p from rfl,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,he,sub_self]
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L^2 = r^2 - ‖p‖^2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hr 2))
  have hb : 0 ≤ b*L + ‖k‖ := by
    by_cases hb' : 0 ≤ b
    · exact add_nonneg (mul_nonneg hb' hL) (norm_nonneg _)
    have hh : -r*b < ‖h‖ := by
      apply lt_of_mul_lt_mul_right _ hp.le
      rw [mul_comm ‖h‖]
      rw [← he] at hn'
      linarith
    have hsq : (-r*b)^2 < ‖h‖^2 :=
      pow_lt_pow_left₀ hh (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr ((norm_nonneg p).trans hr)) (not_le.mp hb').le) (by norm_num)
    have hnorm := norm_sub_sq_real h (b • p)
    rw [real_inner_smul_right,real_inner_comm p h,← he,norm_smul,Real.norm_eq_abs,mul_pow, sq_abs] at hnorm
    change ‖k‖^2 = _ at hnorm
    have hs : (b*L)^2 < ‖k‖^2 := by
      rw [mul_pow,hL2]
      linarith
    nlinarith [norm_nonneg k]
  have hmin := cap_tangent_case hr hk hL hL2 hb
  rw [show b • p + k = h by unfold k; abel,he] at hmin
  exact hmin
end MO349164
end

-- Tripod
section
open Set
noncomputable section
namespace MO349164

def tripodSet : Set (ℝ × ℝ) := {p | p.1 = p.2} ∪ ({p | 0 ≤ p.1} ∩ {p | p.2 = -p.1})

abbrev Tripod := ↥tripodSet

theorem tripod_closed : IsClosed tripodSet :=
  (isClosed_eq continuous_fst continuous_snd).union
    ((isClosed_le continuous_const continuous_fst).inter (isClosed_eq continuous_snd continuous_fst.neg))

instance tripodComplete : CompleteSpace Tripod := tripod_closed.isComplete.completeSpace_coe

def axis (s : ℝ) : Tripod := ⟨(s,s),Or.inl rfl⟩
def arm (s : ℝ) (hs : 0 ≤ s) : Tripod := ⟨(s,-s),Or.inr ⟨hs,rfl⟩⟩

theorem axis_dist (s t : ℝ) : dist (axis s) (axis t) = |s-t| := by
  simp [axis,Subtype.dist_eq,Prod.dist_eq,Real.dist_eq]

theorem arm_dist (s t : ℝ) (hs ht) : dist (arm s hs) (arm t ht) = |s-t| := by
  simp [arm,Subtype.dist_eq,Prod.dist_eq,Real.dist_eq]

theorem axis_arm (s t : ℝ) (ht) : dist (axis s) (arm t ht) = |s|+t := by
  simp only [axis,arm,Subtype.dist_eq,Prod.dist_eq,Real.dist_eq,sub_neg_eq_add]
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (add_nonneg h ht),max_eq_right]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [abs_of_nonpos h,abs_of_nonpos (show s-t ≤ 0 by linarith),max_eq_left]
    · ring
    · exact abs_le.mpr ⟨by linarith,by linarith⟩

private def ray (i : Fin 3) (r : ℝ) (hr : 0 ≤ r) : Tripod :=
  if i=0 then axis r else if i=1 then axis (-r) else arm r hr

private theorem ray_cases (x : Tripod) : ∃ i r hr, x = ray i r hr := by
  obtain ⟨⟨a,b⟩,h⟩ := x
  rcases h with h|⟨h,e⟩
  · change a=b at h
    subst b
    rcases le_total 0 a with ha|ha
    · exact ⟨0,a,ha,rfl⟩
    · exact ⟨1,-a,neg_nonneg.mpr ha,by simp [ray,axis]⟩
  · change b = -a at e
    subst b
    exact ⟨2,a,h,rfl⟩

private theorem ray_dist (i j : Fin 3) (r s : ℝ) (hr hs) :
    dist (ray i r hr) (ray j s hs) = if i=j then |r-s| else r+s := by
  have h₁ := add_nonneg hr hs
  have h₂ : -r-s = -(r+s) := by ring
  have h₃ : -r - -s = -(r-s) := by ring
  have h₄ (x : ℝ) : dist (arm r hr) (axis x) = |x|+r := by rw [dist_comm,axis_arm]
  fin_cases i <;> fin_cases j <;>
    simp [ray,axis_dist,arm_dist,axis_arm,h₄,h₂,h₃,abs_of_nonneg hr,abs_of_nonneg hs,
      abs_of_nonneg h₁,add_comm]
  · rw [abs_of_nonpos (by linarith)]
    ring
  · exact abs_sub_comm _ _

private def through (i j : Fin 3) (u : ℝ) : Tripod :=
  if h : 0 ≤ u then ray i u h else ray j (-u) (neg_nonneg.mpr (le_of_not_ge h))

private theorem through_pos (i j : Fin 3) (r : ℝ) (hr : 0 ≤ r) :
    through i j r = ray i r hr := dif_pos hr

private theorem through_neg (i j : Fin 3) (r : ℝ) (hr : 0 ≤ r) :
    through i j (-r) = ray j r hr := by
  apply dist_eq_zero.mp
  unfold through
  split <;> rw [ray_dist] <;> split <;> simp_all
  linarith

private theorem through_dist (i j : Fin 3) (h : i ≠ j) (k : Fin 3) (r : ℝ) (hr : 0 ≤ r)
    (u : ℝ) :
    dist (through i j u) (ray k r hr) =
      if i=k then |u-r| else if j=k then |u+r| else |u|+r := by
  unfold through
  split
  next hu =>
    rw [ray_dist,abs_of_nonneg hu,abs_of_nonneg (add_nonneg hu hr)]
    split_ifs <;> rfl
  next hu =>
    rw [ray_dist,abs_of_nonpos (le_of_not_ge hu),abs_of_nonpos (show u-r ≤ 0 by linarith),
      show -u-r = -(u+r) by ring,abs_neg]
    split_ifs <;> first | ring1 | grind

private theorem offset_cn (a b c d t : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (|(1-t)*a+t*b-c|+d)^2 ≤ (1-t)*(|a-c|+d)^2+t*(|b-c|+d)^2-t*(1-t)*|a-b|^2 := by
  have he : |(1-t)*a+t*b-c| ≤ (1-t)*|a-c|+t*|b-c| := by
    rw [show (1-t)*a+t*b-c = (1-t)*(a-c)+t*(b-c) by ring]
    simpa only [abs_mul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')] using
      abs_add_le ((1-t)*(a-c)) (t*(b-c))
  simp only [add_sq,sq_abs]
  linarith [mul_le_mul_of_nonneg_right he hd]

private theorem through_isometry (i j : Fin 3) (h : i ≠ j) (u v : ℝ) :
    dist (through i j u) (through i j v) = |u-v| := by
  rcases le_total 0 v with hv|hv
  · rw [through_pos i j v hv,through_dist i j h,if_pos rfl]
  · conv_lhs => rhs; rw [show v = -(-v) by ring,through_neg i j (-v) (neg_nonneg.mpr hv)]
    rw [through_dist i j h,if_neg h,if_pos rfl,sub_eq_add_neg]

private theorem common_line (x y : Tripod) :
    ∃ i j, i ≠ j ∧ ∃ a b, x = through i j a ∧ y = through i j b := by
  obtain ⟨i,r,hr,rfl⟩ := ray_cases x
  obtain ⟨j,s,hs,rfl⟩ := ray_cases y
  by_cases h : i=j
  · subst j
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨i,j,hj.symm,r,s,(through_pos _ _ _ hr).symm,(through_pos _ _ _ hs).symm⟩
  · exact ⟨i,j,h,r,-s,(through_pos _ _ _ hr).symm,(through_neg _ _ _ hs).symm⟩

theorem tripod_CAT : CAT Tripod := by
  intro x y t ht ht'
  obtain ⟨i,j,h,a,b,rfl,rfl⟩ := common_line x y
  refine ⟨through i j ((1-t)*a+t*b),fun w => ?_⟩
  obtain ⟨k,r,hr,rfl⟩ := ray_cases w
  rw [through_isometry i j h,through_dist i j h,through_dist i j h,through_dist i j h]
  split_ifs
  · simpa using offset_cn a b r 0 t le_rfl ht ht'
  · simpa using offset_cn a b (-r) 0 t le_rfl ht ht'
  · simpa using offset_cn a b 0 r t hr ht ht'

private theorem ray_radius (i : Fin 3) (r : ℝ) (hr : 0 ≤ r) :
    dist (axis 0) (ray i r hr) = r := by
  change dist (ray 0 0 le_rfl) _ = _
  rw [ray_dist]
  split <;> simp [abs_of_nonneg hr]

theorem tripod_cone : Cone (axis 0) := by
  intro x t ht
  obtain ⟨i,r,hr,rfl⟩ := ray_cases x
  refine ⟨ray i (t*r) (mul_nonneg ht hr),?_,?_,?_⟩
  · rw [ray_radius,ray_radius]
  · rw [ray_dist,if_pos rfl,ray_radius,← abs_sub_comm,show r-t*r = (1-t)*r by ring,
      abs_mul,abs_of_nonneg hr]
  · intro y
    obtain ⟨j,s,hs,rfl⟩ := ray_cases y
    simp only [bracket,ray_radius,ray_dist]
    split
    · simp only [sq_abs]
      ring
    · ring

end MO349164
end
end

-- ModelSpace
section
open Set
open scoped InnerProductSpace
noncomputable section
namespace MO349164

section Product
variable {X Y : Type*}

private theorem pair_fst (x : X) (y : Y) : (WithLp.toLp 2 (x,y)).fst = x := rfl
private theorem pair_snd (x : X) (y : Y) : (WithLp.toLp 2 (x,y)).snd = y := rfl

variable [MetricSpace X] [MetricSpace Y]

theorem product_sq (x y : WithLp 2 (X × Y)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  norm_num
  rw [← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]

theorem product_bracket (o x y : WithLp 2 (X × Y)) :
    bracket o x y = bracket o.fst x.fst y.fst + bracket o.snd x.snd y.snd := by
  simp only [bracket,product_sq]
  ring

theorem product_CAT (hx : CAT X) (hy : CAT Y) : CAT (WithLp 2 (X × Y)) := by
  intro x y t ht ht'
  obtain ⟨a,ha⟩ := hx x.fst y.fst t ht ht'
  obtain ⟨b,hb⟩ := hy x.snd y.snd t ht ht'
  refine ⟨WithLp.toLp 2 (a,b),fun w => ?_⟩
  simp only [product_sq,pair_fst,pair_snd]
  linarith [ha w.fst,hb w.snd]

theorem product_cone {o : X} {p : Y} (hx : Cone o) (hy : Cone p) :
    Cone (WithLp.toLp 2 (o,p)) := by
  intro x t ht
  obtain ⟨a,ha,he,hh⟩ := hx x.fst t ht
  obtain ⟨b,hb,hf,hk⟩ := hy x.snd t ht
  refine ⟨WithLp.toLp 2 (a,b),?_,?_,fun y => ?_⟩
  · apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).mp
    simp only [mul_pow,product_sq,pair_fst,pair_snd,ha,hb]
    ring
  · apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
    simp only [mul_pow,product_sq,pair_fst,pair_snd,he,hf]
    ring
  · simp only [product_bracket,pair_fst,pair_snd,hh,hk,mul_add]

end Product

section Euclidean
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem hilbert_bracket (x y : V) : bracket 0 x y = ⟪x,y⟫_ℝ := by
  rw [bracket,dist_zero_left,dist_zero_left,dist_eq_norm,norm_sub_sq_real]
  ring

theorem hilbert_CAT : CAT V := by
  intro x y t _ _
  refine ⟨(1-t) • x+t • y,fun w => le_of_eq ?_⟩
  simp only [dist_eq_norm,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm y x]
  ring

theorem hilbert_cone : Cone (0:V) := by
  intro x t ht
  refine ⟨t • x,?_,?_,fun y => ?_⟩
  · rw [dist_zero_left,dist_zero_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  · rw [dist_eq_norm,dist_zero_left,show t • x-x=(t-1) • x by module,norm_smul,
      Real.norm_eq_abs,abs_sub_comm]
  · rw [hilbert_bracket,hilbert_bracket,real_inner_smul_left]

end Euclidean

abbrev LiftSpace (V : Type*) := WithLp 2 (V × ℝ)
abbrev ModelSpace (V : Type*) := WithLp 2 (LiftSpace V × Tripod)

variable (V : Type*) [NormedAddCommGroup V]

def modelOrigin : ModelSpace V := WithLp.toLp 2 (0,axis 0)

theorem model_complete [CompleteSpace V] : CompleteSpace (ModelSpace V) := inferInstance

theorem model_separable [TopologicalSpace.SeparableSpace V] :
    TopologicalSpace.SeparableSpace (ModelSpace V) := inferInstance

variable [InnerProductSpace ℝ V]

theorem model_CAT : CAT (ModelSpace V) := product_CAT hilbert_CAT tripod_CAT

theorem model_cone : Cone (modelOrigin V) := product_cone hilbert_cone tripod_cone

end MO349164
end
end

-- Realize
section
open Set
open scoped InnerProductSpace
noncomputable section
namespace MO349164

section Split
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private def foldAxis (e x : W) : WithLp 2 (W × Tripod) :=
  WithLp.toLp 2 (x-⟪x,e⟫_ℝ • e,axis ⟪x,e⟫_ℝ)

private theorem fold_zero (e : W) : foldAxis e 0 = WithLp.toLp 2 (0,axis 0) := by
  simp [foldAxis]

private theorem fold_isometry (e : W) (he : e=0 ∨ ‖e‖=1) : Isometry (foldAxis e) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [product_sq]
  change dist (x-⟪x,e⟫_ℝ • e) (y-⟪y,e⟫_ℝ • e)^2 +
    dist (axis ⟪x,e⟫_ℝ) (axis ⟪y,e⟫_ℝ)^2 = _
  rw [axis_dist,sq_abs,dist_eq_norm,dist_eq_norm,← inner_sub_left,
    show x-⟪x,e⟫_ℝ • e-(y-⟪y,e⟫_ℝ • e) = (x-y)-⟪x-y,e⟫_ℝ • e by rw [inner_sub_left]; module]
  rcases he with rfl|he
  · simp
  · rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,he,Real.norm_eq_abs,mul_one,sq_abs]
    ring

private theorem arm_bracket (x t : ℝ) (ht) : bracket (axis 0) (axis x) (arm t ht) = -|x| * t := by
  rw [bracket,axis_dist,axis_arm,axis_arm,abs_zero,zero_sub,abs_neg]
  ring

private theorem split_model (P Q : W) (he : ‖P‖=‖Q‖) :
    ∃ (v : WithLp 2 (W × Tripod)) (i : W → WithLp 2 (W × Tripod)), Isometry i ∧
      i 0 = WithLp.toLp 2 (0,axis 0) ∧ dist (i 0) v = ‖P‖ ∧
      ∀ x, bracket (i 0) (i x) v = min ⟪x,P⟫_ℝ ⟪x,Q⟫_ℝ := by
  let a := (1/2:ℝ) • (P+Q)
  let d := (1/2:ℝ) • (P-Q)
  let t := ‖d‖
  let e := t⁻¹ • d
  have ht : 0 ≤ t := norm_nonneg _
  have hd : t • e = d := by
    by_cases h : d=0
    · simp [e,h]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) d
  have hu : e=0 ∨ ‖e‖=1 := by
    by_cases h : d=0
    · left
      simp [e,h]
    · right
      rw [show e=t⁻¹ • d from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  have hor : ⟪d,a⟫_ℝ = 0 := by
    simp only [d,a,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_add_right,
      real_inner_self_eq_norm_sq,real_inner_comm Q P,he]
    ring
  have ho : ⟪e,a⟫_ℝ = 0 := by simp only [e,real_inner_smul_left,hor,mul_zero]
  have hp : P=a+d := by unfold a d; module
  have hq : Q=a-d := by unfold a d; module
  refine ⟨WithLp.toLp 2 (a,arm t ht),foldAxis e,fold_isometry e hu,fold_zero e,?_,fun x => ?_⟩
  · apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
    rw [fold_zero,product_sq]
    change dist (0:W) a ^ 2 + dist (axis 0) (arm t ht)^2 = _
    rw [dist_zero_left,axis_arm,abs_zero,zero_add,hp,norm_add_sq_real,real_inner_comm d a,hor]
    dsimp only [t]
    ring
  · rw [fold_zero,product_bracket]
    change bracket (0:W) (x-⟪x,e⟫_ℝ • e) a + bracket (axis 0) (axis ⟪x,e⟫_ℝ) (arm t ht) = _
    rw [hilbert_bracket,inner_sub_left,real_inner_smul_left,ho,arm_bracket,hp,hq,inner_add_right,
      inner_sub_right,← hd,show ⟪x,t • e⟫_ℝ = t*⟪x,e⟫_ℝ by rw [real_inner_smul_right]]
    rcases le_total 0 ⟪x,e⟫_ℝ with h|h
    · rw [abs_of_nonneg h,min_eq_right (by nlinarith [mul_nonneg ht h])]
      ring
    · rw [abs_of_nonpos h,min_eq_left (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht h])]
      ring

end Split
section Realization
variable {V : Type*} [NormedAddCommGroup V]

private def basePoint (x : V) : LiftSpace V := WithLp.toLp 2 (x,0)

private def raised (r : ℝ) (x : V) : LiftSpace V :=
  WithLp.toLp 2 (x,Real.sqrt (r^2-‖x‖^2))

private theorem base_isometry : Isometry (basePoint (V:=V)) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [product_sq]
  change dist x y ^ 2 + dist (0:ℝ) 0 ^ 2 = _
  simp

private theorem raised_norm {r : ℝ} {x : V} (h : ‖x‖ ≤ r) : ‖raised r x‖ = r := by
  have hr := (norm_nonneg x).trans h
  apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖^2+‖Real.sqrt (r^2-‖x‖^2)‖^2 = _
  rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by nlinarith [norm_nonneg x])]
  ring

variable [InnerProductSpace ℝ V]

private theorem raised_inner (x y : V) (r : ℝ) : ⟪basePoint x,raised r y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  change ⟪x,y⟫_ℝ + ⟪(0:ℝ),_⟫_ℝ = _
  simp

private theorem minimum_projects {X : Type*} [MetricSpace X] {o v : X} {i : V → X}
    (hi : Isometry i) (ho : i 0=o) {p q : V} (hq : ‖p‖^2 ≤ ⟪p,q⟫_ℝ)
    (he : ∀ h, F o i v h = min ⟪h,p⟫_ℝ ⟪h,q⟫_ℝ) : Projects i v p := by
  intro h
  have hdist (x : V) : dist v (i x)^2 = ‖x‖^2 + dist o v^2-2*F o i v x := by
    unfold F bracket
    rw [show dist o (i x)=‖x‖ by rw [← ho,hi.dist_eq,dist_zero_left],dist_comm v]
    ring
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [hdist,hdist,he,he,real_inner_self_eq_norm_sq,min_eq_left hq]
  have hh := sq_nonneg ‖h-p‖
  rw [norm_sub_sq_real] at hh
  linarith [min_le_left ⟪h,p⟫_ℝ ⟪h,q⟫_ℝ]

theorem model_realizes {r : ℝ} {p q : V} (hp : ‖p‖ ≤ r) (hq : q ∈ cap r p) :
    ∃ (v : ModelSpace V) (i : V → ModelSpace V), Isometry i ∧ i 0 = modelOrigin V ∧
      dist (modelOrigin V) v = r ∧ Projects i v p ∧
      ∀ h, F (modelOrigin V) i v h = min ⟪h,p⟫_ℝ ⟪h,q⟫_ℝ := by
  obtain ⟨v,j,hj,hj0,hv,hf⟩ := split_model (raised r p) (raised r q)
    ((raised_norm hp).trans (raised_norm hq.1).symm)
  let i := j ∘ basePoint
  have hi : Isometry i := hj.comp base_isometry
  have ho : i 0 = modelOrigin V := hj0
  have hF : ∀ h, F (modelOrigin V) i v h = min ⟪h,p⟫_ℝ ⟪h,q⟫_ℝ := by
    intro h
    change bracket (WithLp.toLp 2 (0,axis 0)) (j (basePoint h)) v = _
    rw [← hj0,hf,raised_inner,raised_inner]
  rw [hj0,raised_norm hp] at hv
  exact ⟨v,i,hi,ho,hv,minimum_projects hi ho hq.2 hF,hF⟩

end Realization
end MO349164
end
end

-- Sharp
section
open Set
open scoped InnerProductSpace
namespace MO349164
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem sharp_bounds [FiniteDimensional ℝ V] {X : Type*} [MetricSpace X]
    {o v : X} {i : V → X} {p : V}
    (hc : CAT X) (hk : Cone o) (hi : Isometry i) (ho : i 0 = o)
    (hp : Projects i v p) (h : V) :
    sharpLower (dist o v) p h ≤ F o i v h ∧ F o i v h ≤ ⟪h,p⟫_ℝ := by
  obtain ⟨_,_,hm,hs,hmin⟩ := projection_body hc hk hi ho hp
  obtain ⟨q,hq,he⟩ := (hmin h).1
  exact ⟨(sharpLower_isLeast (hs hm).1 h).2 ⟨q,hs hq,he⟩,hm h⟩

theorem realize_value {r : ℝ} {p h : V} (hr : ‖p‖ ≤ r) {t : ℝ}
    (hl : sharpLower r p h ≤ t) (hu : t ≤ ⟪h,p⟫_ℝ) :
    ∃ (v : ModelSpace V) (i : V → ModelSpace V), Isometry i ∧ i 0 = modelOrigin V ∧
      dist (modelOrigin V) v = r ∧ Projects i v p ∧ F (modelOrigin V) i v h = t := by
  obtain ⟨q,hq,he⟩ := cap_interval hr (sharpLower_isLeast hr h) hl hu
  obtain ⟨v,i,hi,ho,hv,hp,hf⟩ := model_realizes hr hq
  exact ⟨v,i,hi,ho,hv,hp,(hf h).trans he⟩

end MO349164
end

-- Radial
section
open Set Filter Topology
noncomputable section
namespace MO349164
variable {X : Type*} [MetricSpace X] {o : X}

private theorem br_swap (x y : X) : bracket o x y = bracket o y x := by
  rw [bracket,bracket,dist_comm x y,add_comm (dist o x ^ 2)]

private theorem br_sep {x y : X} (h : ∀ z, bracket o x z = bracket o y z) : x = y := by
  have a := h x
  have b := h y
  simp only [bracket,dist_self,dist_comm y x] at a b
  exact dist_eq_zero.mp (by nlinarith)

def radial (hk : Cone o) (t : ℝ) (x : X) : X :=
  if h : 0 ≤ t then (hk x t h).choose else o

theorem radial_spec (hk : Cone o) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    dist o (radial hk t x) = t * dist o x ∧
    dist (radial hk t x) x = |1-t| * dist o x ∧
    ∀ y, bracket o (radial hk t x) y = t * bracket o x y := by
  rw [radial,dif_pos ht]
  exact (hk x t ht).choose_spec

theorem radial_zero (hk : Cone o) (x : X) : radial hk 0 x = o :=
  (dist_eq_zero.mp (by simpa using (radial_spec hk le_rfl x).1 : dist o (radial hk 0 x) = 0)).symm

theorem radial_one (hk : Cone o) (x : X) : radial hk 1 x = x :=
  dist_eq_zero.mp (by simpa using (radial_spec hk zero_le_one x).2.1)

theorem radial_comp (hk : Cone o) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    radial hk s (radial hk t x) = radial hk (s*t) x := by
  apply br_sep (o := o)
  intro y
  rw [(radial_spec hk hs _).2.2,(radial_spec hk ht _).2.2,
    (radial_spec hk (mul_nonneg hs ht) _).2.2,mul_assoc]

private theorem radial_sq (hk : Cone o) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : X) :
    dist (radial hk s x) (radial hk t y)^2 =
      (s*dist o x)^2+(t*dist o y)^2-2*s*t*bracket o x y := by
  have h := (radial_spec hk hs x).2.2 (radial hk t y)
  rw [br_swap x, (radial_spec hk ht y).2.2,br_swap y x] at h
  unfold bracket at h ⊢
  rw [(radial_spec hk hs x).1,(radial_spec hk ht y).1] at h
  linarith

theorem radial_path (hk : Cone o) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    dist (radial hk s x) (radial hk t x) = |s-t| * dist o x := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [radial_sq hk hs ht,bracket,dist_self,mul_pow (abs _),sq_abs]
  ring

theorem radial_scale (hk : Cone o) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    dist (radial hk t x) (radial hk t y) = t * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [radial_sq hk ht ht,bracket]
  ring

/-- A representative of a geodesic germ at the vertex, including zero speed. -/
structure TipPath (o : X) where
  γ : ℝ → X
  T : ℝ
  c : ℝ
  pos : 0 < T
  start : γ 0 = o
  path : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (γ s) (γ t) = |s-t| * c

def TipPath.velocity (a : TipPath o) (hk : Cone o) : X := radial hk a.T⁻¹ (a.γ a.T)

def rayPath (hk : Cone o) (x : X) : TipPath o where
  γ t := radial hk t x
  T := 1
  c := dist o x
  pos := one_pos
  start := radial_zero hk x
  path _ hs _ ht := radial_path hk hs.1 ht.1 x

theorem ray_velocity (hk : Cone o) (x : X) : (rayPath hk x).velocity hk = x := by
  simp [TipPath.velocity,rayPath,radial_one]

theorem TipPath.radial_eq (a : TipPath o) (hc : CAT X) (hk : Cone o)
    {t : ℝ} (ht : t ∈ Icc 0 a.T) : a.γ t = radial hk t (a.velocity hk) := by
  have hp := a.pos
  have hs : 0 ≤ t * a.T⁻¹ := mul_nonneg ht.1 (inv_nonneg.mpr hp.le)
  have hs' : t * a.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hp).mpr ht.2
  have hz : (0:ℝ) ∈ Icc 0 a.T := ⟨le_rfl,hp.le⟩
  have hT : a.T ∈ Icc 0 a.T := ⟨hp.le,le_rfl⟩
  have he : dist o (a.γ a.T) = a.T * a.c := by
    simpa only [a.start,zero_sub,abs_neg,abs_of_pos hp] using a.path 0 hz a.T hT
  have hx : dist o (a.γ t) = (t * a.T⁻¹)*dist o (a.γ a.T) := by
    have h := a.path 0 hz t ht
    rw [a.start,zero_sub,abs_neg,abs_of_nonneg ht.1] at h
    rw [he,h]
    field_simp
  have hy : dist (a.γ a.T) (a.γ t) = (1-t*a.T⁻¹)*dist o (a.γ a.T) := by
    rw [a.path a.T hT t ht,abs_of_nonneg (sub_nonneg.mpr ht.2),he]
    field_simp
  rw [velocity,radial_comp hk ht.1 (inv_nonneg.mpr hp.le)]
  have h := cn_at hc hs hs' hx hy (radial hk (t*a.T⁻¹) (a.γ a.T))
  rw [(radial_spec hk hs _).1,dist_comm (a.γ a.T),
    (radial_spec hk hs _).2.1,abs_of_nonneg (sub_nonneg.mpr hs')] at h
  exact dist_eq_zero.mp (by nlinarith)

theorem germ_distance (hc : CAT X) (hk : Cone o) (a b : TipPath o) :
    Tendsto (fun t => dist (a.γ t) (b.γ t) / t) (𝓝[>] (0:ℝ))
      (𝓝 (dist (a.velocity hk) (b.velocity hk))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds a.pos), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds b.pos)] with t ht ha hb
  change 0 < t at ht
  rw [a.radial_eq hc hk ⟨ht.le,le_of_lt ha⟩,b.radial_eq hc hk ⟨ht.le,le_of_lt hb⟩,
    radial_scale hk ht.le,mul_div_cancel_left₀ _ ht.ne']
theorem germ_zero_iff (hc : CAT X) (hk : Cone o) (a b : TipPath o) :
    Tendsto (fun t => dist (a.γ t) (b.γ t) / t) (𝓝[>] (0:ℝ)) (𝓝 0) ↔
      a.velocity hk = b.velocity hk := by
  refine ⟨fun h => dist_eq_zero.mp (tendsto_nhds_unique (germ_distance hc hk a b) h),fun h => ?_⟩
  simpa only [h,dist_self] using germ_distance hc hk a b

theorem germ_surjective (hk : Cone o) : Function.Surjective (fun a : TipPath o => a.velocity hk) :=
  fun x => ⟨rayPath hk x,ray_velocity hk x⟩

end MO349164
end
end

-- GermIso
section
open Filter Topology
noncomputable section
namespace MO349164
variable {X : Type*} [MetricSpace X] {o : X}

def germSetoid (hc : CAT X) (hk : Cone o) : Setoid (TipPath o) where
  r a b := Tendsto (fun t => dist (a.γ t) (b.γ t) / t) (𝓝[>] (0:ℝ)) (𝓝 0)
  iseqv := by
    simp only [germ_zero_iff hc hk]
    exact ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩

def TipGerms (hc : CAT X) (hk : Cone o) := Quotient (germSetoid hc hk)

def germClass (hc : CAT X) (hk : Cone o) (a : TipPath o) : TipGerms hc hk :=
  Quotient.mk (germSetoid hc hk) a

def germEquiv (hc : CAT X) (hk : Cone o) : TipGerms hc hk ≃ X where
  toFun := Quotient.lift (fun a : TipPath o => a.velocity hk)
    (fun a b h => (germ_zero_iff hc hk a b).mp h)
  invFun x := germClass hc hk (rayPath hk x)
  left_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      exact (germ_zero_iff hc hk _ a).mpr (ray_velocity hk _)
  right_inv := ray_velocity hk

instance tipGermsMetric (hc : CAT X) (hk : Cone o) : MetricSpace (TipGerms hc hk) :=
  MetricSpace.induced (germEquiv hc hk) (germEquiv hc hk).injective inferInstance

/-- The induced distance is precisely the defining first-order distance on tangent germs. -/
theorem germClass_distance (hc : CAT X) (hk : Cone o) (a b : TipPath o) :
    Tendsto (fun t => dist (a.γ t) (b.γ t) / t) (𝓝[>] (0:ℝ))
      (𝓝 (dist (germClass hc hk a) (germClass hc hk b))) :=
  germ_distance hc hk a b

def tipIsometry (hc : CAT X) (hk : Cone o) : TipGerms hc hk ≃ᵢ X :=
  ⟨germEquiv hc hk, MetricSpace.isometry_induced _ (germEquiv hc hk).injective⟩

/-- For a complete cone this germ space already is complete. -/
instance tipGermsComplete [CompleteSpace X] (hc : CAT X) (hk : Cone o) :
    CompleteSpace (TipGerms hc hk) := (tipIsometry hc hk).completeSpace

end MO349164
end
end

-- Entry
section
open MO349164
open scoped InnerProductSpace

/-- The full range for the Euclidean plane in the original question. -/
theorem MO349164.plane_range (r : ℝ) (p h : EuclideanSpace ℝ (Fin 2)) (hr : ‖p‖ ≤ r)
    (t : ℝ) :
    (sharpLower r p h ≤ t ∧ t ≤ ⟪h,p⟫_ℝ) ↔
    ∃ (X : Type) (_ : MetricSpace X), CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧
      CAT X ∧ ∃ (o v : X) (i : EuclideanSpace ℝ (Fin 2) → X), Cone o ∧ Isometry i ∧
        i 0 = o ∧ dist o v = r ∧ Projects i v p ∧ F o i v h = t := by
  constructor
  · rintro ⟨hl,hu⟩
    obtain ⟨v,i,hi,ho,hv,hp,he⟩ := realize_value (h := h) hr hl hu
    exact ⟨ModelSpace _, inferInstance, model_complete _, model_separable _, model_CAT _,
      modelOrigin _, v, i, model_cone _, hi, ho, hv, hp, he⟩
  · rintro ⟨X,_,_,_,hc,o,v,i,hk,hi,ho,rfl,hp,rfl⟩
    exact sharp_bounds hc hk hi ho hp h

theorem OMA.solution : type_of% @OMA.S_mo_349164.main := by
  intro V _ _ _
  constructor
  · intro X _ o v i p hc hk hi ho hp
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := projection_body (o := o) (v := v) (i := i) (p := p) hc hk hi ho hp
    exact ⟨h₁,h₂,h₃,h₄,h₅,sharp_bounds (o := o) (v := v) (i := i) (p := p) hc hk hi ho hp⟩
  · intro r p h t hr hl hu
    obtain ⟨v,i,hi,ho,hv,hp,he⟩ := realize_value (h := h) hr hl hu
    exact ⟨ModelSpace V, inferInstance, model_complete V, model_separable V, model_CAT V,
      modelOrigin V, v, i, model_cone V, hi, ho, hv, hp, he⟩
end

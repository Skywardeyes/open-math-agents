import OMAStatements.S_mo_243098
import Mathlib

/-!
# A fixed smooth planar domain on which two-ball cover inclusion codes nonhalting

Source: https://mathoverflow.net/q/243098
Credit: @Skywardeyes with OpenAI Codex.
Castillo, Papini and Simões, arXiv:1307.4385, Theorem 1, for the thickness
constant and the concentrating-indicator argument for Lebesgue spaces.
-/

section
open Metric Set
namespace MO243098

private theorem slope_nonneg {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ a*t+b) : 0 ≤ a := by
  by_contra! ha
  let t := (|b|+1)/(-a)
  have ht : 0 ≤ t := div_nonneg (by positivity) (neg_nonneg.mpr ha.le)
  have hid : t * (-a) = |b|+1 := div_mul_cancel₀ _ (by linarith)
  have := h t ht
  linarith [le_abs_self b]

/-- Separation of a planar convex set from the strictly upper quadrant. -/
theorem quadrant_certificate {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (hz : 0 ∈ S)
    {u v : ℝ} (hd : Disjoint ((Ioi u) ×ˢ (Ioi v)) S) :
    ∃ l ∈ Icc (0:ℝ) 1, ∀ q ∈ S, l*q.1+(1-l)*q.2 ≤ l*u+(1-l)*v := by
  obtain ⟨f,c,hq,hs⟩ := geometric_hahn_banach_open
    ((convex_Ioi u).prod (convex_Ioi v)) (isOpen_Ioi.prod isOpen_Ioi) hS hd
  let g := -f
  let a := g (1,0)
  let b := g (0,1)
  have ev (q : ℝ × ℝ) : g q = a*q.1+b*q.2 := calc
    g q = g (q.1 • (1,0) + q.2 • (0,1)) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add,map_smul,map_smul]; change q.1*a+q.2*b=_; ring
  have hclosure : closure ((Ioi u) ×ˢ (Ioi v)) ⊆ {q | -c ≤ g q} := by
    apply closure_minimal _ (isClosed_le continuous_const g.continuous)
    intro q h
    exact neg_le_neg (hq q h).le
  rw [closure_prod_eq,closure_Ioi,closure_Ioi] at hclosure
  have lower (x y : ℝ) (hx : u ≤ x) (hy : v ≤ y) : -c ≤ a*x+b*y := by
    have h : -c ≤ g (x,y) := hclosure (show (x,y) ∈ Ici u ×ˢ Ici v from ⟨hx,hy⟩)
    rwa [ev] at h
  have ha : 0 ≤ a := by
    apply slope_nonneg (b:=a*u+b*v+c)
    intro t ht
    linarith only [lower (u+t) v (by linarith) le_rfl]
  have hb : 0 ≤ b := by
    apply slope_nonneg (b:=a*u+b*v+c)
    intro t ht
    linarith only [lower u (v+t) le_rfl (by linarith)]
  have hsum : 0 < a+b := by
    by_contra! hn
    have a0 : a=0 := by linarith
    have b0 : b=0 := by linarith
    have hlt := hq (u+1,v+1) (show (u+1,v+1) ∈ Ioi u ×ˢ Ioi v from ⟨by simp,by simp⟩)
    have hc := hs 0 hz
    have hgf : g (u+1,v+1)=0 := by simp [ev,a0,b0]
    change -f (u+1,v+1) = 0 at hgf
    simp only [map_zero] at hc
    linarith
  have heq : 1-a/(a+b)=b/(a+b) := by field_simp; ring
  refine ⟨a/(a+b),⟨div_nonneg ha hsum.le,(div_le_one hsum).mpr (by linarith)⟩,?_⟩
  intro q h
  have hle : g q ≤ -c := neg_le_neg (hs q h)
  rw [ev] at hle
  have he := hle.trans (lower u v le_rfl le_rfl)
  rw [heq]
  field_simp [hsum.ne']
  linarith

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem opnorm_scaled {e d : ℝ} (he : 0<e) (f : X →L[ℝ] ℝ)
    (h : ∀ z : X, ‖z‖ ≤ e → f z ≤ d) : e*‖f‖ ≤ d := by
  have hd : 0 ≤ d := by simpa using h 0 (by simp [he.le])
  have hnorm : ‖f‖ ≤ d/e := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hd he.le)
    intro x hx
    rw [Real.norm_eq_abs,abs_le]
    have h1 := h (e • x) (by simp [norm_smul,hx,abs_of_pos he])
    have h2 := h (e • (-x)) (by simp [norm_smul,hx,abs_of_pos he])
    simp only [map_smul,smul_eq_mul,map_neg] at h1 h2
    constructor
    · rw [neg_le,le_div_iff₀ he]
      linarith
    · rw [le_div_iff₀ he]
      linarith
  exact (mul_comm e ‖f‖) ▸ (le_div_iff₀ he).mp hnorm

/-- A disjunction of two linear bounds on a closed ball is equivalent to one weighted bound. -/
theorem two_linear_bounds_iff {e : ℝ} (he : 0<e) (f g : X →L[ℝ] ℝ) (u v : ℝ) :
    (∀ z : X, ‖z‖ ≤ e → f z ≤ u ∨ g z ≤ v) ↔
    ∃ l ∈ Icc (0:ℝ) 1, e*‖l • f+(1-l) • g‖ ≤ l*u+(1-l)*v := by
  let F := f.prod g
  constructor
  · intro h
    have hc : Convex ℝ (F '' closedBall 0 e) := (convex_closedBall (0:X) e).linear_image F.toLinearMap
    have hz : (0 : ℝ×ℝ) ∈ F '' closedBall 0 e :=
      ⟨0,mem_closedBall_self he.le,map_zero F⟩
    have hd : Disjoint (Ioi u ×ˢ Ioi v) (F '' closedBall 0 e) := by
      rw [disjoint_left]
      rintro _ hq ⟨z,hz,rfl⟩
      rcases h z (by simpa [mem_closedBall,dist_zero_right] using hz) with h1|h2
      · exact hq.1.not_ge h1
      · exact hq.2.not_ge h2
    obtain ⟨l,hl,hcert⟩ := quadrant_certificate hc hz hd
    refine ⟨l,hl,opnorm_scaled he _ (fun z hz => ?_)⟩
    exact hcert (F z) ⟨z,by simpa [mem_closedBall,dist_zero_right] using hz,rfl⟩
  · rintro ⟨l,hl,hh⟩ z hz
    by_contra! h
    let L := l • f+(1-l) • g
    have h1 : L z ≤ e*‖L‖ := calc
      L z ≤ |L z| := le_abs_self _
      _ ≤ ‖L‖*‖z‖ := L.le_opNorm z
      _ ≤ e*‖L‖ := by rw [mul_comm e]; gcongr
    have h2 : l*(f z)+(1-l)*(g z) ≤ l*u+(1-l)*v := h1.trans hh
    have hh1 := mul_nonneg hl.1 (sub_nonneg.mpr h.1.le)
    have hh2 := mul_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr h.2.le)
    by_cases h0 : l=0
    · simp [h0] at h2
      linarith [h.2]
    · nlinarith [mul_pos (lt_of_le_of_ne hl.1 (Ne.symm h0)) (sub_pos.mpr h.1)]

/-- A pointwise dual certificate for the interior of a union of two closed balls. -/
theorem mem_interior_two_balls_iff_dual (x c₁ c₂ : X) (r₁ r₂ : ℝ) :
    x ∈ interior (closedBall c₁ r₁ ∪ closedBall c₂ r₂) ↔
    ∃ e : ℝ, 0<e ∧ ∀ f g : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ‖g‖ ≤ 1 →
      ∃ l ∈ Icc (0:ℝ) 1, e*‖l • f+(1-l) • g‖ ≤
        l*(r₁-f (x-c₁))+(1-l)*(r₂-g (x-c₂)) := by
  rw [mem_interior_iff_mem_nhds,nhds_basis_closedBall.mem_iff]
  constructor
  · rintro ⟨e,he,hcover⟩
    refine ⟨e,he,fun f g hf hg => (two_linear_bounds_iff he f g _ _).mp ?_⟩
    intro z hz
    have hmem := hcover (show x+z∈closedBall x e by simpa [mem_closedBall,dist_eq_norm] using hz)
    have eval (f : X →L[ℝ] ℝ) (hf : ‖f‖≤1) (c : X) :
        f (x-c)+f z ≤ ‖(x+z)-c‖ := calc
      f (x-c)+f z = f ((x+z)-c) := by rw [←map_add]; congr 1; abel
      _ ≤ |f ((x+z)-c)| := le_abs_self _
      _ ≤ ‖f‖*‖(x+z)-c‖ := f.le_opNorm _
      _ ≤ ‖(x+z)-c‖ := by simpa using mul_le_mul_of_nonneg_right hf (norm_nonneg ((x+z)-c))
    rcases hmem with h1|h2
    · left
      have hr : ‖(x+z)-c₁‖≤r₁ := by simpa [mem_closedBall,dist_eq_norm] using h1
      linarith [eval f hf c₁]
    · right
      have hr : ‖(x+z)-c₂‖≤r₂ := by simpa [mem_closedBall,dist_eq_norm] using h2
      linarith [eval g hg c₂]
  · rintro ⟨e,he,hcert⟩
    refine ⟨e,he,?_⟩
    intro y hy
    have hz : ‖y-x‖ ≤ e := by simpa [mem_closedBall,dist_eq_norm] using hy
    obtain ⟨f,hf,hfe⟩ := exists_dual_vector'' ℝ (y-c₁)
    obtain ⟨g,hg,hge⟩ := exists_dual_vector'' ℝ (y-c₂)
    change f (y-c₁)=‖y-c₁‖ at hfe
    change g (y-c₂)=‖y-c₂‖ at hge
    have h := (two_linear_bounds_iff he f g _ _).mpr (hcert f g hf hg) (y-x) hz
    have eqv (f : X →L[ℝ] ℝ) (c : X) : f (y-x)+f (x-c)=f (y-c) := by
      rw [←map_add]; congr 1; abel
    rcases h with h|h
    · left
      rw [mem_closedBall,dist_eq_norm,←hfe,←eqv]
      linarith
    · right
      rw [mem_closedBall,dist_eq_norm,←hge,←eqv]
      linarith

/-- The local clearance may depend on the point of the target ball. -/
theorem closedBall_subset_interior_two_balls_iff_dual (c c₁ c₂ : X) (r r₁ r₂ : ℝ) :
    closedBall c r ⊆ interior (closedBall c₁ r₁ ∪ closedBall c₂ r₂) ↔
    ∀ x ∈ closedBall c r, ∃ e : ℝ, 0<e ∧ ∀ f g : X →L[ℝ] ℝ, ‖f‖ ≤ 1 → ‖g‖ ≤ 1 →
      ∃ l ∈ Icc (0:ℝ) 1, e*‖l • f+(1-l) • g‖ ≤
        l*(r₁-f (x-c₁))+(1-l)*(r₂-g (x-c₂)) :=
  forall_congr' fun x => forall_congr' fun _ => mem_interior_two_balls_iff_dual x c₁ c₂ r₁ r₂

end MO243098
end

section
namespace MO243098

private theorem square_half (x p : ℝ) : (x^2)^(p/2) = |x|^p := by
  rw [← sq_abs x, ← Real.rpow_natCast (|x|) 2,
    ← Real.rpow_mul (abs_nonneg x)]
  congr 1
  ring

/-- The scalar average is strictly below the sum when both entries are nonzero. -/
theorem scalar_lt (u v : ℝ) {p : ℝ} (h1 : 1<p) (h2 : p<2) (hu : u≠0) (hv : v≠0) :
    (|u+v|^p+|u-v|^p)/2 < |u|^p+|v|^p := by
  have h0 : 0<p/2 := by linarith
  have hlt : p/2<1 := by linarith
  have hne : (u+v)^2 ≠ (u-v)^2 := by
    intro h
    exact mul_ne_zero hu hv (by nlinarith)
  have hj := (Real.strictConcaveOn_rpow h0 hlt).2
    (show (u+v)^2 ∈ Set.Ici (0:ℝ) from sq_nonneg (u+v))
    (show (u-v)^2 ∈ Set.Ici (0:ℝ) from sq_nonneg (u-v)) hne
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hj
  have mid : (1/2:ℝ)*(u+v)^2+(1/2)*(u-v)^2=u^2+v^2 := by ring
  rw [mid,square_half,square_half] at hj
  have hs := Real.rpow_add_le_add_rpow (sq_nonneg u) (sq_nonneg v) h0.le hlt.le
  rw [square_half,square_half] at hs
  linarith

theorem scalar_le (u v : ℝ) {p : ℝ} (h1 : 1<p) (h2 : p<2) :
    (|u+v|^p+|u-v|^p)/2 ≤ |u|^p+|v|^p := by
  by_cases hu : u=0
  · subst u
    simp [Real.zero_rpow (ne_of_gt (by linarith : 0<p))]
  by_cases hv : v=0
  · subst v
    simp [Real.zero_rpow (ne_of_gt (by linarith : 0<p))]
  exact (scalar_lt u v h1 h2 hu hv).le

end MO243098
end

section
open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
namespace MO243098

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
theorem mass_integrable (hp : 0 < p.toReal) (x : Lp ℝ p μ) :
    Integrable (fun w => |x w|^p.toReal) μ :=
  (Lp.memLp x).integrable_norm_rpow (ENNReal.toReal_pos_iff.mp hp).1.ne' (ENNReal.toReal_pos_iff.mp hp).2.ne

omit [Fact (1 ≤ p)] in
theorem norm_rpow_eq_mass (hp : 0 < p.toReal) (x : Lp ℝ p μ) :
    ‖x‖^p.toReal = ∫ w, |x w|^p.toReal ∂μ := by
  have hn : 0 ≤ ∫ w, |x w|^p.toReal ∂μ := integral_nonneg (fun _ => by positivity)
  obtain ⟨h0,ht⟩ := ENNReal.toReal_pos_iff.mp hp
  rw [Lp.norm_def,MemLp.eLpNorm_eq_integral_rpow_norm h0.ne' ht.ne (Lp.memLp x)]
  simp only [Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _),← Real.rpow_mul hn,inv_mul_cancel₀ hp.ne',Real.rpow_one]

theorem norm_rpow_add_disjoint (hp : 0 < p.toReal) (x y : Lp ℝ p μ)
    (hd : ∀ᵐ w ∂μ, x w=0 ∨ y w=0) :
    ‖x+y‖^p.toReal = ‖x‖^p.toReal + ‖y‖^p.toReal := by
  simp_rw [norm_rpow_eq_mass hp]
  rw [← integral_add (mass_integrable hp x) (mass_integrable hp y)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add x y,hd] with w he hh
  change (x+y) w = x w+y w at he
  change |(x+y) w|^p.toReal = |x w|^p.toReal+|y w|^p.toReal
  rw [he]
  rcases hh with hh|hh <;> simp [hh,Real.zero_rpow hp.ne']

theorem lp_strict_average (hp : 0 < p.toReal) (x b : Lp ℝ p μ) (hx : x≠0)
    (hb : ∀ᵐ w ∂μ, b w≠0)
    (hle : ∀ u v : ℝ, (|u+v|^p.toReal+|u-v|^p.toReal)/2 ≤ |u|^p.toReal+|v|^p.toReal)
    (hlt : ∀ u v : ℝ, u≠0 → v≠0 → (|u+v|^p.toReal+|u-v|^p.toReal)/2 <
      |u|^p.toReal+|v|^p.toReal) :
    (‖x+b‖^p.toReal+‖x-b‖^p.toReal)/2 < ‖x‖^p.toReal+‖b‖^p.toReal := by
  let f (w : Ω) := (|(x+b) w|^p.toReal+|(x-b) w|^p.toReal)/2
  let g (w : Ω) := |x w|^p.toReal+|b w|^p.toReal
  have hf : Integrable f μ := ((mass_integrable hp (x+b)).add (mass_integrable hp (x-b))).div_const _
  have hg : Integrable g μ := (mass_integrable hp x).add (mass_integrable hp b)
  have hh : f ≤ᵐ[μ] g := by
    filter_upwards [Lp.coeFn_add x b,Lp.coeFn_sub x b] with w ha hs
    change (|(x+b) w|^p.toReal+|(x-b) w|^p.toReal)/2 ≤ |x w|^p.toReal+|b w|^p.toReal
    rw [ha,hs]
    exact hle _ _
  have hh' : ¬ f =ᵐ[μ] g := by
    intro he
    apply hx
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [he,hb,Lp.coeFn_add x b,Lp.coeFn_sub x b] with w hh hb' ha hs
    change x w=0
    by_contra hn
    have hh' := hlt (x w) (b w) hn hb'
    change (|(x+b) w|^p.toReal+|(x-b) w|^p.toReal)/2 = |x w|^p.toReal+|b w|^p.toReal at hh
    rw [ha,hs] at hh
    exact hh'.ne hh
  have hstrict := (integral_mono_ae hf hg hh).lt_of_ne (fun he =>
    hh' ((integral_eq_iff_of_ae_le hf hg hh).mp he))
  simpa only [f,g,integral_div,integral_add (mass_integrable hp (x+b)) (mass_integrable hp (x-b)),
    integral_add (mass_integrable hp x) (mass_integrable hp b),← norm_rpow_eq_mass hp] using hstrict

theorem ball_cover_from_average (hp : 0 < p.toReal) {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (b : Lp ℝ p μ) (h : r^p.toReal+‖b‖^p.toReal ≤ R^p.toReal)
    (hs : ∀ x : Lp ℝ p μ, x≠0 →
      (‖x+b‖^p.toReal+‖x-b‖^p.toReal)/2 < ‖x‖^p.toReal+‖b‖^p.toReal) :
    closedBall (0 : Lp ℝ p μ) r ⊆ interior (closedBall b R ∪ closedBall (-b) R) := by
  have hi : ball b R ∪ ball (-b) R ⊆ interior (closedBall b R ∪ closedBall (-b) R) :=
    interior_maximal (union_subset_union ball_subset_closedBall ball_subset_closedBall)
      (isOpen_ball.union isOpen_ball)
  intro x hx
  apply hi
  have hx' : ‖x‖≤r := by simpa [mem_closedBall,dist_eq_norm] using hx
  have hrep (y : Lp ℝ p μ) (hy : ‖y‖^p.toReal < R^p.toReal) : ‖y‖<R := by
    contrapose! hy
    exact Real.rpow_le_rpow hR hy hp.le
  by_cases he : x=0
  · subst x
    have hb : ‖b‖^p.toReal<R^p.toReal := by linarith [Real.rpow_pos_of_pos hr p.toReal]
    exact Or.inl (by simpa [mem_ball,dist_eq_norm] using hrep b hb)
  · have hh := hs x he
    have hu := Real.rpow_le_rpow (norm_nonneg x) hx' hp.le
    by_cases hl : ‖x-b‖^p.toReal<R^p.toReal
    · exact Or.inl (by simpa only [mem_ball,dist_eq_norm] using hrep (x-b) hl)
    · have hr' := hrep (x+b) (by linarith)
      exact Or.inr (by simpa only [mem_ball,dist_eq_norm,sub_neg_eq_add] using hr')

end MO243098
end

section
open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
namespace MO243098

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable def cutLp (b : Lp ℝ p μ) {s : Set Ω} (hs : MeasurableSet s) : Lp ℝ p μ :=
  ((Lp.memLp b).indicator hs).toLp _

omit [Fact (1 ≤ p)] in
theorem cutLp_ae (b : Lp ℝ p μ) {s : Set Ω} (hs : MeasurableSet s) :
    ⇑(cutLp b hs) =ᵐ[μ] s.indicator b := MemLp.coeFn_toLp _

omit [Fact (1 ≤ p)] in
theorem cutLp_mass (hp : 0 < p.toReal) (b : Lp ℝ p μ) {s : Set Ω} (hs : MeasurableSet s) :
    ‖cutLp b hs‖^p.toReal = ∫ w in s, |b w|^p.toReal ∂μ := by
  rw [norm_rpow_eq_mass hp,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [cutLp_ae b hs] with w hw
  rw [hw]
  by_cases h : w∈s <;> simp [h,Real.zero_rpow hp.ne']

omit [Fact (1 ≤ p)] in
theorem cutLp_norm_tendsto (hp : 0 < p.toReal) (b : Lp ℝ p μ)
    {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i)) (hs : Tendsto (μ ∘ E) atTop (𝓝 0)) :
    Tendsto (fun i => ‖cutLp b (hE i)‖) atTop (𝓝 0) := by
  have h0 : Tendsto (fun i => ‖cutLp b (hE i)‖^p.toReal) atTop (𝓝 0) := by
    simp only [cutLp_mass hp]
    exact (mass_integrable hp b).tendsto_setIntegral_nhds_zero hs
  have he (i : ℕ) : (‖cutLp b (hE i)‖^p.toReal)^p.toReal⁻¹ = ‖cutLp b (hE i)‖ :=
    Real.rpow_rpow_inv (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) hp.ne'
  simpa only [he,Real.zero_rpow (inv_ne_zero hp.ne')]
    using h0.rpow_const (p:=p.toReal⁻¹) (.inr (inv_nonneg.mpr hp.le))

noncomputable def normalizedSpike (p : ℝ≥0∞) (r : ℝ) {s : Set Ω} (hs : MeasurableSet s)
    (hf : μ s ≠ ∞) : Lp ℝ p μ :=
  indicatorConstLp p hs hf (r/(μ.real s^(1/p.toReal)))

omit [Fact (1 ≤ p)] in
theorem normalizedSpike_norm (hp : 0 < p.toReal) {r : ℝ} (hr : 0≤r)
    {s : Set Ω} (hs : MeasurableSet s) (hf : μ s≠∞) (hpos : μ s≠0) :
    ‖normalizedSpike p r hs hf‖=r := by
  have hm : 0 < μ.real s := ENNReal.toReal_pos hpos hf
  have hd : 0 < μ.real s^(1/p.toReal) := Real.rpow_pos_of_pos hm _
  rw [normalizedSpike,norm_indicatorConstLp (ENNReal.toReal_pos_iff.mp hp).1.ne'
    (ENNReal.toReal_pos_iff.mp hp).2.ne,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr hd.le)]
  exact div_mul_cancel₀ _ hd.ne'

private theorem localized_mass (hp : 0 < p.toReal) (x b : Lp ℝ p μ) {s : Set Ω}
    (hs : MeasurableSet s) (hx : ∀ᵐ w ∂μ, w∉s → x w=0) :
    ‖x+b‖^p.toReal = ‖x+cutLp b hs‖^p.toReal + ‖b‖^p.toReal-‖cutLp b hs‖^p.toReal := by
  let c := cutLp b hs
  have hc := cutLp_ae b hs
  have hsep : ∀ᵐ w ∂μ, c w=0 ∨ (b-c) w=0 := by
    filter_upwards [hc,Lp.coeFn_sub b c] with w hw hd
    change c w=s.indicator b w at hw
    change (b-c) w=b w-c w at hd
    by_cases hi : w∈s
    · exact Or.inr (by rw [hd,hw,indicator_of_mem hi,sub_self])
    · exact Or.inl (by rw [hw,indicator_of_notMem hi])
  have hsep' : ∀ᵐ w ∂μ, (x+c) w=0 ∨ (b-c) w=0 := by
    filter_upwards [hc,hx,Lp.coeFn_sub b c,Lp.coeFn_add x c] with w hw hh hd he
    change c w=s.indicator b w at hw
    change (b-c) w=b w-c w at hd
    change (x+c) w=x w+c w at he
    by_cases hi : w∈s
    · exact Or.inr (by rw [hd,hw,indicator_of_mem hi,sub_self])
    · exact Or.inl (by rw [he,hh hi,hw,indicator_of_notMem hi,zero_add])
  have ha := norm_rpow_add_disjoint hp c (b-c) hsep
  have hb := norm_rpow_add_disjoint hp (x+c) (b-c) hsep'
  rw [show c+(b-c)=b by abel] at ha
  rw [show x+c+(b-c)=x+b by abel] at hb
  change _ = ‖x+c‖^p.toReal+‖b‖^p.toReal-‖c‖^p.toReal
  linarith

theorem spike_add_tendsto (hp : 0 < p.toReal) {r : ℝ} (hr : 0≤r) (b : Lp ℝ p μ)
    {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i)) (hpos : ∀ i, μ (E i)≠0)
    (hf : ∀ i, μ (E i)≠∞) (hs : Tendsto (μ ∘ E) atTop (𝓝 0)) :
    Tendsto (fun i => ‖normalizedSpike p r (hE i) (hf i)+b‖^p.toReal)
      atTop (𝓝 (r^p.toReal+‖b‖^p.toReal)) := by
  let x (i : ℕ) := normalizedSpike p r (hE i) (hf i)
  let c (i : ℕ) := cutLp b (hE i)
  have hx (i) : ‖x i‖=r := normalizedSpike_norm hp hr _ _ (hpos i)
  have hc : Tendsto (fun i => ‖c i‖) atTop (𝓝 0) := cutLp_norm_tendsto hp b hE hs
  have hl : Tendsto (fun i => r-‖c i‖) atTop (𝓝 r) := by simpa using (tendsto_const_nhds (x:=r)).sub hc
  have hu : Tendsto (fun i => r+‖c i‖) atTop (𝓝 r) := by simpa using (tendsto_const_nhds (x:=r)).add hc
  have ht : Tendsto (fun i => ‖x i+c i‖) atTop (𝓝 r) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    · intro i
      have he := norm_add_le (x i+c i) (-c i)
      rw [add_neg_cancel_right,norm_neg,hx] at he
      linarith
    · intro i; simpa only [hx] using norm_add_le (x i) (c i)
  have hm (i) : ‖x i+b‖^p.toReal = ‖x i+c i‖^p.toReal+‖b‖^p.toReal-‖c i‖^p.toReal :=
    localized_mass hp _ _ (hE i) indicatorConstLp_coeFn_notMem
  have hz : Tendsto (fun i => ‖c i‖^p.toReal) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using hc.rpow_const (p:=p.toReal) (.inr hp.le)
  change Tendsto (fun i => ‖x i+b‖^p.toReal) _ _
  simp_rw [hm]
  simpa only [sub_zero] using ((ht.rpow_const (p:=p.toReal) (.inr hp.le)).add_const
    (‖b‖^p.toReal)).sub hz

theorem symmetric_two_balls_iff (h1 : 1 < p.toReal) (h2 : p.toReal < 2) {r R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (b : Lp ℝ p μ) (hb : ∀ᵐ w ∂μ, b w≠0)
    {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i)) (hpos : ∀ i, μ (E i)≠0)
    (hf : ∀ i, μ (E i)≠∞) (hs : Tendsto (μ ∘ E) atTop (𝓝 0)) :
    closedBall (0 : Lp ℝ p μ) r ⊆ interior (closedBall b R ∪ closedBall (-b) R) ↔
      r^p.toReal+‖b‖^p.toReal ≤ R^p.toReal := by
  have hp : 0 < p.toReal := by linarith
  constructor
  · intro hcover
    by_contra! h
    let x (i : ℕ) := normalizedSpike p r (hE i) (hf i)
    have hp₁ := (spike_add_tendsto hp hr.le b hE hpos hf hs).eventually (lt_mem_nhds h)
    have h' : R^p.toReal < r^p.toReal+‖-b‖^p.toReal := by simpa using h
    have hp₂ := (spike_add_tendsto hp hr.le (-b) hE hpos hf hs).eventually (lt_mem_nhds h')
    obtain ⟨i,h₁,h₂⟩ := (hp₁.and hp₂).exists
    have hmem : x i ∈ closedBall (0:Lp ℝ p μ) r := by
      simp only [mem_closedBall,dist_zero_right,x,normalizedSpike_norm hp hr.le _ _ (hpos i),le_refl]
    rcases interior_subset (hcover hmem) with hleft|hright
    · have hh : ‖x i-b‖≤R := by simpa only [mem_closedBall,dist_eq_norm] using hleft
      exact h₂.not_ge (by simpa only [← sub_eq_add_neg] using Real.rpow_le_rpow (norm_nonneg _) hh hp.le)
    · have hh : ‖x i+b‖≤R := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hright
      exact h₁.not_ge (Real.rpow_le_rpow (norm_nonneg _) hh hp.le)
  · intro h
    apply ball_cover_from_average hp hr hR b h
    intro x hx
    exact lp_strict_average hp x b hx hb (fun u v => scalar_le u v h1 h2)
      (fun u v hu hv => scalar_lt u v h1 h2 hu hv)

end MO243098
end

section
open MeasureTheory Filter Metric Set Bornology
open scoped ENNReal Topology
namespace MO243098



noncomputable def planeExponent : ℝ≥0∞ := 3/2

theorem planeExponent_real : planeExponent.toReal=3/2 := by
  norm_num [planeExponent,ENNReal.toReal_div]

instance : Fact (1 ≤ planeExponent) := ⟨by
  apply le_of_not_gt
  intro h
  have hh := ENNReal.toReal_mono (b:=1) (by simp) h.le
  rw [planeExponent_real,ENNReal.toReal_one] at hh
  linarith⟩

theorem shrinking_planar_sets {D : Set Plane} (ho : IsOpen D) (hn : D.Nonempty)
    (hd : IsBounded D) :
    ∃ E : ℕ → Set Plane, (∀ n, MeasurableSet (E n)) ∧
      (∀ n, (volume.restrict D) (E n)≠0) ∧ (∀ n, (volume.restrict D) (E n)≠∞) ∧
      Tendsto ((volume.restrict D) ∘ E) atTop (𝓝 0) := by
  obtain ⟨z,hz⟩ := hn
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (hd.measure_lt_top (μ:=volume)).ne
  let E (n : ℕ) := ball z (1/((n:ℝ)+1))
  have hopen (n) : IsOpen (E n) := isOpen_ball
  have hp (n) : z∈E n := mem_ball_self (by positivity)
  have hpos (n) : 0 < (volume.restrict D) (E n) := by
    rw [Measure.restrict_apply (hopen n).measurableSet]
    exact ((hopen n).inter ho).measure_pos _ ⟨z,hp n,hz⟩
  have hanti : Antitone E := by
    intro i j hij
    apply ball_subset_ball
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  have hall : (⋂ n, E n) = {z} := by
    ext w
    rw [mem_iInter,mem_singleton_iff]
    constructor
    · intro hw
      by_contra he
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (dist_pos.mpr he)
      exact hn.not_ge (mem_ball.mp (hw n)).le
    · rintro rfl n
      exact hp n
  refine ⟨E,fun n => (hopen n).measurableSet,fun n => (hpos n).ne',
    fun n => (measure_lt_top _ _).ne,?_⟩
  have h := tendsto_measure_iInter_atTop (μ:=volume.restrict D)
    (fun n => (hopen n).measurableSet.nullMeasurableSet) hanti ⟨0,(measure_lt_top _ _).ne⟩
  simpa only [hall,measure_singleton] using h

theorem planar_memLp {D : Set Plane} (ho : IsOpen D) (hd : IsBounded D) {b : Plane → ℝ}
    (hb : Continuous b) (p : ℝ≥0∞) : MemLp b p (volume.restrict D) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (hd.measure_lt_top (μ:=volume)).ne
  obtain ⟨C,h⟩ := hd.isCompact_closure.exists_bound_of_continuousOn hb.continuousOn
  exact MemLp.of_bound hb.aestronglyMeasurable C (ae_restrict_of_forall_mem ho.measurableSet
    fun x hx => h x (subset_closure hx))

noncomputable def planarCenter {D : Set Plane} (ho : IsOpen D) (hd : IsBounded D)
    {b : Plane → ℝ} (hb : Continuous b) : Lp ℝ planeExponent (volume.restrict D) :=
  (planar_memLp ho hd hb planeExponent).toLp b

theorem planar_two_balls_iff_of_memLp {D : Set Plane} (ho : IsOpen D) (hn : D.Nonempty)
    (hd : IsBounded D) {b : Plane → ℝ} (hb : MemLp b planeExponent (volume.restrict D))
    (hpos : ∀ᵐ z ∂volume.restrict D, b z ≠ 0) :
    closedBall (0 : Lp ℝ planeExponent (volume.restrict D)) 1 ⊆
      interior (closedBall (hb.toLp b) 2 ∪ closedBall (-hb.toLp b) 2) ↔
      1+(∫ z in D, |b z|^(3/2:ℝ)) ≤ (2:ℝ)^(3/2:ℝ) := by
  let b' := hb.toLp b
  have he : ⇑b' =ᵐ[volume.restrict D] b := MemLp.coeFn_toLp _
  have hgood : ∀ᵐ z ∂volume.restrict D, b' z≠0 := by
    filter_upwards [he,hpos] with z hz hne
    exact hz ▸ hne
  have h1 : 1 < planeExponent.toReal := by rw [planeExponent_real]; norm_num
  have h2 : planeExponent.toReal < 2 := by rw [planeExponent_real]; norm_num
  obtain ⟨E,hE,hnE,hfE,htE⟩ := shrinking_planar_sets ho hn hd
  have h := symmetric_two_balls_iff h1 h2 (r:=1) (R:=2) (by norm_num) (by norm_num)
    b' hgood hE hnE hfE htE
  rw [norm_rpow_eq_mass (by linarith : 0 < planeExponent.toReal),planeExponent_real] at h
  have hmass : (∫ z in D, |b' z|^(3/2:ℝ)) = ∫ z in D, |b z|^(3/2:ℝ) :=
    integral_congr_ae (he.mono fun z hz => congrArg (fun a : ℝ => |a|^(3/2:ℝ)) hz)
  simpa only [hmass,Real.one_rpow] using h

theorem planar_two_balls_iff {D : Set Plane} (ho : IsOpen D) (hn : D.Nonempty)
    (hd : IsBounded D) {b : Plane → ℝ} (hb : Continuous b) (hpos : ∀ z∈D, 0 < b z) :
    closedBall (0 : Lp ℝ planeExponent (volume.restrict D)) 1 ⊆
      interior (closedBall (planarCenter ho hd hb) 2 ∪ closedBall (-planarCenter ho hd hb) 2) ↔
      1+(∫ z in D, |b z|^(3/2:ℝ)) ≤ (2:ℝ)^(3/2:ℝ) :=
  planar_two_balls_iff_of_memLp ho hn hd (planar_memLp ho hd hb _)
    (ae_restrict_of_forall_mem ho.measurableSet fun z hz => (hpos z hz).ne')

end MO243098
end

section
open MeasureTheory Set
open scoped ENNReal
namespace MO243098

/-- A planar region with centered vertical sections of total length `w x`. -/
def verticalDomain (w : ℝ → ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun x => -(w x / 2)) (fun x => w x / 2) univ

theorem verticalDomain_open {w : ℝ → ℝ} (hw : Continuous w) : IsOpen (verticalDomain w) := by
  have h₁ := isOpen_lt (hw.comp continuous_fst |>.div_const 2 |>.neg) (continuous_snd (X := ℝ) (Y := ℝ))
  have h₂ := isOpen_lt (continuous_snd (X := ℝ) (Y := ℝ)) ((hw.comp continuous_fst).div_const 2)
  simpa [verticalDomain, regionBetween, Set.Ioo] using (show IsOpen {z : ℝ × ℝ | -(w z.1 / 2) < z.2 ∧ z.2 < w z.1 / 2} from h₁.inter h₂)

/-- Marginal planar Lebesgue measure has the section width as its density. -/
theorem map_fst_verticalDomain {w : ℝ → ℝ} (hw : Measurable w) :
    Measure.map Prod.fst (volume.restrict (verticalDomain w)) =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (w x)) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
    withDensity_apply _ hs]
  have heq : Prod.fst ⁻¹' s ∩ verticalDomain w =
      regionBetween (fun x => -(w x / 2)) (fun x => w x / 2) s := by
    ext p
    simp [verticalDomain, regionBetween]
  rw [heq]
  change ((volume : Measure ℝ).prod volume) _ = _
  have ht := volume_regionBetween_eq_lintegral' (μ := (volume : Measure ℝ))
    (f := fun x => -(w x / 2)) (g := fun x => w x / 2) (hw.div_const 2).neg (hw.div_const 2) hs
  rw [ht]
  congr 1
  funext x
  congr 1
  change w x / 2 - -(w x / 2) = w x
  ring

/-- Fubini for every real moment of a function of the first coordinate. -/
theorem integral_verticalDomain {w f : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hf : Measurable f) :
    ∫ z in verticalDomain w, f z.1 = ∫ x, w x * f x := by
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    map_fst_verticalDomain hw,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (by simp)]
  simp [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]



noncomputable section
open scoped ContDiff
open Metric

/-- Smoothly cap the horizontal coordinate beyond the plateau where data are encoded. -/
def diskCutoff (x : ℝ) : ℝ := Real.smoothTransition ((9-4*x^2)/5)

theorem diskCutoff_smooth : ContDiff ℝ ∞ diskCutoff := by
  unfold diskCutoff
  apply Real.smoothTransition.contDiff.comp
  fun_prop

def cappedX (x : ℝ) : ℝ := diskCutoff x * x

theorem abs_cappedX_lt (x : ℝ) : |cappedX x| < 2 := by
  by_cases hx : |x| < 3/2
  · rw [cappedX,diskCutoff,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one ((9-4*x^2)/5))) (abs_nonneg x)]
  · have hz : diskCutoff x = 0 := Real.smoothTransition.zero_of_nonpos (by
      have h := le_of_not_gt hx
      nlinarith [sq_abs x, mul_nonneg (by linarith : 0≤|x|-3/2) (by positivity : 0≤|x|+3/2)])
    simp [cappedX,hz]

theorem cappedX_plateau {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cappedX x = x := by
  have h : diskCutoff x = 1 := Real.smoothTransition.one_of_one_le (by
    have h := mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith [hx.1])
    nlinarith)
  simp [cappedX,h]

def scaleFactor (k : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (k / 2) * (1 + g x) / Real.sqrt (4 - cappedX x ^ 2)

theorem capRadicand_pos (x : ℝ) : 0 < 4 - cappedX x ^ 2 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (abs_cappedX_lt x)
  nlinarith [mul_pos (show 0 < 2 - cappedX x by linarith) (show 0 < 2 + cappedX x by linarith)]

theorem scaleFactor_pos {k : ℝ} (hk : 0 < k) {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (x : ℝ) : 0 < scaleFactor k g x :=
  div_pos (mul_pos (by positivity) (by linarith [hg x])) (Real.sqrt_pos.2 (capRadicand_pos x))

theorem scaleFactor_contDiff (k : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (scaleFactor k g) := by
  have hc : ContDiff ℝ ∞ cappedX := diskCutoff_smooth.mul contDiff_id
  apply ContDiff.div (contDiff_const.mul (contDiff_const.add hg))
    ((contDiff_const.sub (hc.pow 2)).sqrt (fun x => (capRadicand_pos x).ne'))
  exact fun x => (Real.sqrt_pos.2 (capRadicand_pos x)).ne'

def diskWidth (k : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * scaleFactor k g x * Real.sqrt (4-x^2)

theorem diskWidth_on {k : ℝ} {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    diskWidth k g x = k * (1 + g x) := by
  have h := (Real.sqrt_pos.2 (capRadicand_pos x)).ne'
  rw [cappedX_plateau hx] at h
  simp only [diskWidth,scaleFactor,cappedX_plateau hx]
  field_simp



theorem rescaledDisk {k : ℝ} (hk : 0 < k) {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) :
    verticalDomain (diskWidth k g) =
       (fun z : ℝ × ℝ => (z.1,scaleFactor k g z.1 * z.2)) '' radiusTwoDisk := by
  ext ⟨x,y⟩
  have hs := scaleFactor_pos hk hg x
  let a := scaleFactor k g x
  have ha : 0 < a := hs
  change (x ∈ (univ : Set ℝ) ∧ y ∈ Ioo (-(2*a*Real.sqrt (4-x^2)/2)) (2*a*Real.sqrt (4-x^2)/2)) ↔ _
  constructor
  · rintro ⟨-,hy₁,hy₂⟩
    refine ⟨(x,y/a),?_,?_⟩
    · change x^2 + (y/a)^2 < 4
      have hab : |y/a| < Real.sqrt (4-x^2) := by
        rw [abs_lt]
        exact ⟨(lt_div_iff₀ ha).2 (by linarith), (div_lt_iff₀ ha).2 (by linarith)⟩
      have hn : 0 < 4-x^2 := Real.sqrt_pos.mp (lt_of_le_of_lt (abs_nonneg _) hab)
      have hp := sq_lt_sq' (abs_lt.mp hab).1 (abs_lt.mp hab).2
      nlinarith [Real.sq_sqrt hn.le]
    · change (x,a*(y/a))=(x,y)
      congr 1
      field_simp
  · rintro ⟨⟨u,v⟩,hv,he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    change u^2+v^2 < 4 at hv
    have hr : 0 ≤ 4-u^2 := by nlinarith [sq_nonneg v]
    have hv' : |v| < Real.sqrt (4-u^2) := by
      apply (Real.lt_sqrt (abs_nonneg _)).2
      rw [sq_abs]; linarith
    obtain ⟨hl,hh⟩ := abs_lt.mp hv'
    refine ⟨mem_univ _,?_,?_⟩ <;> dsimp [a]
    · nlinarith [mul_lt_mul_of_pos_left hl (scaleFactor_pos hk hg u)]
    · nlinarith [mul_lt_mul_of_pos_left hh (scaleFactor_pos hk hg u)]

theorem diskWidth_scale (s k : ℝ) (g : ℝ → ℝ) :
    (fun x => s * diskWidth k g x) = diskWidth (s*k) g := by
  funext x
  unfold diskWidth scaleFactor
  ring

theorem diskWidth_nonneg {k : ℝ} (hk : 0 < k) {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (x : ℝ) :
    0 ≤ diskWidth k g x := by
  unfold diskWidth
  exact mul_nonneg (mul_nonneg (by norm_num) (scaleFactor_pos hk hg x).le) (Real.sqrt_nonneg _)

theorem diskWidth_eq_zero (k : ℝ) (g : ℝ → ℝ) {x : ℝ} (h : 2 ≤ |x|) :
    diskWidth k g x = 0 := by
  have hn : 4-x^2 ≤ 0 := by nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |x|+2 by positivity)]
  simp [diskWidth, Real.sqrt_eq_zero_of_nonpos hn]

theorem diskWidth_continuous (k : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Continuous (diskWidth k g) :=
  (continuous_const.mul (scaleFactor_contDiff k hg).continuous).mul
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))

theorem diskDomain_open (k : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    IsOpen (verticalDomain (diskWidth k g)) := verticalDomain_open (diskWidth_continuous k hg)

/-- An explicit smooth invertible ambient coordinate change from a standard round disk. -/
def DomainSmoothWitness (U : Set (ℝ × ℝ)) : Prop :=
  ∃ F G : (ℝ × ℝ) → (ℝ × ℝ), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
    Function.LeftInverse G F ∧ Function.RightInverse G F ∧ U = F '' radiusTwoDisk

theorem diskDomain_smooth {k : ℝ} (hk : 0 < k) {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hsm : ContDiff ℝ ∞ g) :
    DomainSmoothWitness (verticalDomain (diskWidth k g)) := by
  let a := scaleFactor k g
  have ha : ∀ x, a x ≠ 0 := fun x => (scaleFactor_pos hk hg x).ne'
  have hs : ContDiff ℝ ∞ a := scaleFactor_contDiff k hsm
  refine ⟨fun z => (z.1,a z.1*z.2),fun z => (z.1,z.2/a z.1),
    contDiff_fst.prodMk ((hs.comp contDiff_fst).mul contDiff_snd),
    contDiff_fst.prodMk (contDiff_snd.div (hs.comp contDiff_fst) (fun z => ha z.1)),?_,?_,
    rescaledDisk hk hg⟩
  · rintro ⟨x,y⟩
    change (x,a x*y/a x)=(x,y)
    congr 1
    field_simp [ha x]
  · rintro ⟨x,y⟩
    change (x,a x*(y/a x))=(x,y)
    congr 1
    field_simp [ha x]

theorem diskDomain_bounded {k : ℝ} (hk : 0 < k) {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hsm : ContDiff ℝ ∞ g) :
    Bornology.IsBounded (verticalDomain (diskWidth k g)) := by
  obtain ⟨F,G,hF,-,-,-,he⟩ := diskDomain_smooth hk hg hsm
  rw [he]
  let K := Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  apply (hc.image hF.continuous).isBounded.subset
  apply image_mono
  rintro ⟨x,y⟩ h
  change x^2+y^2 < 4 at h
  change (-2 ≤ x ∧ x ≤ 2) ∧ (-2 ≤ y ∧ y ≤ 2)
  constructor <;> constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

theorem radiusTwoDisk_connected : IsConnected radiusTwoDisk := by
  have hs : StarConvex ℝ (0 : ℝ × ℝ) radiusTwoDisk := by
    rintro ⟨x,y⟩ hp a b ha hb hab
    change x^2+y^2<4 at hp
    simp only [smul_zero, zero_add]
    change (b*x)^2 + (b*y)^2<4
    have hbb : b^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-b by linarith) (show 0 ≤ 1+b by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbb) (show 0 ≤ x^2+y^2 by positivity)]
  have hn : (0 : ℝ × ℝ) ∈ radiusTwoDisk := by norm_num [radiusTwoDisk]
  exact (hs.isPathConnected hn).isConnected

theorem diskDomain_connected {k : ℝ} (hk : 0 < k) {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hsm : ContDiff ℝ ∞ g) :
    IsConnected (verticalDomain (diskWidth k g)) := by
  obtain ⟨F,G,hF,-,-,-,he⟩ := diskDomain_smooth hk hg hsm
  rw [he]
  exact radiusTwoDisk_connected.image _ hF.continuous.continuousOn

end
end MO243098
end

section
open MeasureTheory Set

noncomputable section
namespace MO243098

/-- A three-branch continuous rational piecewise affine map when the width is rational. -/
def fold (w x : ℝ) : ℝ :=
  x + 2 * max (x-3*w) 0 - 6 * max (x-4*w) 0 +
      6 * max (x-5*w) 0 - 2 * max (x-6*w) 0

theorem continuous_fold (w : ℝ) : Continuous (fold w) := by unfold fold; fun_prop

theorem fold_left {w x : ℝ} (hw : 0≤w) (hx : x≤3*w) : fold w x = x := by
  unfold fold
  repeat' first | rw [max_eq_right (by linarith)]
  ring

theorem fold_first {w x : ℝ} (hw : 0≤w) (h1 : 3*w≤x) (h2 : x≤4*w) :
    fold w x = 3*x + (-6*w) := by
  unfold fold
  rw [max_eq_left (show 0≤x-3*w by linarith)]
  repeat' first | rw [max_eq_right (by linarith)]
  ring

theorem fold_middle {w x : ℝ} (hw : 0≤w) (h1 : 4*w≤x) (h2 : x≤5*w) :
    fold w x = (-3)*x + 18*w := by
  unfold fold
  rw [max_eq_left (show 0≤x-3*w by linarith), max_eq_left (show 0≤x-4*w by linarith)]
  repeat' first | rw [max_eq_right (by linarith)]
  ring

theorem fold_last {w x : ℝ} (hw : 0≤w) (h1 : 5*w≤x) (h2 : x≤6*w) :
    fold w x = 3*x + (-12*w) := by
  unfold fold
  rw [max_eq_left (show 0≤x-3*w by linarith), max_eq_left (show 0≤x-4*w by linarith),
    max_eq_left (show 0≤x-5*w by linarith), max_eq_right (by linarith)]
  ring

theorem fold_right {w x : ℝ} (hw : 0≤w) (hx : 6*w≤x) : fold w x = x := by
  unfold fold
  repeat' first | rw [max_eq_left (by linarith)]
  ring

theorem fold_outside {w x : ℝ} (hw : 0≤w) (hx : x ∉ Ioo (3*w) (6*w)) : fold w x=x := by
  by_cases hl : x≤3*w
  · exact fold_left hw hl
  · exact fold_right hw (le_of_not_gt fun h => hx ⟨lt_of_not_ge hl,h⟩)

theorem fold_increases {w x : ℝ} (hw : 0≤w) (hx : x ∈ Ioo (3*w) (4*w)) :
    x < fold w x := by
  rw [fold_first hw hx.1.le hx.2.le]
  linarith [hx.1]

/-- Each of the three branches traverses the same interval with speed three. -/
theorem fold_integral {w : ℝ} (hw : 0≤w) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in 3*w..6*w, f (fold w x)) = ∫ x in 3*w..6*w, f x := by
  have hi (a b : ℝ) : IntervalIntegrable (fun x => f (fold w x)) volume a b :=
    (hf.comp (continuous_fold w)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (3*w) (4*w)) (hi (4*w) (6*w)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (4*w) (5*w)) (hi (5*w) (6*w))]
  have h₁ : (∫ x in 3*w..4*w, f (fold w x)) =
      ∫ x in 3*w..4*w, f (3*x+(-6*w)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact congrArg f (fold_first hw hx.1 hx.2)
  have h₂ : (∫ x in 4*w..5*w, f (fold w x)) =
      ∫ x in 4*w..5*w, f ((-3)*x+18*w) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact congrArg f (fold_middle hw hx.1 hx.2)
  have h₃ : (∫ x in 5*w..6*w, f (fold w x)) =
      ∫ x in 5*w..6*w, f (3*x+(-12*w)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact congrArg f (fold_last hw hx.1 hx.2)
  rw [h₁,h₂,h₃]
  simp only [intervalIntegral.integral_comp_mul_add f (by norm_num : (3:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_add f (by norm_num : (-3:ℝ) ≠ 0), smul_eq_mul]
  ring_nf
  try rw [intervalIntegral.integral_symm (a := w*6) (b := w*3)]
  <;> ring

end MO243098
end
end

section
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace MO243098

def width (e : ℕ) : ℝ := (1/8:ℝ) * (1/2:ℝ)^e

theorem width_pos (e : ℕ) : 0 < width e := by unfold width; positivity

theorem width_step (e : ℕ) : 6*width (e+1)=3*width e := by
  simp only [width,pow_succ]
  ring

theorem width_anti : Antitone width := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (by norm_num)

private theorem separate {i j : ℕ} (h : i<j) : 6*width j ≤ 3*width i := by
  rw [← width_step i]
  exact mul_le_mul_of_nonneg_left (width_anti h) (by norm_num)

/-- A smooth nonnegative density records an arbitrary set at separated locations. -/
theorem exists_encoding (H : ℕ → Prop) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0≤g x ∧ g x≤1) ∧
      (∀ e x, x ∈ Ioo (3*width e) (6*width e) →
        (0<g x ↔ H e ∧ x ∈ Ioo (3*width e) (4*width e))) := by
  let U := ⋃ e : ℕ, ⋃ (_ : H e), Ioo (3*width e) (4*width e)
  have hopen : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo
  obtain ⟨g,hs,hd,hr⟩ := hopen.exists_contDiff_support_eq (n := ⊤)
  have hb (x) : 0≤g x ∧ g x≤1 := hr ⟨x,rfl⟩
  refine ⟨g,hd,hb,?_⟩
  intro e x hx
  have he : 0<g x ↔ x∈U := by
    rw [← hs]
    exact ⟨fun h => ne_of_gt h,fun h => lt_of_le_of_ne (hb x).1 (Ne.symm h)⟩
  rw [he]
  constructor
  · intro h
    obtain ⟨j,h⟩ := mem_iUnion.mp h
    obtain ⟨hj,h⟩ := mem_iUnion.mp h
    change x ∈ Ioo (3*width j) (4*width j) at h
    have hje : j=e := by
      rcases lt_trichotomy j e with hlt | heq | hgt
      · have := separate hlt
        linarith [h.1,hx.2]
      · exact heq
      · have := separate hgt
        linarith [h.2,hx.1,width_pos j]
    subst j
    exact ⟨hj,h⟩
  · rintro ⟨he,hx⟩
    exact mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨he,hx⟩⟩

end MO243098
end
end

section
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace MO243098

/-- Excess of the folded moment over the reference moment on one test interval. -/
def momentDelta (g f : ℝ → ℝ) (e : ℕ) : ℝ :=
  (∫ x in 3*width e..6*width e, (1+g x)*f (fold (width e) x)) -
  (∫ x in 3*width e..6*width e, (1+g x)*f x)

theorem momentDelta_eq {g f : ℝ → ℝ} (hg : Continuous g) (hf : Continuous f) (e : ℕ) :
    momentDelta g f e = ∫ x in 3*width e..6*width e, g x*(f (fold (width e) x)-f x) := by
  let A := fun x => f (fold (width e) x)
  have ha : Continuous A := hf.comp (continuous_fold _)
  have hzero : (∫ x in 3*width e..6*width e, A x - f x) = 0 := by
    rw [intervalIntegral.integral_sub (ha.intervalIntegrable ..) (hf.intervalIntegrable ..)]
    exact sub_eq_zero.mpr (fold_integral (width_pos e).le hf)
  have hgA : Continuous (fun x => (1+g x)*A x) := (continuous_const.add hg).mul ha
  have hgf : Continuous (fun x => (1+g x)*f x) := (continuous_const.add hg).mul hf
  unfold momentDelta
  rw [← intervalIntegral.integral_sub (hgA.intervalIntegrable ..) (hgf.intervalIntegrable ..)]
  calc
    _ = ∫ x in 3*width e..6*width e, (A x - f x) + g x*(A x-f x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      change (1+g x)*A x-(1+g x)*f x=(A x-f x)+g x*(A x-f x)
      ring
    _ = _ := by
      have hparts := intervalIntegral.integral_add (f := fun x => A x - f x)
        (g := fun x => g x*(A x - f x)) (a := 3*width e) (b := 6*width e)
        (μ := volume) ((ha.sub hf).intervalIntegrable ..)
        ((hg.mul (ha.sub hf)).intervalIntegrable ..)
      rw [hparts, hzero,zero_add]

/-- Exact sign test: the increasing branch of the fold makes every activated
test interval contribute strictly positive excess, and all other excesses vanish. -/
theorem momentSign {H : ℕ → Prop} {g f : ℝ → ℝ} (hg : Continuous g)
    (hgn : ∀ x, 0≤g x) (hf : Continuous f) (hm : StrictMonoOn f (Ici 0))
    (hcode : ∀ e x, x ∈ Ioo (3*width e) (6*width e) →
       (0<g x ↔ H e ∧ x ∈ Ioo (3*width e) (4*width e))) (e : ℕ) :
    (H e → 0 < momentDelta g f e) ∧ (¬H e → momentDelta g f e=0) := by
  let w := width e
  have hw : 0<w := width_pos e
  let D := fun x => g x*(f (fold w x)-f x)
  have hc : Continuous D := hg.mul ((hf.comp (continuous_fold _)).sub hf)
  have hactive (x : ℝ) (hx : x∈Ioo (3*w) (6*w)) (hp : 0<g x) : 0<D x := by
    have hf1 := ((hcode e x hx).mp hp).2
    have hxpos : 0≤x := by linarith [hx.1]
    have hin := fold_increases hw.le hf1
    exact mul_pos hp (sub_pos.mpr (hm hxpos (hxpos.trans hin.le) hin))
  have houtside (x : ℝ) (hx : x∉Ioo (3*w) (6*w)) : D x = 0 := by
    simp [D,fold_outside hw.le hx]
  rw [momentDelta_eq hg hf]
  change (H e → 0<∫ x in 3*w..6*w, D x) ∧ (¬H e → (∫ x in 3*w..6*w, D x)=0)
  constructor
  · intro he
    apply intervalIntegral.integral_pos (by linarith) hc.continuousOn
    · intro x hx
      by_cases hi : x∈Ioo (3*w) (6*w)
      · rcases eq_or_lt_of_le (hgn x) with hz|hp
        · simp [D,←hz]
        · exact (hactive x hi hp).le
      · rw [houtside x hi]
    · let c := 7*w/2
      have h1 : c∈Ioo (3*w) (4*w) := by constructor <;> dsimp [c] <;> linarith
      have h2 : c∈Ioo (3*w) (6*w) := ⟨h1.1,by linarith [h1.2]⟩
      exact ⟨c,⟨h2.1.le,h2.2.le⟩,hactive c h2 ((hcode e c h2).mpr ⟨he,h1⟩)⟩
  · intro hn
    have hz (x : ℝ) : D x = 0 := by
      by_cases hi : x∈Ioo (3*w) (6*w)
      · have h0 : g x=0 := le_antisymm (le_of_not_gt fun h => hn (((hcode e x hi).mp h).1)) (hgn x)
        simp [D,h0]
      · exact houtside x hi
    simp [funext hz]

end MO243098
end
end

section
open MeasureTheory Set
noncomputable section
namespace MO243098

def powerProfile (x : ℝ) := |4+x| ^ (3/2:ℝ)

theorem profile_continuous : Continuous powerProfile := by
  unfold powerProfile
  exact (continuous_const.add continuous_id).abs.rpow_const (fun _ => Or.inr (by norm_num))

theorem profile_strict : StrictMonoOn powerProfile (Ici 0) := by
  intro x hx y hy hxy
  change 0≤x at hx
  change 0≤y at hy
  unfold powerProfile
  rw [abs_of_nonneg (by linarith : 0≤4+x),abs_of_nonneg (by linarith : 0≤4+y)]
  exact Real.rpow_lt_rpow (by linarith) (by linarith) (by norm_num)

theorem fold_interval_unit (e : ℕ) : Icc (3*width e) (6*width e) ⊆ Icc (0:ℝ) 1 := by
  have h := width_anti (Nat.zero_le e)
  have h0 : width 0=1/8 := by norm_num [width]
  rw [h0] at h
  intro x hx
  exact ⟨by linarith [hx.1,width_pos e],by linarith [hx.2]⟩

theorem weighted_integrable {W f : ℝ → ℝ} (hW : Continuous W) (hc : HasCompactSupport W)
    (hf : Continuous f) : Integrable (fun x => W x*f x) := by
  exact (hW.mul hf).integrable_of_hasCompactSupport (hc.mul_right)

theorem global_excess {W g f : ℝ → ℝ} (hW : Continuous W) (hc : HasCompactSupport W)
    (hg : Continuous g) (hf : Continuous f) (κ : ℝ)
    (hplateau : ∀ x ∈ Icc (0:ℝ) 1, W x=κ*(1+g x)) (e : ℕ) :
    (∫ x, W x*f (fold (width e) x))-(∫ x, W x*f x) = κ*momentDelta g f e := by
  let w := width e
  let D := fun x => W x*f (fold w x)-W x*f x
  have hz (x : ℝ) (hx : x∉Ioc (3*w) (6*w)) : D x=0 := by
    have hout : fold w x=x := fold_outside (width_pos e).le (fun h => hx ⟨h.1,h.2.le⟩)
    simp [D,hout]
  have hid : (∫ x, D x) = ∫ x in 3*w..6*w, D x := by
    rw [intervalIntegral.integral_of_le (by linarith [width_pos e] : 3*width e≤6*width e)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
  rw [← integral_sub (f := fun x => W x*f (fold (width e) x)) (g := fun x => W x*f x)
    (weighted_integrable hW hc (hf.comp (continuous_fold _))) (weighted_integrable hW hc hf)]
  change (∫ x, D x) = _
  rw [hid]
  have hdiff := intervalIntegral.integral_sub (a:=3*w) (b:=6*w) (μ:=volume)
    (f:=fun x => (1+g x)*f (fold w x)) (g:=fun x => (1+g x)*f x)
    (((continuous_const.add hg).mul (hf.comp (continuous_fold w))).intervalIntegrable ..)
    (((continuous_const.add hg).mul hf).intervalIntegrable ..)
  unfold momentDelta
  change _ = κ*((∫ x in 3*w..6*w, (1+g x)*f (fold w x))-(∫ x in 3*w..6*w, (1+g x)*f x))
  rw [← hdiff,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by linarith [width_pos e] : 3*width e≤6*width e)] at hx
  change W x*f (fold w x)-W x*f x=κ*((1+g x)*f (fold w x)-(1+g x)*f x)
  rw [hplateau x (fold_interval_unit e hx)]
  ring

def referenceMoment (W : ℝ → ℝ) : ℝ := ∫ x, W x*powerProfile x

theorem referenceMoment_pos {W : ℝ → ℝ} (hW : Continuous W) (hc : HasCompactSupport W)
    (hn : ∀ x, 0≤W x) (h0 : 0<W 0) : 0<referenceMoment W := by
  apply integral_pos_of_integrable_nonneg_nonzero (hW.mul profile_continuous)
    (weighted_integrable hW hc profile_continuous)
  · exact fun x => mul_nonneg (hn x) (Real.rpow_nonneg (abs_nonneg _) _)
  · apply (mul_pos h0 _).ne'
    unfold powerProfile
    exact Real.rpow_pos_of_pos (by norm_num) _

def calibration (W : ℝ → ℝ) : ℝ := ((2:ℝ)^(3/2:ℝ)-1)/referenceMoment W

theorem calibration_pos {W : ℝ → ℝ} (hm : 0<referenceMoment W) : 0<calibration W := by
  exact div_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))) hm

theorem calibrated_reference {W : ℝ → ℝ} (hm : 0<referenceMoment W) :
    calibration W*referenceMoment W=(2:ℝ)^(3/2:ℝ)-1 := div_mul_cancel₀ _ hm.ne'

end MO243098
end
end

section
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Denumerable Encodable
noncomputable section
namespace MO243098

/-- A bounded simulation of the eth program on the fixed input 0. -/
def detected (e t : ℕ) : Bool := (evaln t (ofNat Code e) 0).isSome

theorem primrec_detected : Primrec₂ detected :=
  (Primrec.option_isSome.comp (primrec_evaln.comp
    ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.const 0)))).to₂

def Halts (e : ℕ) : Prop := (eval (ofNat Code e) 0).Dom

theorem halts_iff_detected (e : ℕ) : Halts e ↔ ∃ t, detected e t=true := by
  rw [Halts,Part.dom_iff_mem]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨t, ht⟩ := evaln_complete.mp hv
    exact ⟨t, by simp [detected,show evaln t (ofNat Code e) 0=some v from ht]⟩
  · rintro ⟨t,ht⟩
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ht
    exact ⟨v,evaln_complete.mpr ⟨t,hv⟩⟩

theorem coHalts_not_re : ¬REPred (fun e : ℕ => ¬Halts e) := by
  intro h
  apply ComputablePred.halting_problem_not_re 0
  have h' : REPred (fun c : Code => ¬Halts (encode c)) := Partrec.comp h Computable.encode
  exact h'.of_eq (fun c => by simp [Halts])

/-- The first detection among fuel bounds strictly below T. -/
def firstBy (e T : ℕ) : Option ℕ :=
  Nat.rec none (fun t acc => acc.orElse (fun _ => bif detected e t then some t else none)) T

theorem firstBy_succ (e t : ℕ) : firstBy e (t+1) =
    (firstBy e t).orElse (fun _ => bif detected e t then some t else none) := rfl

theorem primrec_firstBy : Primrec₂ firstBy := by
  apply Primrec.nat_rec (g:=fun e (p : ℕ × Option ℕ) =>
    p.2.orElse (fun _ => bif detected e p.1 then some p.1 else none)) (Primrec.const none)
  exact Primrec.option_orElse.comp (Primrec.snd.comp Primrec.snd)
    (Primrec.cond (primrec_detected.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none))

theorem firstBy_none {e : ℕ} (he : ¬∃t, detected e t=true) (T : ℕ) : firstBy e T=none := by
  induction T with
  | zero => rfl
  | succ t ih =>
    have hn : detected e t=false := Bool.eq_false_iff.mpr (fun ht => he ⟨t,ht⟩)
    simp [firstBy_succ,ih,hn]

theorem firstBy_eq {e : ℕ} (h : ∃t, detected e t=true) (T : ℕ) :
    firstBy e T = if Nat.find h < T then some (Nat.find h) else none := by
  induction T with
  | zero => simp [firstBy]
  | succ t ih =>
    rw [firstBy_succ,ih]
    by_cases hlt : Nat.find h < t
    · simp [hlt,show Nat.find h<t+1 by omega]
    · by_cases heq : Nat.find h=t
      · have hh : detected e t=true := heq ▸ Nat.find_spec h
        simp [heq,hh]
      · have hn : detected e t=false := Bool.eq_false_iff.mpr (Nat.find_min h (by omega))
        simp [hlt,show ¬Nat.find h<t+1 by omega,hn]

def decayExponent (e : ℕ) := (e+1)*(e+1)+8

private theorem primrec_decay : Primrec decayExponent :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.succ Primrec.succ) (Primrec.const 8)

/-- A code for a dyadic rational. none represents zero and some s represents 2^-s. -/
def approxCode (e T : ℕ) : Option ℕ := (firstBy e T).map (fun t => decayExponent e + t)

theorem primrec_approxCode : Primrec₂ approxCode :=
  (Primrec.option_map (primrec_firstBy : Primrec (fun p : ℕ × ℕ => firstBy p.1 p.2))
    (Primrec.nat_add.comp ((primrec_decay.comp Primrec.fst).comp Primrec.fst) Primrec.snd).to₂).to₂

def dyadicValue : Option ℕ → ℝ
  | none => 0
  | some k => (2:ℝ)⁻¹^k

def amplitude (e : ℕ) : ℝ := by
  classical
  exact if h : ∃t, detected e t=true then (2:ℝ)⁻¹^(decayExponent e+Nat.find h) else 0

theorem amplitude_pos_iff (e : ℕ) : 0<amplitude e ↔ Halts e := by
  rw [halts_iff_detected,amplitude]
  split_ifs with h <;> simp [h]

theorem amplitude_nonneg (e : ℕ) : 0≤amplitude e := by
  unfold amplitude
  split_ifs <;> positivity

theorem amplitude_zero_iff (e : ℕ) : amplitude e=0 ↔ ¬Halts e := by
  rw [← amplitude_pos_iff,not_lt]
  exact ⟨fun h => h.le,fun h => le_antisymm h (amplitude_nonneg e)⟩

theorem amplitude_spatial_bound (e : ℕ) : amplitude e ≤ (2:ℝ)⁻¹^(decayExponent e) := by
  rw [amplitude]
  split_ifs with h
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · positivity

/-- The total recursive dyadic name has a uniform error bound including late halts. -/
theorem amplitude_effective (e T : ℕ) :
    |amplitude e-dyadicValue (approxCode e T)| ≤ (2:ℝ)⁻¹^T := by
  classical
  unfold amplitude approxCode
  split_ifs with h
  · rw [firstBy_eq h]
    split_ifs with hT
    · simp [dyadicValue]
    · simp only [Option.map_none,dyadicValue,sub_zero,abs_of_nonneg (by positivity : 0≤(2:ℝ)⁻¹^_)]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · simp [firstBy_none h,dyadicValue]

theorem zeroAmplitudes_not_re : ¬REPred (fun e : ℕ => amplitude e=0) :=
  fun h => coHalts_not_re (h.of_eq amplitude_zero_iff)

/-- The input encoder may output any primitive-coded type of geometric descriptions. -/
theorem reduction_via_amplitude {α : Type*} [Primcodable α] (encodeInput : ℕ → α)
    (hcomp : Computable encodeInput) (P : α → Prop)
    (hk : ∀ e, P (encodeInput e) ↔ amplitude e=0) :
    ((fun e : ℕ => ¬Halts e) ≤₀ P) ∧ ¬REPred P ∧ ¬ComputablePred P := by
  have hn : ¬REPred P := by
    intro h
    exact zeroAmplitudes_not_re (REPred.of_eq (Partrec.comp h hcomp : REPred (fun e => P (encodeInput e))) hk)
  exact ⟨⟨encodeInput,hcomp,fun e => ((hk e).trans (amplitude_zero_iff e)).symm⟩, hn,
    fun h => hn h.to_re⟩

end MO243098
end
end

section
open Set
open scoped ContDiff
noncomputable section
namespace MO243098

/-- The smooth cutoff on (0,1), given by two explicit copies of exp(-1/x). -/
def baseBump (x : ℝ) : ℝ := expNegInvGlue x * expNegInvGlue (1-x)

theorem baseBump_smooth : ContDiff ℝ ∞ baseBump :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem baseBump_nonneg (x : ℝ) : 0 ≤ baseBump x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

private theorem glue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  unfold expNegInvGlue
  split_ifs with h
  · norm_num
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge h)))

theorem baseBump_le_one (x : ℝ) : baseBump x ≤ 1 :=
  (mul_le_mul (glue_le_one _) (glue_le_one _) (expNegInvGlue.nonneg _) zero_le_one).trans (by norm_num)

theorem baseBump_pos_iff (x : ℝ) : 0 < baseBump x ↔ x ∈ Ioo 0 1 := by
  constructor
  · intro h
    by_cases h₀ : x ≤ 0
    · simp [baseBump,expNegInvGlue.zero_of_nonpos h₀] at h
    by_cases h₁ : 1 ≤ x
    · simp [baseBump,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h₁)] at h
    exact ⟨lt_of_not_ge h₀,lt_of_not_ge h₁⟩
  · intro h
    exact mul_pos (expNegInvGlue.pos_of_pos h.1) (expNegInvGlue.pos_of_pos (sub_pos.mpr h.2))

theorem baseBump_support : Function.support baseBump = Ioo 0 1 := by
  ext x
  change baseBump x ≠ 0 ↔ _
  rw [← baseBump_pos_iff]
  exact ⟨fun h => lt_of_le_of_ne (baseBump_nonneg x) h.symm,ne_of_gt⟩

theorem baseBump_compact : HasCompactSupport baseBump := by
  change IsCompact (closure (Function.support baseBump))
  rw [baseBump_support,closure_Ioo (by norm_num : (0:ℝ)≠1)]
  exact isCompact_Icc

theorem baseBump_jet_bound (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |iteratedDeriv k baseBump x| ≤ B := by
  have h : BddAbove (range fun x : ℝ => ‖iteratedFDeriv ℝ k baseBump x‖) := by
    apply (baseBump_smooth.continuous_iteratedFDeriv (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
    exact (baseBump_compact.iteratedFDeriv k).norm
  obtain ⟨B,hB⟩ := h
  refine ⟨B,(norm_nonneg _).trans (hB (mem_range_self (0:ℝ))),?_⟩
  intro x
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using hB (mem_range_self x)

end MO243098
end
end

section
open Finset
noncomputable section
namespace MO243098

/-- Single integer denominator encoding the four rational breakpoints and all their values. -/
def foldDenom (e : ℕ) : ℕ := 2^(e+3)

theorem primrec_foldDenom : Primrec foldDenom :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 3))

def breakpointCode (e i : ℕ) : ℕ × ℕ := (i+3,foldDenom e)

theorem primrec_breakpointCode : Primrec₂ breakpointCode :=
  ((Primrec.nat_add.comp Primrec.snd (Primrec.const 3)).pair (primrec_foldDenom.comp Primrec.fst)).to₂

theorem width_denominator (e : ℕ) : 1/(foldDenom e:ℝ)=width e := by
  simp [foldDenom,width,pow_add]

theorem breakpoint_value (e i : ℕ) :
    ((breakpointCode e i).1:ℝ) / ((breakpointCode e i).2:ℝ) = ((i:ℝ)+3)*width e := by
  rw [← width_denominator]
  simp [breakpointCode,div_eq_mul_inv]

def centerFromDenom (d : ℕ) (x : ℝ) : ℝ := 4+fold (1/(d:ℝ)) x

theorem centerFromDenom_exact (e : ℕ) : centerFromDenom (foldDenom e)=fun x => 4+fold (width e) x := by
  funext x
  rw [centerFromDenom,width_denominator]

theorem fixed_code_reduction (P : ℕ → Prop) (h : ∀ e, P (foldDenom e) ↔ amplitude e=0) :
    ((fun e : ℕ => ¬Halts e) ≤₀ P) ∧ ¬REPred P ∧ ¬ComputablePred P :=
  reduction_via_amplitude foldDenom primrec_foldDenom.to_comp P h

theorem effective_spatial_time (e T : ℕ) :
    |amplitude e-dyadicValue (approxCode e T)| ≤ (2:ℝ)⁻¹^(decayExponent e + T) := by
  classical
  unfold amplitude approxCode
  split_ifs with h
  · rw [firstBy_eq h]
    split_ifs with hT
    · simp [dyadicValue]
    · simp only [Option.map_none,dyadicValue,sub_zero,abs_of_nonneg (by positivity : 0≤(2:ℝ)⁻¹^_)]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · simp [firstBy_none h,dyadicValue]

def derivativeFactor (k : ℕ) : ℝ := (2:ℝ)^(k*k+3*k)

theorem derivative_majorant (e k : ℕ) :
    (2:ℝ)⁻¹^(decayExponent e) * 2^((e+3)*k) ≤ derivativeFactor k*(2:ℝ)⁻¹^(e+1) := by
  simp only [inv_pow,derivativeFactor,inv_mul_eq_div,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity),←pow_add,←pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
  unfold decayExponent
  rcases le_total e k with h|h
  · nlinarith [Nat.mul_le_mul_right k h]
  · nlinarith [Nat.mul_le_mul_left e h]

private theorem majorant_hasSum (B : ℝ) (N : ℕ) : HasSum
    (fun j : ℕ => B*(2:ℝ)⁻¹^(N+j+1)) (B*(2:ℝ)⁻¹^N) := by
  convert! hasSum_geometric_two.mul_left (B*(2:ℝ)⁻¹^N*(2:ℝ)⁻¹) using 1
  · funext j
    simp [pow_add,one_div]
    ring
  · ring

/-- A simultaneous spatial and simulation cutoff for the kth derivative.
The supplied jet f may be the kth derivative of the rescaled bump; B bounds
the unscaled derivative, while the affine dilation is exactly 2^(e+3). -/
theorem jet_uniform_approx {α : Type*} (f : ℕ → α → ℝ) (k N T : ℕ) {B : ℝ} (hB : 0≤B)
    (hf : ∀ e x, |f e x|≤B*2^((e+3)*k)) (x : α) :
    |(∑' e, amplitude e*f e x) - ∑ e ∈ range N, dyadicValue (approxCode e T)*f e x| ≤
      B*derivativeFactor k*((2:ℝ)⁻¹^N+(2:ℝ)⁻¹^T) := by
  let K := B*derivativeFactor k
  have hK : 0≤K := by dsimp [K,derivativeFactor]; positivity
  have ha (e) : |amplitude e*f e x| ≤ K*(2:ℝ)⁻¹^(e+1) := by
    rw [abs_mul,abs_of_nonneg (amplitude_nonneg e)]
    calc
      _ ≤ (2:ℝ)⁻¹^(decayExponent e)*(B*2^((e+3)*k)) := mul_le_mul
        (amplitude_spatial_bound e) (hf e x) (abs_nonneg _) (by positivity)
      _ ≤ _ := by dsimp [K]; linarith [mul_le_mul_of_nonneg_left (derivative_majorant e k) hB]
  have he (e) : |(amplitude e-dyadicValue (approxCode e T))*f e x| ≤
      (K*(2:ℝ)⁻¹^T)*(2:ℝ)⁻¹^(e+1) := by
    rw [abs_mul]
    calc
      _ ≤ (2:ℝ)⁻¹^(decayExponent e+T)*(B*2^((e+3)*k)) := mul_le_mul
        (effective_spatial_time e T) (hf e x) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [pow_add]
        dsimp [K]
        linarith [mul_le_mul_of_nonneg_left (derivative_majorant e k) (mul_nonneg hB (by positivity : 0≤(2:ℝ)⁻¹^T))]
  have hs : Summable (fun e : ℕ => amplitude e*f e x) :=
    (majorant_hasSum K 0).summable.of_norm_bounded (fun e => by simpa only [Real.norm_eq_abs,Nat.zero_add] using ha e)
  have ht : Summable (fun e : ℕ => amplitude (N+e)*f (N+e) x) :=
    (majorant_hasSum K N).summable.of_norm_bounded (fun e => by simpa only [Real.norm_eq_abs] using ha (N+e))
  have ht' : |∑' e, amplitude (N+e)*f (N+e) x| ≤ K*(2:ℝ)⁻¹^N := by
    rw [← Real.norm_eq_abs]
    apply le_trans (norm_tsum_le_tsum_norm ht.norm)
    rw [← (majorant_hasSum K N).tsum_eq]
    exact ht.norm.tsum_le_tsum (fun e => by simpa only [Real.norm_eq_abs] using ha (N+e)) (majorant_hasSum K N).summable
  have he' : |∑ e ∈ range N, (amplitude e-dyadicValue (approxCode e T))*f e x| ≤ K*(2:ℝ)⁻¹^T := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum fun e _ => he e).trans
    have hu := majorant_hasSum (K*(2:ℝ)⁻¹^T) 0
    have hle := hu.summable.sum_le_tsum (range N) (fun e _ => by positivity)
    rw [hu.tsum_eq] at hle
    simpa only [Nat.zero_add,pow_zero,mul_one] using hle
  rw [← hs.sum_add_tsum_nat_add N]
  simp_rw [Nat.add_comm _ N]
  have hx : (∑ e ∈ range N, amplitude e*f e x) + (∑' e, amplitude (N+e)*f (N+e) x) -
      ∑ e ∈ range N, dyadicValue (approxCode e T)*f e x =
      (∑ e ∈ range N, (amplitude e-dyadicValue (approxCode e T))*f e x) + ∑' e, amplitude (N+e)*f (N+e) x := by
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    ring
  rw [hx]
  exact (abs_add_le ..).trans (by dsimp [K] at *; linarith)

end MO243098
end
end

section
open Set Finset
open scoped ContDiff
noncomputable section
namespace MO243098

def scaleBump (e : ℕ) (x : ℝ) : ℝ := baseBump ((2:ℝ)^(e+3)*x-3)

def encodedSmooth (x : ℝ) : ℝ := ∑' e, amplitude e*scaleBump e x

theorem scaleBump_smooth (e : ℕ) : ContDiff ℝ ∞ (scaleBump e) := by
  exact baseBump_smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem scaleBump_pos_iff (e : ℕ) (x : ℝ) :
    0 < scaleBump e x ↔ x ∈ Ioo (3*width e) (4*width e) := by
  rw [scaleBump,baseBump_pos_iff,← width_denominator]
  have h : (0:ℝ)<2^(e+3) := by positivity
  simp only [foldDenom,Nat.cast_pow,Nat.cast_ofNat,Set.mem_Ioo,mul_one_div]
  rw [div_lt_iff₀ h,lt_div_iff₀ h]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem scaleBump_jet (e k : ℕ) (x : ℝ) : iteratedDeriv k (scaleBump e) x =
    (2:ℝ)^((e+3)*k) * iteratedDeriv k baseBump ((2:ℝ)^(e+3)*x-3) := by
  let f : ℝ → ℝ := fun y => baseBump (y-3)
  have hbase : ContDiff ℝ k baseBump := baseBump_smooth.of_le (mod_cast le_top)
  have hf : ContDiff ℝ k f := hbase.comp (contDiff_id.sub contDiff_const)
  have he := congrFun (iteratedDeriv_comp_const_mul hf ((2:ℝ)^(e+3))) x
  change iteratedDeriv k (fun y => baseBump ((2:ℝ)^(e+3)*y-3)) x = _
  simpa only [f,iteratedDeriv_comp_sub_const,pow_mul] using he

theorem scaleBump_jet_bound (e k : ℕ) {B : ℝ} (hb : ∀ x, |iteratedDeriv k baseBump x| ≤ B) (x) :
    |iteratedDeriv k (scaleBump e) x| ≤ B*2^((e+3)*k) := by
  rw [scaleBump_jet,abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)^((e+3)*k)),mul_comm B]
  exact mul_le_mul_of_nonneg_left (hb _) (by positivity)

theorem encodedSmooth_contDiff : ContDiff ℝ ∞ encodedSmooth := by
  choose B h₀ hb using baseBump_jet_bound
  let v (k e : ℕ) : ℝ := (B k*derivativeFactor k)*(2:ℝ)⁻¹^(e+1)
  apply contDiff_tsum (v:=v) (fun e => contDiff_const.mul (scaleBump_smooth e))
  · intro k _
    simpa only [v,pow_succ,mul_assoc,mul_comm,mul_left_comm,one_div] using
      summable_geometric_two.mul_left (B k*derivativeFactor k*(2:ℝ)⁻¹)
  · intro k e x _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,iteratedDeriv_const_mul_field,
      abs_mul,abs_of_nonneg (amplitude_nonneg e)]
    calc
      _ ≤ (2:ℝ)⁻¹^(decayExponent e)*(B k*2^((e+3)*k)) :=
        mul_le_mul (amplitude_spatial_bound _) (scaleBump_jet_bound _ _ (hb k) _) (abs_nonneg _) (by positivity)
      _ ≤ _ := by dsimp [v]; linarith [mul_le_mul_of_nonneg_left (derivative_majorant e k) (h₀ k)]

private theorem separated_windows {i j : ℕ} (h : i < j) : 6*width j ≤ 3*width i := by
  rw [← width_step i]
  exact mul_le_mul_of_nonneg_left (width_anti h) (by norm_num)

private theorem other_bump_zero {e j : ℕ} {x : ℝ} (h : j ≠ e)
    (hx : x ∈ Ioo (3*width e) (6*width e)) : scaleBump j x=0 := by
  by_contra hn
  have hp := (scaleBump_pos_iff j x).1 (lt_of_le_of_ne (baseBump_nonneg _) (Ne.symm hn))
  rcases lt_or_gt_of_ne h with h|h
  · linarith [separated_windows h,hp.1,hx.2]
  · linarith [separated_windows h,hp.2,hx.1,width_pos j]

theorem encodedSmooth_on_window (e : ℕ) (x : ℝ) (hx : x ∈ Ioo (3*width e) (6*width e)) :
    encodedSmooth x=amplitude e*scaleBump e x := by
  exact tsum_eq_single e (fun j hj => by rw [other_bump_zero hj hx,mul_zero])

theorem encodedSmooth_encodes (e : ℕ) (x : ℝ) (hx : x ∈ Ioo (3*width e) (6*width e)) :
    0<encodedSmooth x ↔ Halts e ∧ x ∈ Ioo (3*width e) (4*width e) := by
  rw [encodedSmooth_on_window e x hx,← amplitude_pos_iff,← scaleBump_pos_iff]
  constructor
  · intro hp
    exact ⟨pos_of_mul_pos_left hp (baseBump_nonneg _),pos_of_mul_pos_right hp (amplitude_nonneg _)⟩
  · exact fun h => mul_pos h.1 h.2

theorem encodedSmooth_bounds (x : ℝ) : 0≤encodedSmooth x ∧ encodedSmooth x≤1 := by
  constructor
  · exact tsum_nonneg (fun e => mul_nonneg (amplitude_nonneg e) (baseBump_nonneg _))
  by_cases h : ∃ e, 0<scaleBump e x
  · obtain ⟨e,he⟩ := h
    have hx := (scaleBump_pos_iff e x).1 he
    rw [encodedSmooth_on_window e x ⟨hx.1,by linarith [hx.2,width_pos e]⟩]
    calc
      _ ≤ (1:ℝ)*1 := mul_le_mul ((amplitude_spatial_bound _).trans
        (pow_le_one₀ (by norm_num) (by norm_num))) (baseBump_le_one _)
          (baseBump_nonneg _) zero_le_one
      _ = _ := one_mul _
  · have hz (e) : scaleBump e x=0 := le_antisymm (not_lt.mp fun he => h ⟨e,he⟩) (baseBump_nonneg _)
    simp [encodedSmooth,hz]

theorem encodedSmooth_effective (N T : ℕ) (x : ℝ) :
    |encodedSmooth x-∑ e ∈ range N, dyadicValue (approxCode e T)*scaleBump e x| ≤
      (2:ℝ)⁻¹^N+(2:ℝ)⁻¹^T := by
  have hb (e : ℕ) (z : ℝ) : |scaleBump e z|≤(1:ℝ)*2^((e+3)*0) := by
    rw [abs_of_nonneg (show 0 ≤ scaleBump e z from baseBump_nonneg _)]
    simpa only [scaleBump,Nat.mul_zero,pow_zero,mul_one] using baseBump_le_one ((2:ℝ)^(e+3)*z-3)
  simpa only [encodedSmooth,derivativeFactor,Nat.mul_zero,Nat.add_zero,pow_zero,one_mul] using
    jet_uniform_approx scaleBump 0 N T (by norm_num : (0:ℝ)≤1) hb x

end MO243098
end
end

section
open Finset Polynomial
open scoped ContDiff
noncomputable section
namespace MO243098

/-- Integer coefficients for the jets of the one-sided cutoff. -/
def jetPoly : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => X^2*((jetPoly k)-(jetPoly k).derivative)

def jetPolyBound (k : ℕ) : ℕ :=
  ∑ i ∈ range ((jetPoly k).natDegree+1), ((jetPoly k).coeff i).natAbs*i.factorial

def bumpJetBound (k : ℕ) : ℕ :=
  ∑ i ∈ range (k+1), k.choose i*jetPolyBound i*jetPolyBound (k-i)

theorem glue_jet_formula (k : ℕ) : iteratedDeriv k expNegInvGlue =
    fun x => ((jetPoly k).map (Int.castRingHom ℝ)).eval x⁻¹ * expNegInvGlue x := by
  induction k with
  | zero => simp [jetPoly]
  | succ k ih =>
    funext x
    rw [iteratedDeriv_succ,ih]
    simpa only [jetPoly,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sub,
      Polynomial.derivative_map] using
      (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul ((jetPoly k).map (Int.castRingHom ℝ)) x).deriv

private theorem monomial_exp_bound {u : ℝ} (hu : 0≤u) (i : ℕ) :
    u^i*Real.exp (-u)≤ (i.factorial:ℝ) := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < i.factorial)).mp (Real.pow_div_factorial_le_exp u hu i)
  linarith

theorem glue_jet_explicit_bound (k : ℕ) (x : ℝ) :
    |iteratedDeriv k expNegInvGlue x| ≤ (jetPolyBound k:ℝ) := by
  rw [glue_jet_formula]
  by_cases hx : x≤0
  · simp [expNegInvGlue.zero_of_nonpos hx]
  have hu : 0≤ x⁻¹ := inv_nonneg.mpr (le_of_not_ge hx)
  dsimp only
  rw [Polynomial.eval_map,Polynomial.eval₂_eq_sum_range]
  simp only [expNegInvGlue,if_neg hx,Finset.sum_mul,jetPolyBound,Nat.cast_sum,Nat.cast_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp only [abs_mul,abs_of_nonneg (pow_nonneg hu i),abs_of_pos (Real.exp_pos _),
    Int.coe_castRingHom]
  have habs (z : ℤ) : |(z:ℝ)| = (z.natAbs:ℝ) := by
    cases z with
    | ofNat n => simp
    | negSucc n =>
      simp
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
      ring
  simpa only [mul_assoc,habs] using mul_le_mul_of_nonneg_left (monomial_exp_bound hu i) (abs_nonneg (((jetPoly k).coeff i:ℤ):ℝ))

theorem baseBump_jet_explicit (k : ℕ) (x : ℝ) :
    |iteratedDeriv k baseBump x| ≤ (bumpJetBound k:ℝ) := by
  have hh : ContDiff ℝ k expNegInvGlue := expNegInvGlue.contDiff.of_le (mod_cast le_top)
  have h₁ : ContDiffAt ℝ k expNegInvGlue x := hh.contDiffAt
  have h₂ : ContDiffAt ℝ k (fun z : ℝ => expNegInvGlue (1-z)) x :=
    (hh.comp (contDiff_const.sub contDiff_id)).contDiffAt
  change |iteratedDeriv k (fun z => expNegInvGlue z*expNegInvGlue (1-z)) x| ≤ _
  rw [iteratedDeriv_fun_mul h₁ h₂]
  simp only [bumpJetBound,Nat.cast_sum,Nat.cast_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have he := congrFun (iteratedDeriv_comp_const_sub (k-i) expNegInvGlue 1) x
  rw [he,smul_eq_mul,abs_mul,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (Nat.cast_nonneg (k.choose i): (0:ℝ)≤k.choose i)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (glue_jet_explicit_bound i x) (by positivity))
    (glue_jet_explicit_bound _ _) (abs_nonneg _) (by positivity)

end MO243098
end
end

section
open Finset
open scoped ContDiff
noncomputable section
namespace MO243098

theorem encodedSmooth_jet_series (k : ℕ) (x : ℝ) :
    iteratedDeriv k encodedSmooth x = ∑' e, amplitude e*iteratedDeriv k (scaleBump e) x := by
  let f (e : ℕ) (z : ℝ) := amplitude e*scaleBump e z
  let v (i e : ℕ) : ℝ := ((bumpJetBound i:ℝ)*derivativeFactor i)*(2:ℝ)⁻¹^(e+1)
  have hs (e : ℕ) : ContDiff ℝ ∞ (f e) := contDiff_const.mul (scaleBump_smooth e)
  have hv (i : ℕ) : Summable (v i) := by
    simpa only [v,pow_succ,mul_assoc,mul_comm,mul_left_comm,one_div] using
      summable_geometric_two.mul_left ((bumpJetBound i:ℝ)*derivativeFactor i*(2:ℝ)⁻¹)
  have hb (i e : ℕ) (z : ℝ) : ‖iteratedFDeriv ℝ i (f e) z‖ ≤ v i e := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    change |iteratedDeriv i (fun y => amplitude e*scaleBump e y) z| ≤ _
    rw [iteratedDeriv_const_mul_field,abs_mul,abs_of_nonneg (amplitude_nonneg e)]
    calc
      _ ≤ (2:ℝ)⁻¹^(decayExponent e)*((bumpJetBound i:ℝ)*2^((e+3)*i)) :=
        mul_le_mul (amplitude_spatial_bound _) (scaleBump_jet_bound _ _ (baseBump_jet_explicit i) _)
          (abs_nonneg _) (by positivity)
      _ ≤ _ := by dsimp [v]; linarith [mul_le_mul_of_nonneg_left (derivative_majorant e i) (Nat.cast_nonneg (α:=ℝ) (bumpJetBound i))]
  let E := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.toContinuousLinearEquiv
  change E (iteratedFDeriv ℝ k (fun z => ∑' e, f e z) x) = _
  rw [iteratedFDeriv_tsum_apply hs (fun i _ => hv i) (fun i e z _ => hb i e z) (by simp),
    E.map_tsum]
  congr 1
  funext e
  change iteratedDeriv k (fun y => amplitude e*scaleBump e y) x = _
  exact iteratedDeriv_const_mul_field _ _

/-- A computable integer jet bound and two finite cutoffs control every derivative uniformly. -/
theorem encodedSmooth_jet_effective (k N T : ℕ) (x : ℝ) :
    |iteratedDeriv k encodedSmooth x -
      ∑ e ∈ range N, dyadicValue (approxCode e T)*iteratedDeriv k (scaleBump e) x| ≤
      (bumpJetBound k:ℝ)*derivativeFactor k*((2:ℝ)⁻¹^N+(2:ℝ)⁻¹^T) := by
  rw [encodedSmooth_jet_series]
  exact jet_uniform_approx (fun e => iteratedDeriv k (scaleBump e)) k N T
    (Nat.cast_nonneg _) (fun e => scaleBump_jet_bound e k (baseBump_jet_explicit k)) x

def jetLipschitzBound (k : ℕ) : ℕ :=
  2*bumpJetBound (k+1)*2^((k+1)*(k+1)+3*(k+1))

theorem encodedSmooth_jet_lipschitz (k : ℕ) (x y : ℝ) :
    |iteratedDeriv k encodedSmooth y-iteratedDeriv k encodedSmooth x| ≤
      jetLipschitzBound k*|y-x| := by
  have hd : Differentiable ℝ (iteratedDeriv k encodedSmooth) :=
    (encodedSmooth_contDiff.of_le (show (↑(k+1:ℕ):ℕ∞ω) ≤ ∞ from mod_cast le_top)).differentiable_iteratedDeriv' k
  have hbound (z : ℝ) : ‖deriv (iteratedDeriv k encodedSmooth) z‖ ≤ (jetLipschitzBound k:ℝ) := by
    rw [← iteratedDeriv_succ,Real.norm_eq_abs]
    have hh := encodedSmooth_jet_effective (k+1) 0 0 z
    simp only [range_zero,sum_empty,sub_zero,pow_zero] at hh
    unfold derivativeFactor at hh
    simp only [jetLipschitzBound,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    linarith
  simpa only [Real.norm_eq_abs] using
    (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hd z)) (fun z _ => hbound z) (Set.mem_univ x) (Set.mem_univ y)

end MO243098
end
end

section
open Finset Filter
open scoped Topology
namespace MO243098

/-- The stopping test uses only integer and rational arithmetic. -/
def TaylorEnough (q : ℚ) (L n : ℕ) : Prop :=
  2*|q| ≤ n+1 ∧ |q|^n/(n.factorial:ℚ)*2 ≤ (2:ℚ)⁻¹^L

instance (q : ℚ) (L n : ℕ) : Decidable (TaylorEnough q L n) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem exists_taylorEnough (q : ℚ) (L : ℕ) : ∃ n, TaylorEnough q L n := by
  obtain ⟨b,hb⟩ := exists_nat_ge (2*|q|)
  have h₁ := (FloorSemiring.tendsto_pow_div_factorial_atTop |q|).mul_const 2
  have h₂ : ∀ᶠ n : ℕ in atTop, |q|^n/(n.factorial:ℚ)*2 < (2:ℚ)⁻¹^L :=
    h₁.eventually_lt_const (by simp only [zero_mul]; positivity)
  exact (h₂.and (eventually_ge_atTop b)).exists.imp fun n hn =>
    ⟨by have hb' : (b:ℚ) ≤ n := by exact_mod_cast hn.2
        linarith,hn.1.le⟩

def expRat (q : ℚ) (L : ℕ) : ℚ :=
  ∑ i ∈ range (Nat.find (exists_taylorEnough q L)), q^i/i.factorial

theorem expRat_error (q : ℚ) (L : ℕ) :
    |Real.exp (q:ℝ)-(expRat q L:ℝ)| ≤ (2:ℝ)⁻¹^L := by
  let n := Nat.find (exists_taylorEnough q L)
  have h : TaylorEnough q L n := Nat.find_spec (exists_taylorEnough q L)
  have h₁ : ‖((q:ℝ):ℂ)‖/(n.succ:ℝ) ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,div_le_div_iff₀ (by positivity) (by norm_num)]
    have h' : 2*|(q:ℝ)| ≤ n+1 := by exact_mod_cast h.1
    push_cast
    linarith
  have hcast := (Rat.cast_le (K:=ℝ)).mpr h.2
  push_cast at hcast
  have h₂ : |(q:ℝ)|^n/(n.factorial:ℝ)*2 ≤ (2:ℝ)⁻¹^L := by simpa using hcast
  refine le_trans ?_ h₂
  have he := Complex.exp_bound' h₁
  have hsum : (∑ i ∈ range n, ((q:ℝ):ℂ)^i/(i.factorial:ℂ)) = (((expRat q L:ℚ):ℝ):ℂ) := by
    simp [expRat,n]
  rw [hsum,← Complex.ofReal_exp,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs] at he
  exact he

def bumpRat (q : ℚ) (L : ℕ) : ℚ :=
  if 0<q ∧ q<1 then expRat (-q⁻¹-(1-q)⁻¹) L else 0

theorem bumpRat_error (q : ℚ) (L : ℕ) : |baseBump (q:ℝ)-(bumpRat q L:ℝ)| ≤ (2:ℝ)⁻¹^L := by
  unfold bumpRat
  split_ifs with h
  · have h₁ : 0<(q:ℝ) := by exact_mod_cast h.1
    have h₂ : (q:ℝ)<1 := by exact_mod_cast h.2
    rw [baseBump,expNegInvGlue,if_neg (not_le.mpr h₁),expNegInvGlue,if_neg (by linarith),← Real.exp_add]
    have he := expRat_error (-q⁻¹-(1-q)⁻¹) L
    have hc : ((-q⁻¹-(1-q)⁻¹:ℚ):ℝ) = -(q:ℝ)⁻¹-(1-(q:ℝ))⁻¹ := by push_cast; rfl
    rw [hc] at he
    simpa only [sub_eq_add_neg] using he
  · have hh : baseBump (q:ℝ)=0 := by
      apply le_antisymm _ (baseBump_nonneg _)
      apply not_lt.mp
      intro hx
      have hy := (baseBump_pos_iff _).1 hx
      exact h ⟨by exact_mod_cast hy.1,by exact_mod_cast hy.2⟩
    simp [hh]

def dyadicRat : Option ℕ → ℚ
  | none => 0
  | some n => (2:ℚ)⁻¹^n

theorem dyadicRat_cast (c : Option ℕ) : (dyadicRat c:ℝ) = dyadicValue c := by
  cases c <;> simp [dyadicRat,dyadicValue]

def smoothRat (q : ℚ) (N T L : ℕ) : ℚ :=
  ∑ e ∈ range N, dyadicRat (approxCode e T)*bumpRat ((2:ℚ)^(e+3)*q-3) L

theorem smoothRat_error (q : ℚ) (N T L : ℕ) :
    |encodedSmooth (q:ℝ)-(smoothRat q N T L:ℝ)| ≤
      (2:ℝ)⁻¹^N+(2:ℝ)⁻¹^T+N*(2:ℝ)⁻¹^L := by
  let a (e : ℕ) := dyadicValue (approxCode e T)
  let b (e : ℕ) := scaleBump e (q:ℝ)
  let c (e : ℕ) := (bumpRat ((2:ℚ)^(e+3)*q-3) L:ℝ)
  have hc : (smoothRat q N T L:ℝ)=∑ e ∈ range N, a e*c e := by simp [smoothRat,a,c,dyadicRat_cast]
  have hb (e : ℕ) : |b e-c e| ≤ (2:ℝ)⁻¹^L := by
    simpa only [b,c,scaleBump,Rat.cast_sub,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat] using
      bumpRat_error ((2:ℚ)^(e+3)*q-3) L
  have ha (e : ℕ) : |a e| ≤ 1 := by
    dsimp [a]
    cases approxCode e T with
    | none => simp [dyadicValue]
    | some k =>
      change |(2:ℝ)⁻¹^k| ≤ 1
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  rw [hc]
  calc
    _ ≤ |encodedSmooth (q:ℝ)-∑ e ∈ range N,a e*b e|+
        |(∑ e ∈ range N,a e*b e)-(∑ e ∈ range N,a e*c e)| := abs_sub_le _ _ _
    _ ≤ _ := by
      apply add_le_add (encodedSmooth_effective N T _)
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _e ∈ range N, (2:ℝ)⁻¹^L := by
          apply Finset.sum_le_sum
          intro e _
          rw [← mul_sub,abs_mul]
          exact (mul_le_mul (ha e) (hb e) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
        _ = _ := by simp

end MO243098
end

section
namespace MO243098

private theorem size_discount (b : ℕ) : (b:ℝ)*(2:ℝ)⁻¹^b ≤ 1 := by
  rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
  exact_mod_cast (show b < 2^b from Nat.lt_two_pow_self).le

theorem jetLipschitzBound_zero : jetLipschitzBound 0 = 128 := by
  norm_num [jetLipschitzBound,bumpJetBound,jetPolyBound,jetPoly,Finset.sum_range_succ,
    Polynomial.coeff_X_pow,Nat.factorial]

/-- A rational result at precision P from a single rational query to the real input name. -/
def smoothName (a : ℕ → ℚ) (P : ℕ) : ℚ :=
  let n := P+2
  smoothRat (a (n+128)) n n (n+n)

theorem smoothName_correct {x : ℝ} (a : ℕ → ℚ)
    (ha : ∀ j, |x-(a j:ℝ)| ≤ (2:ℝ)⁻¹^j) (P : ℕ) :
    |encodedSmooth x-(smoothName a P:ℝ)| ≤ (2:ℝ)⁻¹^P := by
  let n := P+2
  let K := 128
  let q := a (n+K)
  have hq : |x-(q:ℝ)| ≤ (2:ℝ)⁻¹^(n+K) := ha _
  have hl : |encodedSmooth x-encodedSmooth (q:ℝ)| ≤ (2:ℝ)⁻¹^n := by
    have h := encodedSmooth_jet_lipschitz 0 (q:ℝ) x
    simp only [iteratedDeriv_zero,jetLipschitzBound_zero] at h
    apply h.trans
    calc
      _ ≤ (K:ℝ)*(2:ℝ)⁻¹^(n+K) := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [pow_add]
        linarith [mul_le_mul_of_nonneg_left (size_discount K) (by positivity : (0:ℝ)≤(2:ℝ)⁻¹^n)]
  have ht := smoothRat_error q n n (n+n)
  have htail : (n:ℝ)*(2:ℝ)⁻¹^(n+n) ≤ (2:ℝ)⁻¹^n := by
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_left (size_discount n) (by positivity : (0:ℝ)≤(2:ℝ)⁻¹^n)]
  change |encodedSmooth x-(smoothRat q n n (n+n):ℝ)| ≤ _
  apply (abs_sub_le _ (encodedSmooth (q:ℝ)) _).trans
  have hscale : 4*(2:ℝ)⁻¹^n = (2:ℝ)⁻¹^P := by dsimp [n]; rw [pow_add]; ring
  linarith

end MO243098
end

section
open MeasureTheory Set Metric Bornology
open scoped ENNReal
noncomputable section
namespace MO243098



theorem affineValue_continuous (a : AffineCode) : Continuous (affineValue a) := by
  unfold affineValue
  fun_prop

theorem hingesValue_continuous (hs : List HingeCode) : Continuous (hingesValue hs) := by
  induction hs with
  | nil => exact (continuous_const (y := (0 : ℝ)) (X := Plane))
  | cons h hs ih =>
    have he : hingesValue (h :: hs) = fun z => coeffValue h.1 * max (affineValue h.2 z) 0 + hingesValue hs z :=
      by funext z; simp [hingesValue]
    rw [he]
    exact (continuous_const.mul ((affineValue_continuous _).max continuous_const)).add ih

theorem centerValue_continuous (c : CenterCode) : Continuous (centerValue c) := by
  have h := (affineValue_continuous c.2.1).add (hingesValue_continuous c.2.2)
  change Continuous (fun z => if c.1 then -(affineValue c.2.1 z + hingesValue c.2.2 z)
    else affineValue c.2.1 z + hingesValue c.2.2 z)
  by_cases hb : c.1 = true
  · simp only [hb, if_true]
    exact h.neg
  · simp only [hb]
    exact h



theorem radiusValue_nonneg (r : ℕ × ℕ) : 0 ≤ radiusValue r := by
  unfold radiusValue
  positivity

/-- Total interpretation; on admissible domains every code is a true Lp center. -/
def readCenter (D : Set Plane) (c : CenterCode) : Lp ℝ planeExponent (volume.restrict D) := by
  classical
  exact if h : MemLp (centerValue c) planeExponent (volume.restrict D) then
    h.toLp (centerValue c) else 0

theorem readCenter_eq {D : Set Plane} (ho : IsOpen D) (hd : IsBounded D) (c : CenterCode) :
    readCenter D c = planarCenter ho hd (centerValue_continuous c) := by
  classical
  simp [readCenter, planarCenter,planar_memLp ho hd (centerValue_continuous c) planeExponent]

theorem readCenter_ae {D : Set Plane} (ho : IsOpen D) (hd : IsBounded D) (c : CenterCode) :
    ⇑(readCenter D c) =ᵐ[volume.restrict D] centerValue c := by
  rw [readCenter_eq ho hd]
  exact MemLp.coeFn_toLp _

def readBall (D : Set Plane) (c : BallCode) : Set (Lp ℝ planeExponent (volume.restrict D)) :=
  closedBall (readCenter D c.1) (radiusValue c.2)

def Covers (D : Set Plane) (t : TripleCode) : Prop :=
  readBall D t.1 ⊆ interior (readBall D t.2.1 ∪ readBall D t.2.2)

end MO243098
end
end

section
open MeasureTheory Set Metric Bornology
noncomputable section
namespace MO243098

def intCoeff (a b : ℕ) : CoeffCode := (((a,b),0),0)
def shiftCoeff (k e : ℕ) : CoeffCode := (((0,k),7),e)
def hingeAt (k a b e : ℕ) : HingeCode :=
  (intCoeff a b,shiftCoeff k e,intCoeff 1 0,intCoeff 0 0)
def zeroCode : CenterCode := (false,(intCoeff 0 0,intCoeff 0 0,intCoeff 0 0),[])
def foldCode (neg : Bool) (e : ℕ) : CenterCode :=
  (neg,(intCoeff 4 0,intCoeff 1 0,intCoeff 0 0),
   [hingeAt 3 2 0 e,hingeAt 4 0 6 e,hingeAt 5 6 0 e,hingeAt 6 0 2 e])
def encodeCells (e : ℕ) : TripleCode :=
  ((zeroCode,1,0),(foldCode false e,2,0),(foldCode true e,2,0))

theorem computable_encodeCells : Computable encodeCells := by
  apply Primrec.to_comp
  unfold encodeCells foldCode hingeAt shiftCoeff
  repeat' first | exact Primrec.id | apply Primrec.const | apply Primrec.pair | apply Primrec.list_cons.comp

@[simp] theorem intCoeff_val (a b : ℕ) : coeffValue (intCoeff a b) = (a:ℝ)-b := by
  simp [coeffValue,intCoeff]

@[simp] theorem shiftCoeff_val (k e : ℕ) : coeffValue (shiftCoeff k e) = -((k:ℝ)*width e) := by
  simp [coeffValue,shiftCoeff,width]
  ring

theorem zeroCode_val (z : Plane) : centerValue zeroCode z = 0 := by
  simp [centerValue,zeroCode,affineValue,hingesValue]

theorem foldCode_val (neg : Bool) (e : ℕ) (z : Plane) :
    centerValue (foldCode neg e) z =
      (if neg then -(4+fold (width e) z.1) else 4+fold (width e) z.1) := by
  have h (x y : ℝ) : -y+x=x-y := by ring
  cases neg <;>
    simp [centerValue,foldCode,hingeAt,affineValue,hingesValue,fold,h] <;> ring

def foldedCenter (e : ℕ) (z : Plane) : ℝ := 4+fold (width e) z.1
theorem continuous_foldedCenter (e : ℕ) : Continuous (foldedCenter e) :=
  continuous_const.add ((continuous_fold _).comp continuous_fst)

theorem read_zeroCode {D : Set Plane} (ho : IsOpen D) (hd : IsBounded D) :
    readCenter D zeroCode = 0 := by
  apply Lp.ext
  filter_upwards [readCenter_ae ho hd zeroCode,Lp.coeFn_zero ℝ planeExponent (volume.restrict D)] with z h₁ h₂
  simp only [h₁,h₂,zeroCode_val,Pi.zero_apply]

theorem read_foldCode {D : Set Plane} (ho : IsOpen D) (hd : IsBounded D) (e : ℕ) :
    readCenter D (foldCode false e) = planarCenter ho hd (continuous_foldedCenter e) ∧
    readCenter D (foldCode true e) = -(planarCenter ho hd (continuous_foldedCenter e)) := by
  let b := planarCenter ho hd (continuous_foldedCenter e)
  have hb : ⇑b =ᵐ[volume.restrict D] foldedCenter e := MemLp.coeFn_toLp _
  constructor
  · apply Lp.ext
    filter_upwards [readCenter_ae ho hd (foldCode false e), hb] with z h₁ h₂
    exact (h₁.trans (foldCode_val false e z)).trans h₂.symm
  · apply Lp.ext
    filter_upwards [readCenter_ae ho hd (foldCode true e), hb, Lp.coeFn_neg b] with z h₁ h₂ h₃
    exact (h₁.trans (foldCode_val true e z)).trans ((congrArg Neg.neg h₂).symm.trans h₃.symm)

theorem encode_cover_iff {D : Set Plane} (ho : IsOpen D) (hd : IsBounded D) (e : ℕ) :
    Covers D (encodeCells e) ↔
      closedBall (0 : Lp ℝ planeExponent (volume.restrict D)) 1 ⊆
        interior (closedBall (planarCenter ho hd (continuous_foldedCenter e)) 2 ∪
          closedBall (-(planarCenter ho hd (continuous_foldedCenter e))) 2) := by
  obtain ⟨h₁,h₂⟩ := read_foldCode ho hd e
  simp [Covers,readBall,encodeCells,read_zeroCode ho hd,h₁,h₂,radiusValue]

end MO243098
end
end

section
open MeasureTheory Metric Set Bornology
open scoped ENNReal ContDiff
noncomputable section
namespace MO243098

def testCenter (e : ℕ) (z : Plane) : ℝ := 4+fold (width e) z.1

theorem testCenter_continuous (e : ℕ) : Continuous (testCenter e) :=
  continuous_const.add ((continuous_fold _).comp continuous_fst)

theorem testCenter_pos {k : ℝ} {g : ℝ → ℝ} {z : Plane}
    (hz : z∈verticalDomain (diskWidth k g)) (e : ℕ) : 0 < testCenter e z := by
  have hab : |z.1|<2 := by
    by_contra! h
    have hn := diskWidth_eq_zero k g h
    change z.1∈(univ : Set ℝ) ∧ z.2∈Ioo (-(diskWidth k g z.1/2)) (diskWidth k g z.1/2) at hz
    rw [hn] at hz
    obtain ⟨_,lo,hi⟩ := hz
    linarith
  let w := width e
  change 0<4+fold w z.1
  have hw : 0<w := width_pos e
  by_cases hi : z.1∈Ioo (3*w) (6*w)
  · by_cases h4 : z.1≤4*w
    · rw [fold_first hw.le hi.1.le h4]; linarith [hi.1]
    · by_cases h5 : z.1≤5*w
      · rw [fold_middle hw.le (le_of_not_ge h4) h5]; linarith
      · rw [fold_last hw.le (le_of_not_ge h5) hi.2.le]; linarith
  · rw [fold_outside hw.le hi]
    linarith [(abs_lt.mp hab).1]

theorem diskWidth_compact (k : ℝ) (g : ℝ → ℝ) : HasCompactSupport (diskWidth k g) := by
  apply HasCompactSupport.intro' (K := Icc (-2:ℝ) 2) isCompact_Icc isClosed_Icc
  intro x hx
  apply diskWidth_eq_zero
  contrapose! hx
  exact ⟨(abs_lt.mp hx).1.le,(abs_lt.mp hx).2.le⟩

def calibratedDomain (g : ℝ → ℝ) : Set Plane :=
  verticalDomain (diskWidth (calibration (diskWidth 1 g)) g)

/-- A single smooth planar disk realizes the complement of any given set
of indices using rational piecewise affine centers and radii one and two. -/
theorem realize_mask (H : ℕ → Prop) (g : ℝ → ℝ) (hsm : ContDiff ℝ ∞ g)
    (hgn : ∀ x, 0≤g x)
    (hcode : ∀ e x, x ∈ Ioo (3*width e) (6*width e) →
      (0<g x ↔ H e ∧ x ∈ Ioo (3*width e) (4*width e))) :
    let D := calibratedDomain g
    ∃ (ho : IsOpen D) (hd : IsBounded D),
      IsConnected D ∧ DomainSmoothWitness D ∧ ∀ e,
      (closedBall (0 : Lp ℝ planeExponent (volume.restrict D)) 1 ⊆
        interior (closedBall (planarCenter ho hd (testCenter_continuous e)) 2 ∪
          closedBall (-planarCenter ho hd (testCenter_continuous e)) 2)) ↔ ¬H e := by
  let W := diskWidth 1 g
  have hW : Continuous W := diskWidth_continuous 1 hsm
  have hc : HasCompactSupport W := diskWidth_compact 1 g
  have hWn : ∀ x,0≤W x := diskWidth_nonneg (by norm_num) hgn
  have hW0 : 0<W 0 := by
    change 0<diskWidth 1 g 0
    rw [diskWidth_on (by constructor <;> norm_num : (0:ℝ)∈Icc 0 1)]
    linarith [hgn 0]
  have hm := referenceMoment_pos hW hc hWn hW0
  let s := calibration W
  have hs : 0<s := calibration_pos hm
  let D := calibratedDomain g
  have ho : IsOpen D := diskDomain_open s hsm
  have hd : IsBounded D := diskDomain_bounded hs hgn hsm
  have hconn : IsConnected D := diskDomain_connected hs hgn hsm
  refine ⟨ho,hd,hconn,diskDomain_smooth hs hgn hsm,?_⟩
  intro e
  rw [planar_two_balls_iff ho hconn.nonempty hd (testCenter_continuous e)
    (fun z hz => testCenter_pos hz e)]
  have hscale : diskWidth s g = fun x => s*W x := by
    simpa only [mul_one] using (diskWidth_scale s 1 g).symm
  have hplateau (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : W x=1*(1+g x) := diskWidth_on hx
  have he := global_excess hW hc hsm.continuous profile_continuous 1 hplateau e
  have sign := momentSign hsm.continuous hgn profile_continuous profile_strict hcode e
  have hmass : (∫ z in D, |testCenter e z| ^ (3/2:ℝ)) =
      s*(∫ x, W x * powerProfile (fold (width e) x)) := by
    change (∫ z in verticalDomain (diskWidth s g), powerProfile (fold (width e) z.1))=_
    rw [integral_verticalDomain (f := fun x => powerProfile (fold (width e) x)) (diskWidth_continuous s hsm).measurable
      (diskWidth_nonneg hs hgn) (profile_continuous.comp (continuous_fold _)).measurable,hscale]
    simp only [mul_assoc]
    exact integral_const_mul _ _
  rw [hmass]
  have hbase := calibrated_reference hm
  change s*(∫ x, W x*powerProfile x)=(2:ℝ)^(3/2:ℝ)-1 at hbase
  constructor
  · intro h hh
    have hx := mul_pos hs (sign.1 hh)
    nlinarith [congrArg (s * ·) he]
  · intro hh
    have hx := sign.2 hh
    rw [hx,mul_zero] at he
    have eq := sub_eq_zero.mp he
    rw [eq,hbase]
    linarith

theorem geometric_realization (H : ℕ → Prop) :
    ∃ (D : Set Plane) (ho : IsOpen D) (hd : IsBounded D),
      IsConnected D ∧ DomainSmoothWitness D ∧ ∀ e,
      (closedBall (0 : Lp ℝ planeExponent (volume.restrict D)) 1 ⊆
        interior (closedBall (planarCenter ho hd (testCenter_continuous e)) 2 ∪
          closedBall (-planarCenter ho hd (testCenter_continuous e)) 2)) ↔ ¬H e := by
  obtain ⟨g,hsm,hb,hcode⟩ := exists_encoding H
  exact ⟨calibratedDomain g, realize_mask H g hsm (fun x => (hb x).1) hcode⟩

end MO243098
end
end

section
open MeasureTheory Metric Set Bornology
open scoped ContDiff
noncomputable section
namespace MO243098

/-- The calibrated domain uses the single explicitly approximable bump series. -/
def fixedDomain : Set Plane :=
  calibratedDomain encodedSmooth

theorem fixedDomain_reduction :
    IsOpen fixedDomain ∧ IsBounded fixedDomain ∧ IsConnected fixedDomain ∧
      DomainSmoothWitness fixedDomain ∧ (∀ e, Covers fixedDomain (encodeCells e) ↔ ¬ Halts e) ∧
      ((fun e : ℕ => ¬ Halts e) ≤₀ Covers fixedDomain) ∧ ¬ REPred (Covers fixedDomain) ∧
      ¬ ComputablePred (Covers fixedDomain) := by
  let D := fixedDomain
  obtain ⟨ho, hd, hc, hs, hcover⟩ := realize_mask Halts encodedSmooth
    encodedSmooth_contDiff (fun x => (encodedSmooth_bounds x).1) encodedSmooth_encodes
  have he (e : ℕ) : Covers D (encodeCells e) ↔ ¬ Halts e :=
    (encode_cover_iff ho hd e).trans (hcover e)
  refine ⟨ho,hd,hc,hs,he,?_⟩
  exact reduction_via_amplitude encodeCells computable_encodeCells (Covers D)
    (fun e => (he e).trans (amplitude_zero_iff e).symm)

end MO243098
end
end

section
open MeasureTheory Set Metric Bornology
open scoped ENNReal ContDiff
noncomputable section
namespace MO243098

theorem localSmooth_of_diskWitness {D : Set Plane} (h : DomainSmoothWitness D) :
    SmoothBoundary (modelData .plane) D := by
  obtain ⟨F,G,hF,hG,hGF,hFG,hD⟩ := h
  intro z _
  refine ⟨univ,univ,G,F,mem_univ _,isOpen_univ,isOpen_univ,
    fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun x _ => hFG x,
    fun x _ => hGF x,hG.contDiffOn,hF.contDiffOn,?_⟩
  intro x _
  rw [hD]
  change (x ∈ F '' radiusTwoDisk ↔ G x ∈ radiusTwoDisk)
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [hGF y] using hy
  · intro hx
    exact ⟨G x,hx,hFG x⟩

theorem planeExponent_computable : ComputableExponent planeExponent.toReal := by
  refine ⟨fun _ => (((3,0),1),0),Computable.const _,fun n => ?_⟩
  rw [planeExponent_real]
  norm_num [coeffValue]

theorem genericValue_zero (c : CenterCode) (z : Plane) :
    genericValue (modelData .plane) c 0 z = centerValue c z := by
  simp [modelData,genericValue]

theorem genericBall_zero (D : Set Plane) (b : BallCode) :
    genericBall (modelData .plane) D planeExponent b 0 = readBall D b := by
  classical
  have hf : genericValue (modelData .plane) b.1 0 = centerValue b.1 :=
    funext (genericValue_zero b.1)
  simp only [genericBall,readBall,readCenter,hf]
  rfl

def embedTriple (t : TripleCode) : GeneralCode := (t,0,0,0)

theorem computable_embedTriple : Computable embedTriple :=
  Computable.id.pair (Computable.const _)

theorem embedTriple_covers (D : Set Plane) (t : TripleCode) :
    GeneralCovers (modelData .plane) D planeExponent (embedTriple t) ↔ Covers D t := by
  simp only [GeneralCovers,embedTriple,genericBall_zero,Covers]
  exact Iff.rfl

theorem general_fixed_reduction :
    ((fun e : ℕ => ¬ Halts e) ≤₀ GeneralCovers (modelData .plane) fixedDomain planeExponent) ∧
    ¬REPred (GeneralCovers (modelData .plane) fixedDomain planeExponent) ∧
    ¬ComputablePred (GeneralCovers (modelData .plane) fixedDomain planeExponent) := by
  obtain ⟨_,_,_,_,h,_,_,_⟩ := fixedDomain_reduction
  exact reduction_via_amplitude (embedTriple ∘ encodeCells)
    (computable_embedTriple.comp computable_encodeCells) _
    (fun e => ((embedTriple_covers _ _).trans (h e)).trans (amplitude_zero_iff e).symm)

theorem universalRE_false : ¬UniversalRE := by
  intro h
  obtain ⟨ho,hd,_,hs,_,_,_,_⟩ := fixedDomain_reduction
  have hp : 1<planeExponent := by
    by_contra! hn
    have ht := ENNReal.toReal_mono (b:=1) (by simp) hn
    rw [planeExponent_real,ENNReal.toReal_one] at ht
    linarith
  have ht : planeExponent≠⊤ := by
    intro ht
    have he := planeExponent_real
    rw [ht,ENNReal.toReal_top] at he
    norm_num at he
  exact general_fixed_reduction.2.1
    (h .plane fixedDomain ho hd (localSmooth_of_diskWitness hs) planeExponent hp ht planeExponent_computable)

end MO243098
end
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243098.main) :=
  MO243098.universalRE_false

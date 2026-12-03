import OMAStatements.S_mo_306326
import Mathlib

/-!
# Regular critical polygons on the sphere

Source: un umile appassionato, MathOverflow question 306326
https://mathoverflow.net/questions/306326

Formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- Harmonic
section
open scoped ContDiff
namespace MO306326

/-- A second derivative at x, with a differentiable primitive for the first jet. -/
def Twice (f : ℝ → ℝ) (x r : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ t, HasDerivAt f (g t) t) ∧ HasDerivAt g r x

structure WeakHarmonic (d : ℕ) (f : ℝ → ℝ → ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
  homogeneous : ∀ t x y z, f (t*x) (t*y) (t*z) = t^d * f x y z
  laplace : ∀ x y z, ∃ u v w : ℝ, Twice (fun t => f t y z) x u ∧
    Twice (fun t => f x t z) y v ∧ Twice (fun t => f x y t) z w ∧ u+v+w=0

def Harmonic (d : ℕ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  WeakHarmonic d f ∧ f ≠ 0

theorem Twice.eq {f : ℝ → ℝ} {x r : ℝ} (h : Twice f x r) : deriv (deriv f) x = r := by
  obtain ⟨g,hg,hd⟩ := h
  rw [show deriv f = g from funext fun t => (hg t).deriv]
  exact hd.deriv

theorem WeakHarmonic.laplace_zero {d f} (h : WeakHarmonic d f) (x y z : ℝ) :
    deriv (deriv (fun t => f t y z)) x + deriv (deriv (fun t => f x t z)) y +
      deriv (deriv (fun t => f x y t)) z = 0 := by
  obtain ⟨u,v,w,hu,hv,hw,he⟩ := h.laplace x y z
  rwa [hu.eq,hv.eq,hw.eq]

theorem Twice.add {f g : ℝ → ℝ} {x r s : ℝ} (h : Twice f x r) (k : Twice g x s) :
    Twice (fun t => f t + g t) x (r+s) := by
  obtain ⟨u,hu,du⟩ := h
  obtain ⟨v,hv,dv⟩ := k
  exact ⟨fun t => u t + v t, fun t => (hu t).add (hv t), du.add dv⟩

theorem Twice.scale {f : ℝ → ℝ} {x r : ℝ} (h : Twice f x r) (c : ℝ) :
    Twice (fun t => c*f t) x (c*r) := by
  obtain ⟨u,hu,du⟩ := h
  exact ⟨fun t => c*u t, fun t => (hu t).const_mul c, du.const_mul c⟩

theorem WeakHarmonic.add {d f g} (h : WeakHarmonic d f) (k : WeakHarmonic d g) :
    WeakHarmonic d (fun x y z => f x y z + g x y z) := by
  refine ⟨h.smooth.add k.smooth,fun t x y z => ?_,fun x y z => ?_⟩
  · rw [h.homogeneous,k.homogeneous,mul_add]
  · obtain ⟨u,v,w,hu,hv,hw,he⟩ := h.laplace x y z
    obtain ⟨a,b,c,ha,hb,hc,hg⟩ := k.laplace x y z
    exact ⟨_,_,_,hu.add ha,hv.add hb,hw.add hc,by linarith⟩

theorem WeakHarmonic.scale {d f} (h : WeakHarmonic d f) (r : ℝ) :
    WeakHarmonic d (fun x y z => r * f x y z) := by
  refine ⟨contDiff_const.mul h.smooth,fun t x y z => ?_,fun x y z => ?_⟩
  · rw [h.homogeneous]; ring
  · obtain ⟨u,v,w,hu,hv,hw,he⟩ := h.laplace x y z
    exact ⟨_,_,_,hu.scale r,hv.scale r,hw.scale r,by linear_combination r*he⟩

theorem harmonic_zero (d : ℕ) : WeakHarmonic d (fun _ _ _ => 0) := by
  have hz (x : ℝ) : Twice (fun _ => 0) x 0 :=
    ⟨fun _ => 0,fun _ => hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  exact ⟨contDiff_const,by simp,fun x y z => ⟨_,_,_,hz x,hz y,hz z,by norm_num⟩⟩

theorem harmonic_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ → ℝ → ℝ) (hf : ∀ i ∈ s, WeakHarmonic d (f i)) :
    WeakHarmonic d (fun x y z => ∑ i ∈ s, f i x y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using harmonic_zero d
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

private theorem line_power (d : ℕ) (F : ℂ → ℂ) (a : ℂ)
    (hd : ∀ t, HasDerivAt F a t) (x : ℝ) :
    Twice (fun t => (F t ^ d).re) x
      (((d:ℂ) * ((d-1 : ℕ):ℂ) * F x ^ (d-1-1)) * a^2).re := by
  refine ⟨fun t => ((d:ℂ) * F t ^ (d-1) * a).re,fun t => ?_,?_⟩
  · exact ((hd t).pow d).real_of_complex
  · have he := (((hd x).pow (d-1)).const_mul (d:ℂ)).mul_const a
    rw [show (d:ℂ) * ((d-1 : ℕ):ℂ) * F x ^ (d-1-1) * a^2 =
      (d:ℂ) * (((d-1 : ℕ):ℂ) * F x ^ (d-1-1) * a) * a by ring]
    exact he.real_of_complex

theorem harmonic_power (d : ℕ) (a b c : ℂ) (h : a^2+b^2+c^2=0) :
    WeakHarmonic d (fun x y z => ((a*x+b*y+c*z)^d).re) := by
  constructor
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      Complex.reCLM ((a * Complex.ofRealCLM p.1 + b * Complex.ofRealCLM p.2.1 +
        c * Complex.ofRealCLM p.2.2)^d))
    fun_prop
  · intro t x y z
    push_cast
    rw [show a * ((t:ℂ) * x) + b * ((t:ℂ) * y) + c * ((t:ℂ) * z) =
      (t:ℂ) * (a*x+b*y+c*z) by ring, mul_pow, ← Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · intro x y z
    have hx := line_power d (fun t => a*t+b*y+c*z) a (by
      intro t
      simpa using ((((hasDerivAt_id' t).const_mul a).add_const (b*y)).add_const (c*z))) x
    have hy := line_power d (fun t => a*x+b*t+c*z) b (by
      intro t
      simpa using ((((hasDerivAt_id' t).const_mul b).const_add (a*x)).add_const (c*z))) y
    have hz := line_power d (fun t => a*x+b*y+c*t) c (by
      intro t
      simpa using (((hasDerivAt_id' t).const_mul c).const_add (a*x+b*y))) z
    refine ⟨_,_,_,hx,hy,hz,?_⟩
    rw [← Complex.add_re, ← Complex.add_re, ← mul_add, ← mul_add, h, mul_zero]
    rfl

end MO306326
end

-- Orbit
section
open Real
noncomputable section
namespace MO306326

def cycle (d : ℕ) (f : ℝ → ℝ) (u : ℝ) :=
  ∑ j ∈ Finset.range d, f (u+j*(2*π/d))

theorem cycle_period {d : ℕ} (hd : 0 < d) (f : ℝ → ℝ)
    (hf : Function.Periodic f (2*π)) :
    Function.Periodic (cycle d f) (2*π/d) := by
  intro u
  let g := fun j : ℕ => f (u+j*(2*π/d))
  have he := Finset.sum_range_succ g d
  rw [Finset.sum_range_succ'] at he
  have hend : g d = g 0 := by
    have hp : (d:ℝ) ≠ 0 := by positivity
    simp only [g,Nat.cast_zero,zero_mul,add_zero]
    rw [show (d:ℝ)*(2*π/d) = 2*π by field_simp]
    exact hf u
  rw [hend] at he
  refine Eq.trans ?_ (add_right_cancel he)
  apply Finset.sum_congr rfl
  intro j _
  unfold g
  push_cast
  congr 1
  ring

def wave (d : ℕ) (t u : ℝ) : ℝ :=
  (((cos t : ℂ) + Complex.I * ((sin t * cos u : ℝ) : ℂ))^d).re

def beam (d : ℕ) (v x y z : ℝ) : ℝ :=
  ((Complex.I * (cos v : ℂ) * x + Complex.I * (sin v : ℂ) * y + (1:ℂ)*z)^d).re

def B (d : ℕ) (x y z : ℝ) : ℝ :=
  (∑ j ∈ Finset.range d, beam d (-(j*(2*π/d))) x y z) +
  ∑ j ∈ Finset.range d, beam d (j*(2*π/d)) x y z

theorem beam_wave (d : ℕ) (t u v : ℝ) :
    beam d v (sin t*cos u) (sin t*sin u) (cos t) = wave d t (u-v) := by
  unfold beam wave
  rw [cos_sub]
  push_cast
  congr 2
  ring

theorem B_wave (d : ℕ) (t u : ℝ) :
    B d (sin t*cos u) (sin t*sin u) (cos t) =
      cycle d (wave d t) u + cycle d (wave d t) (-u) := by
  unfold B cycle
  simp_rw [beam_wave,sub_neg_eq_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold wave
  rw [show -u+(j:ℝ)*(2*π/d) = -(u-j*(2*π/d)) by ring,cos_neg]

theorem wave_period {d : ℕ} (hd : 0 < d) (t : ℝ) :
    Function.Periodic (cycle d (wave d t)) (2*π/d) := by
  apply cycle_period hd
  intro u
  simp only [wave,cos_add_two_pi]

theorem B_pole (d : ℕ) : B d 0 0 1 = 2*(d:ℝ) := by
  simp [B,beam,two_mul]

theorem stationary_symm {f : ℝ → ℝ} {u : ℝ} (hf : DifferentiableAt ℝ f u)
    (he : ∀ v, f (u+v) = f (u-v)) : HasDerivAt f 0 u := by
  have hp := hf.hasDerivAt
  have h1 : HasDerivAt (fun v => f (u+v)) (deriv f u) 0 := by
    simpa [Function.comp_def] using (show HasDerivAt f (deriv f u) (u+0) by simpa using hp).comp 0
      ((hasDerivAt_id' (0:ℝ)).const_add u)
  have h2 : HasDerivAt (fun v => f (u-v)) (-(deriv f u)) 0 := by
    simpa [Function.comp_def] using (show HasDerivAt f (deriv f u) (u-0) by simpa using hp).comp 0
      ((hasDerivAt_id' (0:ℝ)).const_sub u)
  rw [funext he] at h1
  have h := h1.unique h2
  rwa [show (0:ℝ) = deriv f u by linarith]
end MO306326
end
end

-- Sphere
section
open Real
noncomputable section
namespace MO306326

def point (t u : ℝ) : ℝ × ℝ × ℝ := (sin t*cos u,sin t*sin u,cos t)

def angle (d : ℕ) (j : ℤ) : ℝ := 2*π*j/d

def A (d : ℕ) (p : ℝ × ℝ × ℝ) : ℝ := (((p.1:ℂ)+(p.2.1:ℂ)*Complex.I)^d).re

theorem point_unit (t u : ℝ) :
    (point t u).1^2+(point t u).2.1^2+(point t u).2.2^2=1 := by
  simp only [point,mul_pow]
  nlinarith [sin_sq_add_cos_sq t,congrArg (fun r : ℝ => sin t ^ 2 * r) (sin_sq_add_cos_sq u)]

theorem A_point (d : ℕ) (t u : ℝ) :
    A d (point t u) = sin t ^ d * cos ((d:ℝ)*u) := by
  have he : ((point t u).1:ℂ) + ((point t u).2.1:ℂ)*Complex.I =
      (sin t : ℂ) * Complex.exp (u*Complex.I) := by
    rw [Complex.exp_mul_I]
    simp only [point,Complex.ofReal_mul,Complex.ofReal_sin,Complex.ofReal_cos]
    ring
  unfold A
  rw [he,mul_pow,← Complex.exp_nat_mul,← mul_assoc]
  rw [← Complex.ofReal_pow,show (d:ℂ)*u=((d*u:ℝ):ℂ) by push_cast; rfl]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero]

private theorem small_angle (d : ℕ) (hd : 0<d) :
    0 < 1/(2*(d:ℝ)^2) ∧ 1/(2*(d:ℝ)^2) < 1/(d:ℝ)^2 ∧ 1/(d:ℝ)^2 < π := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨by positivity,by field_simp; linarith,?_⟩
  exact lt_of_le_of_lt ((div_le_one (by positivity)).mpr (by nlinarith)) (by linarith [pi_gt_three])

theorem point_cap (d : ℕ) (hd : 0<d) (u : ℝ) :
    cos (1/(d:ℝ)^2)<(point (1/(2*(d:ℝ)^2)) u).2.2 := by
  obtain ⟨ha,hb,hc⟩ := small_angle d hd
  exact cos_lt_cos_of_nonneg_of_le_pi ha.le hc.le hb

private theorem point_angle_ne {t u v : ℝ} (ht : sin t ≠ 0) (hu : u<v) (hv : v-u<2*π) :
    point t u ≠ point t v := by
  intro he
  have hx : cos u = cos v := mul_left_cancel₀ ht (congrArg Prod.fst he)
  have hy : sin u = sin v := mul_left_cancel₀ ht (congrArg (fun p => p.2.1) he)
  have hc : cos (v-u)=1 := by
    rw [cos_sub,hx,hy]
    nlinarith [sin_sq_add_cos_sq v]
  have hp := sin_pos_of_pos_of_lt_pi (by linarith : 0<(v-u)/2) (by linarith)
  have hh := cos_two_mul ((v-u)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),hc] at hh
  nlinarith [sin_sq_add_cos_sq ((v-u)/2)]

theorem point_cap_small (d : ℕ) (hd : 0<d) (t : ℝ) (ht : 0<t)
    (hu : t≤1/(2*(d:ℝ)^2)) (u : ℝ) :
    cos (1/(d:ℝ)^2) < (point t u).2.2 := by
  obtain ⟨_,hb,hc⟩ := small_angle d hd
  exact cos_lt_cos_of_nonneg_of_le_pi ht.le hc.le (hu.trans_lt hb)

theorem point_injective_small (d : ℕ) (hd : 0<d) (t : ℝ) (ht : 0<t)
    (hu : t≤1/(2*(d:ℝ)^2)) :
    Function.Injective (fun j : Fin d => point t (angle d j.val)) := by
  obtain ⟨_,hb,hc⟩ := small_angle d hd
  have hs := (sin_pos_of_pos_of_lt_pi ht (hu.trans_lt (hb.trans hc))).ne'
  have ne (i j : Fin d) (hij : i<j) :
      point t (angle d i.val) ≠ point t (angle d j.val) := by
    have h₁ : (i.val:ℝ)<j.val := by exact_mod_cast hij
    have h₂ : (j.val:ℝ)<d := by exact_mod_cast j.isLt
    have h₃ : (0:ℝ) < d := by positivity
    apply point_angle_ne hs
    · unfold angle
      push_cast
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h₁ (by positivity)) h₃
    · unfold angle
      push_cast
      rw [← sub_div,div_lt_iff₀ h₃,← mul_sub]
      exact mul_lt_mul_of_pos_left (by linarith [Nat.cast_nonneg (α:=ℝ) i.val]) (by positivity)
  intro i j h
  exact le_antisymm (le_of_not_gt fun h' => ne j i h' h.symm) (le_of_not_gt fun h' => ne i j h' h)

theorem point_injective (d : ℕ) (hd : 0<d) :
    Function.Injective (fun j : Fin d => point (1/(2*(d:ℝ)^2)) (angle d j.val)) :=
  point_injective_small d hd _ (small_angle d hd).1 le_rfl

end MO306326
end
end

-- Modes
section
open Real
noncomputable section
namespace MO306326

theorem weakA (d : ℕ) : WeakHarmonic d (fun x y z => A d (x,y,z)) := by
  simpa only [A,one_mul,zero_mul,add_zero,mul_comm Complex.I] using
    harmonic_power d 1 Complex.I 0 (by simp [Complex.I_sq])

theorem weakBeam (d : ℕ) (v : ℝ) : WeakHarmonic d (beam d v) := by
  apply harmonic_power d (Complex.I * (cos v : ℂ)) (Complex.I * (sin v : ℂ)) 1
  have he : (sin v : ℂ)^2 + (cos v : ℂ)^2 = 1 := by exact_mod_cast sin_sq_add_cos_sq v
  rw [mul_pow, mul_pow, Complex.I_sq]
  linear_combination -he

theorem weakB (d : ℕ) : WeakHarmonic d (B d) := by
  exact (harmonic_sum (Finset.range d) (fun j => beam d (-(j*(2*π/d))))
    (fun _ _ => weakBeam _ _)).add
    (harmonic_sum (Finset.range d) (fun j => beam d (j*(2*π/d))) (fun _ _ => weakBeam _ _))

def polar (f : ℝ → ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  f (point t u).1 (point t u).2.1 (point t u).2.2

theorem WeakHarmonic.polar_diff {d f} (hf : WeakHarmonic d f) (t u : ℝ) :
    DifferentiableAt ℝ (fun s => polar f s u) t ∧
    DifferentiableAt ℝ (fun v => polar f t v) u := by
  have h := hf.smooth.differentiable (by simp)
  have ht : DifferentiableAt ℝ (fun s => point s u) t := by unfold point; fun_prop
  have hu : DifferentiableAt ℝ (fun v => point t v) u := by unfold point; fun_prop
  exact ⟨(h _).comp t ht, (h _).comp u hu⟩

end MO306326
end
end

-- Cluster
section
open Real
noncomputable section
namespace MO306326

def mix (d : ℕ) (a b x y z : ℝ) :=
  a * A d (x,y,z) + b * B d x y z

theorem weak_mix (d : ℕ) (a b : ℝ) : WeakHarmonic d (mix d a b) :=
  ((weakA d).scale a).add ((weakB d).scale b)

theorem mix_nonzero {d : ℕ} (hd : 0 < d) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    mix d a b ≠ 0 := by
  intro he
  have hp := congrFun (congrFun (congrFun he 0) 0) 1
  have hx := congrFun (congrFun (congrFun he 1) 0) 0
  have hb : b = 0 := by
    simpa [mix,A,B_pole,zero_pow hd.ne',hd.ne'] using hp
  have ha : a = 0 := by simpa [mix,A,hb] using hx
  exact h.elim (fun hn => hn ha) (fun hn => hn hb)

theorem mix_eval (d : ℕ) (a b t u : ℝ) :
    polar (mix d a b) t u =
      a * (sin t ^ d * cos ((d:ℝ)*u)) +
      b * (cycle d (wave d t) u + cycle d (wave d t) (-u)) := by
  change a * A d (point t u) + b * B d (sin t*cos u) (sin t*sin u) (cos t) = _
  rw [A_point,B_wave]

theorem mix_shift {d : ℕ} (hd : 0 < d) (a b t : ℝ) (j : ℕ) (u : ℝ) :
    polar (mix d a b) t (angle d j + u) = polar (mix d a b) t u := by
  have hp : (d:ℝ) ≠ 0 := by positivity
  have h := (wave_period hd t).nat_mul j
  have ha : angle d j = (j:ℝ)*(2*π/d) := by unfold angle; push_cast; ring
  rw [mix_eval,mix_eval,ha,add_comm ((j:ℝ)*_),h u,
    show -(u + (j:ℝ)*(2*π/d)) = -u - (j:ℝ)*(2*π/d) by ring,h.sub_eq,
    show (d:ℝ)*(u+j*(2*π/d)) = d*u+j*(2*π) by field_simp,
    cos_add_nat_mul_two_pi]

theorem mix_angular {d : ℕ} (hd : 0 < d) (a b t : ℝ) (j : ℕ) :
    HasDerivAt (polar (mix d a b) t) 0 (angle d j) := by
  apply stationary_symm ((weak_mix d a b).polar_diff t _).2
  intro v
  rw [sub_eq_add_neg,mix_shift hd,mix_shift hd,mix_eval,mix_eval,mul_neg,cos_neg,neg_neg]
  ring

theorem choose_mix {d : ℕ} (hd : 0 < d) (t : ℝ) :
    ∃ a b : ℝ, Harmonic d (mix d a b) ∧
      HasDerivAt (fun s => polar (mix d a b) s 0) 0 t := by
  let f := fun s => polar (fun x y z => A d (x,y,z)) s 0
  let g := fun s => polar (B d) s 0
  have hf : HasDerivAt f (deriv f t) t := ((weakA d).polar_diff t 0).1.hasDerivAt
  have hg : HasDerivAt g (deriv g t) t := ((weakB d).polar_diff t 0).1.hasDerivAt
  obtain ⟨a,b,hn,hz⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a*deriv f t + b*deriv g t = 0 := by
    by_cases h : deriv f t = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [h]⟩
    · exact ⟨-(deriv g t),deriv f t,Or.inr h,by ring⟩
  refine ⟨a,b,⟨weak_mix _ _ _,mix_nonzero hd hn⟩,?_⟩
  have hh := (hf.const_mul a).add (hg.const_mul b)
  rw [hz] at hh
  exact hh

theorem regular_cluster (d : ℕ) (hd : 0 < d) (t : ℝ) (ht : 0 < t)
    (hu : t ≤ 1/(2*(d:ℝ)^2)) :
    ∃ f : ℝ → ℝ → ℝ → ℝ, Harmonic d f ∧
      Function.Injective (fun j : Fin d => point t (angle d j.val)) ∧
      ∀ j : Fin d, let u := angle d j.val
        (point t u).1^2+(point t u).2.1^2+(point t u).2.2^2=1 ∧
        cos (1/(d:ℝ)^2) < (point t u).2.2 ∧
        HasDerivAt (fun s => polar f s u) 0 t ∧
        HasDerivAt (polar f t) 0 u := by
  obtain ⟨a,b,hf,hr⟩ := choose_mix hd t
  refine ⟨mix d a b,hf,point_injective_small d hd t ht hu,fun j =>
    ⟨point_unit _ _,point_cap_small d hd t ht hu _,?_,mix_angular hd a b t j.val⟩⟩
  have he : (fun s => polar (mix d a b) s (angle d j.val)) =
      (fun s => polar (mix d a b) s 0) := by
    funext s
    simpa using mix_shift hd a b s j.val 0
  rw [he]
  exact hr

end MO306326
end
end

-- Package
section
theorem OMA.solution : type_of% @OMA.S_mo_306326.main := by
  intro d hd t ht hu
  obtain ⟨f, ⟨hf, hn⟩, hi, hp⟩ := MO306326.regular_cluster d hd t ht hu
  exact ⟨f, ⟨hn, hf.smooth, hf.homogeneous, hf.laplace_zero⟩, hi, hp⟩
end

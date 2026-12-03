import OMAStatements.S_mo_498443
import Mathlib

/-!
# A zero-free entire characteristic function which is not quasi-infinitely divisible

Source: Derivative, MathOverflow question 498443
https://mathoverflow.net/questions/498443

The statement is @TannerHurst’s original contribution in upstream PR #149058.
Proof and additional formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- Candidate
section
namespace MO498443

noncomputable def candidate (L t : ℝ) : ℂ :=
  Complex.exp (L * (Complex.exp (-(t : ℂ)^2/2)-1) - (t : ℂ)^4)

end MO498443
end

-- Double
section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
namespace MO498443

private theorem re_defect (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    1 - (charFun μ (2*t)).re ≤ 4 * (1 - (charFun μ t).re) := by
  let f := fun (s x : ℝ) => Complex.exp ((s:ℂ)*x*Complex.I)
  have hi : ∀ s, Integrable (f s) μ := by
    intro s
    apply Integrable.of_bound (by unfold f; fun_prop) 1
    filter_upwards with x
    simp [f,Complex.norm_exp]
  have hd : ∀ s, Integrable (fun x => 1-(f s x).re) μ :=
    fun s => (integrable_const _).sub (hi s).re
  have he : ∀ s, 1-(charFun μ s).re = ∫ x, 1-(f s x).re ∂μ := by
    intro s
    have hi' : Integrable (fun x => (f s x).re) μ := (hi s).re
    rw [integral_sub (integrable_const _) hi',charFun_apply_real]
    have H : (∫ x, (f s x).re ∂μ) = (∫ x, f s x ∂μ).re := integral_re (hi s)
    rw [H]
    simp [f]
  rw [he,he,← integral_const_mul]
  apply integral_mono (hd _) ((hd _).const_mul _)
  intro x
  simp [f,Complex.exp_re,mul_assoc,Real.cos_two_mul]
  nlinarith [sq_nonneg (Real.cos (t*x)-1)]

theorem square_defect (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    1 - ‖charFun μ (2*t)‖^2 ≤ 4 * (1 - ‖charFun μ t‖^2) := by
  let ν := μ.map ((-1:ℝ) • ·)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
  have he : ∀ s, (charFun (μ.conv ν) s).re = ‖charFun μ s‖^2 := by
    intro s
    rw [charFun_conv]
    unfold ν
    rw [charFun_map_smul,neg_one_smul,charFun_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rw [← he,← he]
  exact re_defect _ _

private theorem root_limit (a : ℝ) :
    Tendsto (fun n : ℕ => (n+1:ℝ) * (Real.exp (a/(n+1:ℝ))-1)) atTop (𝓝 a) := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (a*x)) a 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul a).exp
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall (fun n => show (1:ℝ)/(n+1) ≠ 0 by positivity)⟩
  simpa [Function.comp_def,div_eq_mul_inv] using h.tendsto_slope_zero.comp ht

private theorem root_power (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Real.exp (Real.log a/(n+1:ℝ)) ^ (n+1) = a := by
  rw [← Real.exp_nat_mul,Nat.cast_succ,mul_div_cancel₀ _ (by positivity : (n+1:ℝ) ≠ 0),Real.exp_log ha]

theorem defect_power {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n : ℕ, ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x^(n+1)=a ∧ y^(n+1)=b ∧ 1-y ≤ 4*(1-x)) :
    a^4 ≤ b := by
  rcases ha.eq_or_lt with he|ha
  · simpa [← he] using hb
  by_contra! hlt
  obtain ⟨c,hbc,hca⟩ := exists_between hlt
  have hc := hb.trans_lt hbc
  have hlog : 4 * Real.log a ≤ Real.log c := by
    apply le_of_tendsto_of_tendsto' ((root_limit (Real.log a)).const_mul 4) (root_limit (Real.log c))
    intro n
    obtain ⟨x,y,hx,hy,ex,ey,hd⟩ := h n
    have Hx := (pow_left_inj₀ hx (Real.exp_pos _).le (Nat.succ_ne_zero n)).mp
      (ex.trans (root_power a ha n).symm)
    have Hy : y ≤ Real.exp (Real.log c/(n+1:ℝ)) := by
      by_contra! h'
      exact (not_le_of_gt (pow_lt_pow_left₀ h' (Real.exp_pos _).le (Nat.succ_ne_zero n)))
        (by rw [ey,root_power c hc];exact hbc.le)
    rw [← Hx]
    nlinarith [mul_le_mul_of_nonneg_left (show 4*(x-1) ≤ Real.exp (Real.log c/(n+1:ℝ))-1 by linarith) (show (0:ℝ) ≤ n+1 by positivity)]
  have hh := Real.exp_le_exp.mpr hlog
  rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log ha,Real.exp_log hc] at hh
  exact not_le_of_gt hca hh

end MO498443
end

-- NonQID
section
open MeasureTheory Filter Topology OMA.S_mo_498443
namespace MO498443

private theorem pow_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (convPow μ n) ∧ ∀ t, charFun (convPow μ n) t = (charFun μ t)^n := by
  induction n with
  | zero => simp [convPow,charFun_apply_real]; infer_instance
  | succ n ih =>
    let _ := ih.1
    rw [convPow]
    exact ⟨inferInstance,fun t => by rw [charFun_conv,ih.2,pow_succ]⟩

theorem id_double {μ : Measure ℝ} (h : IsInfinitelyDivisible μ) (t : ℝ) :
    ‖charFun μ t‖^4 ≤ ‖charFun μ (2*t)‖ := by
  have he : (‖charFun μ t‖^2)^4 ≤ ‖charFun μ (2*t)‖^2 := by
    apply defect_power (sq_nonneg _) (sq_nonneg _)
    intro n
    obtain ⟨ν,hν,rfl⟩ := h.2 (n+1) (by omega)
    refine ⟨_,_,sq_nonneg _,sq_nonneg _,?_,?_,square_defect ν t⟩
    · rw [(pow_law ν _).2,norm_pow,pow_right_comm]
    · rw [(pow_law ν _).2,norm_pow,pow_right_comm]
  rw [pow_right_comm] at he
  exact le_of_sq_le_sq he (norm_nonneg _)

private theorem dyadic {μ : Measure ℝ} (h : IsInfinitelyDivisible μ) (t : ℝ) (k : ℕ) :
    ‖charFun μ t‖^(4^k) ≤ ‖charFun μ (2^k*t)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ 4, pow_mul, pow_succ' (2:ℝ),mul_assoc]
    exact (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 4).trans (id_double h _)

theorem entire_candidate {μ : Measure ℝ} {L : ℝ} (h : charFun μ = candidate L) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧ ∀ t : ℝ, F t = charFun μ t :=
  ⟨fun z => Complex.exp (L * (Complex.exp (-z^2/2)-1) - z^4),by fun_prop,
   fun _ => Complex.exp_ne_zero _,fun _ => by rw [h];rfl⟩

private theorem norm_candidate_le {L : ℝ} (hl : 0 ≤ L) (t : ℝ) :
    ‖candidate L t‖ ≤ Real.exp (-(t^4)) := by
  have he : candidate L t = (Real.exp (L * (Real.exp (-t^2/2)-1) - t^4) : ℝ) := by
    unfold candidate
    push_cast
    rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  have h := Real.exp_le_one_iff.mpr (show -t^2/2 ≤ 0 by nlinarith)
  linarith [mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr h)]

theorem not_qid {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ} (hl : 0 ≤ L)
    (h : charFun μ = candidate L) : ¬ IsQuasiInfinitelyDivisible μ := by
  rintro ⟨ν,ρ,hν,hρ,he⟩
  let _ := hν.1
  let _ := hρ.1
  have hc : ∀ᶠ t in 𝓝[>] (0:ℝ), charFun ρ t ≠ 0 :=
    (show ContinuousWithinAt (charFun ρ) (Set.Ioi (0:ℝ)) 0 from continuous_charFun.continuousWithinAt).tendsto.eventually_ne (by simp)
  obtain ⟨t,hn,ht⟩ := (hc.and self_mem_nhdsWithin).exists
  have ht' : 0 < t := ht
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (-Real.log ‖charFun ρ t‖/t^4) (by norm_num : (1:ℝ)<4)
  have hb := dyadic hρ t k
  have hx : ‖charFun ρ t‖^(4^k) ≤ Real.exp (-((2^k*t)^4)) := calc
    _ ≤ _ := hb
    _ = ‖candidate L (2^k*t)‖ * ‖charFun ν (2^k*t)‖ := by rw [← he,charFun_conv,h,norm_mul]
    _ ≤ _ := (mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)).trans (norm_candidate_le hl _)
  rw [← Real.exp_log (norm_pos_iff.mpr hn),← Real.exp_nat_mul,Real.exp_le_exp] at hx
  push_cast at hx
  have hp : ((2:ℝ)^k) ^ 2 = 4^k := by rw [← pow_mul,mul_comm k 2,pow_mul]; norm_num
  have hq : ((2:ℝ)^k*t)^4 = ((4:ℝ)^k)^2*t^4 := by rw [← hp];ring
  rw [hq] at hx
  have hf := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : 0 < t^4)).mp hk) (by positivity : 0 < (4:ℝ)^k)
  linarith

end MO498443
end

-- Shift
section
open MeasureTheory Filter Set Complex
open scoped Topology

noncomputable section
namespace MO498443

def integrand (L x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (L * (Complex.exp (-z^2/2) - 1) - z^4 - I*x*z)

private def stripBound (L x s : ℝ) :=
  Real.exp (L * (Real.exp (s^2/2) - 1) + (3*s^2 + 1/2)^2 + |x| * |s|)

private theorem strip_norm {L : ℝ} (hL : 0 < L) (x s t y : ℝ) (hy : |y| ≤ |s|) :
    ‖integrand L x (t + y * I)‖ ≤ stripBound L x s * Real.exp (-t^2) := by
  have hy2 : y^2 ≤ s^2 := sq_le_sq.mpr hy
  have hxy : x*y ≤ |x| * |s| := by
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have hh : (Complex.exp (-((t:ℂ) + y*I)^2 / 2)).re ≤ Real.exp (s^2/2) := by
    apply (re_le_norm _).trans
    rw [Complex.norm_exp, Real.exp_le_exp]
    norm_num [div_re, normSq_apply, sq]
    nlinarith
  rw [integrand, Complex.norm_exp, stripBound, ← Real.exp_add, Real.exp_le_exp]
  have quartic : (((t:ℂ)+y*I)^4).re = t^4 - 6*t^2*y^2 + y^4 := by
    rw [show ((t:ℂ)+y*I)^4 = (((t:ℂ)+y*I)^2)^2 by ring]
    simp [sq]
    ring
  rw [sub_re, sub_re, quartic]
  simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, sub_re, add_re,
    add_im, one_re, zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero,
    zero_sub, sub_zero, sub_neg_eq_add]
  nlinarith [mul_le_mul_of_nonneg_left hh hL.le, sq_nonneg (t^2 - (3*s^2+1/2)),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hy2), sq_nonneg (y^2)]

private theorem strip_integrable {L : ℝ} (hL : 0 < L) (x s : ℝ) :
    Integrable (fun t : ℝ => integrand L x (t + s * I)) := by
  have hi : Integrable (fun t : ℝ => Real.exp (-t^2)) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  refine (hi.const_mul (stripBound L x s)).mono' ?_ (Eventually.of_forall fun t =>
    strip_norm hL x s t s le_rfl)
  unfold integrand
  fun_prop

private theorem vertical_vanish {L : ℝ} (hL : 0 < L) (x s : ℝ) {g : ℝ → ℝ}
    (hg : Tendsto (fun t => (g t)^2) atTop atTop) :
    Tendsto (fun t => ∫ y : ℝ in (0:ℝ)..s, integrand L x (g t + y * I)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)).const_mul (stripBound L x s)).mul_const |s|
  simp only [mul_zero, zero_mul] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ h
  intro t
  have b := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ => integrand L x (g t + y * I)) (a := 0) (b := s)
    (C := stripBound L x s * Real.exp (-(g t)^2)) (by
      intro y hy
      apply strip_norm hL
      simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hy))
  simpa [Function.comp_def, mul_comm] using b

private theorem strip_eq {L : ℝ} (hL : 0 < L) (x s : ℝ) :
    (∫ t : ℝ, integrand L x t) = ∫ t : ℝ, integrand L x (t + s * I) := by
  have hd : Differentiable ℂ (integrand L x) := by unfold integrand; fun_prop
  have h0 : Integrable (fun t : ℝ => integrand L x t) := by
    simpa using strip_integrable hL x 0
  have h1 := intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have h2 := intervalIntegral_tendsto_integral (strip_integrable hL x s)
    tendsto_neg_atTop_atBot tendsto_id
  have hp : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hv := vertical_vanish hL x s (g := id) hp
  have hw := vertical_vanish hL x s (g := Neg.neg) (by simp only [neg_sq]; exact hp)
  have lim := (((h1.sub h2).add (hv.const_mul I)).sub (hw.const_mul I))
  have rect (t : ℝ) := integral_boundary_rect_eq_zero_of_differentiableOn
    (integrand L x) (-t) (t+s*I) hd.differentiableOn
  have h := tendsto_nhds_unique lim (tendsto_const_nhds (x := (0:ℂ)) |>.congr
    (fun t => by simpa [smul_eq_mul] using (rect t).symm))
  exact sub_eq_zero.mp (by simpa only [mul_zero, add_zero, sub_zero] using h)

theorem integrable_shift {L : ℝ} (hL : 0 < L) (x s : ℝ) :
    Integrable (fun t : ℝ => integrand L x (t - I*s)) := by
  simpa [sub_eq_add_neg, mul_comm I] using strip_integrable hL x (-s)

theorem integral_shift {L : ℝ} (hL : 0 < L) (x s : ℝ) :
    (∫ t : ℝ, integrand L x t) = ∫ t : ℝ, integrand L x (t - I*s) := by
  simpa [sub_eq_add_neg, mul_comm I] using strip_eq hL x (-s)

end MO498443
end
end

-- Bounds
section
open Real
namespace MO498443
noncomputable section
def mass (s : ℝ) := (10^30:ℝ)*Real.exp (s^2/2)
def loss (t u : ℝ) := 1 - Real.exp (-t^2/2)*Real.cos u
def realPart (B t u : ℝ) := -B*loss t u + 6*u^2-t^4
def phase (B t u : ℝ) := B*(Real.exp (-t^2/2)*Real.sin u-u)+4*u*t^2

lemma expquad (x : ℝ) (hx : 0 ≤ x) : x^2/2 ≤ Real.exp x := by
  simpa [Nat.factorial] using Real.pow_div_factorial_le_exp x hx 2

lemma mass_large (s : ℝ) : 10^25*(1+s^2)^2 ≤ mass s := by
  unfold mass
  linarith only [expquad (s^2/2) (by positivity), Real.add_one_le_exp (s^2/2),sq_nonneg s,sq_nonneg (s^2)]

lemma loss_upper (t u : ℝ) : loss t u ≤ (t^2+u^2)/2 := by
  have h : Real.exp (-t^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  unfold loss
  linarith only [Real.add_one_le_exp (-t^2/2), Real.one_sub_sq_div_two_le_cos (x:=u),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.cos_le_one u))]

lemma loss_lower (t u : ℝ) : min (t^2) 1 / 4 ≤ loss t u := by
  have a := Real.add_one_le_exp (t^2/2)
  have b : Real.exp (-t^2/2) * Real.exp (t^2/2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have e := Real.exp_pos (-t^2/2)
  have k := mul_le_mul_of_nonneg_left a e.le
  have c := mul_le_mul_of_nonneg_left (Real.cos_le_one u) e.le
  unfold loss
  rcases le_total (t^2) 1 with ht|ht
  · rw [min_eq_left ht]
    by_contra! bad
    have h : 1-t^2/4 < Real.exp (-t^2/2) := by linarith
    linarith only [bad,b,k,c,mul_le_mul_of_nonneg_right ht (sq_nonneg t),
      mul_lt_mul_of_pos_right h (show 0<t^2/2+1 by positivity),sq_nonneg t]
  · rw [min_eq_right ht]
    linarith only [b,k,c,mul_le_mul_of_nonneg_left ht e.le,e]

lemma loss_small (t u : ℝ) (ht : t^2 ≤ 1) (hu : u^2 ≤ 1) :
    (t^2+u^2)/16 ≤ loss t u := by
  have a := loss_lower t u
  rw [min_eq_left ht] at a
  have he : Real.exp (-t^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hu' : |u| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have b := (abs_le.mp (Real.cos_bound hu')).2
  rw [show |u|^4 = u^4 by rw [show 4 = 2*2 by rfl,pow_mul,sq_abs,pow_mul]] at b
  have c : 0 ≤ Real.cos u := by linarith [Real.one_sub_sq_div_two_le_cos (x:=u)]
  unfold loss at *
  linarith only [a,b,mul_le_mul_of_nonneg_right hu (sq_nonneg u),
    mul_le_mul_of_nonneg_right he c,sq_nonneg t,sq_nonneg u]

lemma sin_err (u : ℝ) (hu : |u| ≤ 1) : |Real.sin u-u| ≤ |u|^3 := by
  have h := Real.sin_bound hu
  have k : |u|^5 ≤ |u|^3 := pow_le_pow_of_le_one (abs_nonneg _) hu (by decide)
  calc
    _ = |(Real.sin u-(u-u^3/6)) - u^3/6| := by ring_nf
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]; linarith [show 0 ≤ |u|^3 by positivity]

lemma phase_bound (B t u : ℝ) (hb : 10^25 ≤ B) (hv : B*(t^2+u^2) ≤ 128^2) :
    |phase B t u| ≤ 1 := by
  have bp : 0 ≤ B := by linarith
  have hu : |u| ≤ 1/100000 := by
    rw [abs_le]; constructor <;> nlinarith only [hv,mul_le_mul_of_nonneg_right hb
      (show 0 ≤ t^2+u^2 by positivity),sq_nonneg t]
  have e : Real.exp (-t^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have a : |Real.exp (-t^2/2)-1| ≤ t^2/2 := by
    rw [abs_of_nonpos (by linarith : Real.exp (-t^2/2)-1 ≤ 0)]
    linarith [Real.add_one_le_exp (-t^2/2)]
  have b : |Real.exp (-t^2/2)*Real.sin u-u| ≤ |u| * (t^2+u^2) := by
    calc
      _ = |(Real.exp (-t^2/2)-1)*Real.sin u+(Real.sin u-u)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ t^2/2*|u|+|u|^3 := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul a Real.abs_sin_le_abs (abs_nonneg _) (by positivity))
          (sin_err u (by linarith))
      _ ≤ _ := by rw [pow_succ (|u|) 2,sq_abs]; nlinarith [mul_nonneg (abs_nonneg u) (sq_nonneg t)]
  unfold phase
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg bp,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_nonneg (sq_nonneg t)]
  have d : t^2 ≤ 1 := by linarith only [hv,mul_le_mul_of_nonneg_right hb (show 0 ≤ t^2+u^2 by positivity),sq_nonneg u]
  linarith only [mul_le_mul_of_nonneg_left b bp,
    mul_le_mul hu hv (by positivity) (by norm_num : (0:ℝ)≤1/100000),
    mul_le_mul hu d (sq_nonneg t) (by norm_num : (0:ℝ)≤1/100000)]

end
end MO498443
end

-- Tail
section
open Real
namespace MO498443
lemma tail (s t : ℝ) (hv : 128^2 ≤ mass s*(t^2+(s*t)^2)) :
    mass s*(t^2+(s*t)^2) ≤ Real.exp (-realPart (mass s) t (s*t)) := by
  set B := mass s
  have hb : 10^25*(1+s^2)^2 ≤ B := mass_large s
  have hh : 10^25 ≤ B := by linarith only [hb,sq_nonneg s,sq_nonneg (s^2)]
  have bp : 0 ≤ B := by linarith
  have ba : 10^25*(1+s^2) ≤ B := by linarith only [hb,sq_nonneg s,sq_nonneg (s^2)]
  unfold realPart
  rcases le_total (t^2) 1 with ht|ht
  · rcases le_total ((s*t)^2) 1 with hu|hu
    · set v := B*(t^2+(s*t)^2)
      have he : v/32 ≤ -(-B*loss t (s*t)+6*(s*t)^2-t^4) := by
        dsimp [v]
        linarith only [mul_le_mul_of_nonneg_left (loss_small t (s*t) ht hu) bp,
          mul_le_mul_of_nonneg_right hh (sq_nonneg (s*t)),mul_nonneg bp (sq_nonneg t),
          sq_nonneg (s*t),sq_nonneg (t^2)]
      apply le_trans _ (Real.exp_le_exp.mpr he)
      apply le_trans _ (expquad _ (by dsimp [v];positivity))
      change 128^2 ≤ v at hv
      nlinarith
    · have hl := loss_lower t (s*t)
      rw [min_eq_left ht] at hl
      have he : B*t^2/8 ≤ -(-B*loss t (s*t)+6*(s*t)^2-t^4) := by
        linarith only [mul_le_mul_of_nonneg_left hl bp,mul_le_mul_of_nonneg_right ba (sq_nonneg t),
          sq_nonneg t,sq_nonneg (s*t),sq_nonneg (t^2)]
      have k : 128*(1+s^2) ≤ B*t^2 := by
        linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg t),
          mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+s^2 by positivity),
          sq_nonneg t,sq_nonneg s,sq_nonneg (s*t)]
      apply le_trans _ (Real.exp_le_exp.mpr he)
      apply le_trans _ (expquad _ (by positivity))
      linarith only [mul_le_mul_of_nonneg_right k (show 0 ≤ B*t^2 by positivity)]
  · have hl := loss_lower t (s*t)
    rw [min_eq_right ht] at hl
    have he : B/8+t^4/2 ≤ -(-B*loss t (s*t)+6*(s*t)^2-t^4) := by
      linarith only [mul_le_mul_of_nonneg_left hl bp,hb,sq_nonneg s,sq_nonneg (s^2),sq_nonneg (t^2-6*s^2)]
    apply le_trans _ (Real.exp_le_exp.mpr he)
    rw [Real.exp_add]
    have h1 := expquad (B/8) (by positivity)
    have h2 : t^2/2 ≤ Real.exp (t^4/2) := by nlinarith [Real.add_one_le_exp (t^4/2)]
    refine le_trans ?_ (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le)
    have k : 256*(1+s^2) ≤ B := by linarith only [ba,sq_nonneg s]
    linarith only [mul_le_mul_of_nonneg_right k (show 0 ≤ B*t^2 by positivity)]

lemma core (s t : ℝ) (hv : mass s*(t^2+(s*t)^2) ≤ 1) :
    1/8 ≤ Real.exp (realPart (mass s) t (s*t))*Real.cos (phase (mass s) t (s*t)) := by
  have hb : 10^25 ≤ mass s := by linarith only [mass_large s,sq_nonneg s,sq_nonneg (s^2)]
  have ht : t^2 ≤ 1/2 := by
    linarith only [hv,mul_le_mul_of_nonneg_right hb (show 0 ≤ t^2+(s*t)^2 by positivity),sq_nonneg (s*t)]
  have hr : -1 ≤ realPart (mass s) t (s*t) := by
    unfold realPart
    linarith only [hv,mul_le_mul_of_nonneg_left (loss_upper t (s*t)) (show 0 ≤ mass s by linarith),
      mul_le_mul_of_nonneg_right ht (sq_nonneg t),ht,sq_nonneg (s*t)]
  have ha : 1/4 ≤ Real.exp (realPart (mass s) t (s*t)) := by
    apply le_trans _ (Real.exp_le_exp.mpr hr)
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hp := abs_le.mp (phase_bound (mass s) t (s*t) hb (by linarith))
  have hc : 1/2 ≤ Real.cos (phase (mass s) t (s*t)) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=phase (mass s) t (s*t))]
  linarith only [mul_le_mul ha hc (by norm_num) (Real.exp_pos _).le]


end MO498443
end

-- Bridge
section
open MeasureTheory Set
namespace MO498443
noncomputable section

def slope (s : ℝ) := mass s*s-4*s^3
lemma slope_ge (s : ℝ) (hs : 0 ≤ s) : s ≤ slope s := by
  have k : 1+4*s^2 ≤ mass s := by
    linarith only [mass_large s,sq_nonneg s,sq_nonneg (s^2)]
  unfold slope
  linarith only [mul_le_mul_of_nonneg_right k hs]

lemma saddle (x : ℝ) : ∃ s, slope s = x := by
  have co : Continuous slope := by unfold slope mass; fun_prop
  have a := slope_ge |x| (abs_nonneg x)
  have b : slope (-|x|) = -slope |x| := by unfold slope mass; rw [neg_sq]; ring
  obtain ⟨s,_,e⟩ := intermediate_value_Icc (neg_le_self (abs_nonneg x)) co.continuousOn
    (show x ∈ Icc (slope (-|x|)) (slope |x|) from
      ⟨by linarith [neg_abs_le x], (le_abs_self _).trans a⟩)
  exact ⟨s,e⟩

def offset (s : ℝ) := mass s-10^30-s^4-slope s*s

set_option maxHeartbeats 1500000 in
lemma factor (s t : ℝ) :
    (integrand (10^30) (slope s) (t-Complex.I*s)).re =
    Real.exp (offset s) * (Real.exp (realPart (mass s) t (s*t)) * Real.cos (phase (mass s) t (s*t))) := by
  have k : -((t:ℂ)-Complex.I*s)^2/2 =
      (↑(s^2/2:ℝ):ℂ)+↑(-t^2/2:ℝ)+↑(s*t)*Complex.I := by
    apply Complex.ext <;> norm_num [pow_succ,Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> ring
  unfold integrand
  rw [k,Complex.exp_add,Complex.exp_add,Complex.exp_ofReal_mul_I,
    ← Complex.ofReal_exp,← Complex.ofReal_exp,Complex.exp_re,← mul_assoc,← Real.exp_add]
  congr 1
  · congr 1
    unfold offset realPart loss slope mass
    simp only [show (4:ℕ) = 3+1 by rfl, pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    norm_num [pow_succ]
    ring
  · congr 1
    unfold phase slope mass
    simp only [show (4:ℕ) = 3+1 by rfl, pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    norm_num [pow_succ]
    ring

end
end MO498443
end

-- Area
section
open MeasureTheory MeasureTheory.Measure Real Set
namespace MO498443

theorem positive_area (f : ℝ → ℝ) (hf : Integrable f) (D C : ℝ) (hd : 0<D) (hc : 0<C)
    (h1 : ∀ t, |D*t| ≤ 1 → C/8 ≤ f t) (h2 : ∀ t, |D*t| ≤ 128 → 0 ≤ f t)
    (h3 : ∀ t, 128 ≤ |D*t| → -(C/(D*t)^2) ≤ f t) : 0 < ∫ t, f t := by
  let S := Icc (-(1/D)) (1/D)
  let g := S.indicator (fun _ => C/8)
  let h := fun t : ℝ => (2*C/128^2) * (1+((D/128)*t)^2)⁻¹
  have hi : Integrable g := by
    exact (integrable_indicator_iff measurableSet_Icc).mpr (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
  have hj : Integrable h := ((integrable_comp_mul_left_iff _ (by positivity : D/128 ≠ 0)).mpr integrable_inv_one_add_sq).const_mul _
  have ha : (∫ t, g t - h t) ≤ ∫ t, f t := by
    apply integral_mono (hi.sub hj) hf
    intro t
    change g t - h t ≤ f t
    have hn : 0 ≤ h t := by unfold h; positivity
    by_cases ht : t ∈ S
    · have ht' : |D*t| ≤ 1 := by
        obtain ⟨l,u⟩ := ht
        rw [← neg_div] at l
        rw [abs_le, mul_comm]
        exact ⟨(div_le_iff₀ hd).mp l,(le_div_iff₀ hd).mp u⟩
      rw [show g t = C/8 from indicator_of_mem ht _]
      exact (sub_le_self _ hn).trans (h1 t ht')
    rw [show g t = 0 from indicator_of_notMem ht _,zero_sub]
    rcases le_total |D*t| 128 with hl|hl
    · exact (neg_nonpos.mpr hn).trans (h2 t hl)
    apply le_trans _ (h3 t hl)
    apply neg_le_neg
    have hs : (128:ℝ)^2 ≤ (D*t)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num) hl 2
    have hp : 0 < (D*t)^2 := lt_of_lt_of_le (by norm_num) hs
    have ht0 : t ≠ 0 := by intro he; simp [he] at hp
    unfold h
    field_simp
    rw [div_le_iff₀ (sq_pos_of_ne_zero ht0)]
    nlinarith
  have hg : (∫ t, g t) = C/(4*D) := by
    unfold g S
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
      max_eq_left (by linarith [show 0 < 1/D by positivity]),smul_eq_mul]
    field_simp
    ring
  have hh : (∫ t, h t) = C*π/(64*D) := by
    unfold h
    rw [integral_const_mul,integral_comp_mul_left (fun x : ℝ => (1+x^2)⁻¹),
      integral_univ_inv_one_add_sq]
    simp only [smul_eq_mul, abs_of_pos (by positivity : 0 < (D/128)⁻¹)]
    field_simp
    ring
  rw [integral_sub hi hj,hg,hh] at ha
  apply lt_of_lt_of_le _ ha
  field_simp
  nlinarith [Real.pi_lt_four,mul_lt_mul_of_pos_left Real.pi_lt_four hc]

end MO498443
end

-- Positive
section
open MeasureTheory
namespace MO498443

theorem positive_transform (x : ℝ) : 0 < (∫ t : ℝ, integrand (10^30) x t).re := by
  obtain ⟨s,rfl⟩ := saddle x
  have hl : (0:ℝ) < 10^30 := by norm_num
  have hi := integrable_shift hl (slope s) s
  rw [integral_shift hl (slope s) s]
  change 0 < RCLike.re (∫ t : ℝ, integrand (10^30) (slope s) (t-Complex.I*s))
  rw [← integral_re hi]
  let D := Real.sqrt (mass s*(1+s^2))
  have hb : 10^25 ≤ mass s := by linarith only [mass_large s,sq_nonneg s,sq_nonneg (s^2)]
  have bp : 0 < mass s := by linarith
  have hd : 0 < D := by unfold D; positivity
  have iden (t : ℝ) : (D*t)^2 = mass s*(t^2+(s*t)^2) := by
    rw [mul_pow,show D^2 = mass s*(1+s^2) from Real.sq_sqrt (by positivity)]
    ring
  apply positive_area (fun t : ℝ => (integrand (10^30) (slope s) (t-Complex.I*s)).re)
    hi.re D (Real.exp (offset s)) hd (Real.exp_pos _)
  · intro t ht
    rw [factor]
    have h : mass s*(t^2+(s*t)^2) ≤ 1 := by
      rw [← iden,← sq_abs]; nlinarith [abs_nonneg (D*t)]
    linarith only [mul_le_mul_of_nonneg_left (core s t h) (Real.exp_pos (offset s)).le]
  · intro t ht
    rw [factor]
    have h : mass s*(t^2+(s*t)^2) ≤ 128^2 := by
      rw [← iden,← sq_abs]; nlinarith [abs_nonneg (D*t)]
    have a := abs_le.mp (phase_bound (mass s) t (s*t) hb h)
    have k : 0 ≤ Real.cos (phase (mass s) t (s*t)) := by
      nlinarith [Real.one_sub_sq_div_two_le_cos (x:=phase (mass s) t (s*t))]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le k)
  · intro t ht
    rw [factor]
    have h : 128^2 ≤ (D*t)^2 := by rw [← sq_abs (D*t)]; nlinarith
    have v := tail s t (by rw [← iden]; exact h)
    rw [← iden,Real.exp_neg] at v
    have k := one_div_le_one_div_of_le (show 0 < (D*t)^2 by linarith) v
    rw [one_div,one_div,inv_inv] at k
    have a := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (phase (mass s) t (s*t)))
      (Real.exp_pos (realPart (mass s) t (s*t))).le
    rw [div_eq_mul_inv]
    exact (show -(Real.exp (offset s)*( (D*t)^2)⁻¹) =
      Real.exp (offset s)*(-((D*t)^2)⁻¹) by ring).le.trans
      (mul_le_mul_of_nonneg_left (by linarith only [a,k]) (Real.exp_pos _).le)
end MO498443
end

-- Fourier
section
open MeasureTheory Set Filter Complex Module Real
open scoped Topology FourierTransform RealInnerProductSpace
namespace MO498443

private theorem gaussian_regularization {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f) :
    Tendsto (fun c : ℝ => ∫ w : ℝ, cexp (-(c:ℂ)⁻¹ * ‖w‖^2) * 𝓕 f w) atTop (𝓝 (f 0)) := by
  apply (Real.tendsto_integral_gaussian_smul' hi (hc.continuousAt (x:=0))).congr'
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  let g := fun w : ℝ => cexp (-(c:ℂ)⁻¹ * ‖w‖^2 + 2 * π * I * ⟪(0:ℝ),w⟫)
  have J : Integrable g := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _
  have h : (∫ w, 𝓕 g w • f w) = ∫ w, g w • 𝓕 f w := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner J hi)
  calc
    _ = ∫ w, 𝓕 g w • f w := by
      congr with w
      unfold g
      rw [fourier_gaussian_innerProductSpace' (by simpa)]
      simp only [div_inv_eq_mul]
      ring_nf
    _ = _ := h.trans (by simp [g])

private theorem fourier_integrable {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (h0 : f 0 = 1) (hfc : Continuous (𝓕 f))
    (hp : ∀ x : ℝ, 0 ≤ (𝓕 f x).re ∧ (𝓕 f x).im = 0) : Integrable (𝓕 f) := by
  let g := fun (c w : ℝ) => cexp (-(c:ℂ)⁻¹ * ‖w‖^2) * 𝓕 f w
  have ht : Tendsto (fun c => ∫ w, g c w) atTop (𝓝 1) := h0 ▸ gaussian_regularization hc hi
  have hm (c w : ℝ) : ‖g c w‖ = (g c w).re := by
    have he : 𝓕 f w = ((𝓕 f w).re : ℂ) := by apply Complex.ext <;> simp [(hp w).2]
    have he' : g c w = (Real.exp (-c⁻¹ * ‖w‖^2) * (𝓕 f w).re : ℝ) := by
      unfold g
      rw [he]
      simp only [ofReal_mul,ofReal_exp,ofReal_neg,ofReal_inv,ofReal_pow,ofReal_re]
    rw [he',norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hp w).1),
      ofReal_re]
  have hl : Tendsto (fun c => ∫⁻ w, ENNReal.ofReal ‖g c w‖) atTop (𝓝 1) := by
    have h := ENNReal.tendsto_ofReal (Complex.continuous_re.continuousAt.tendsto.comp ht)
    simp only [one_re,ENNReal.ofReal_one] at h
    apply h.congr'
    filter_upwards [ht.eventually_ne one_ne_zero] with c hc'
    have hj := Integrable.of_integral_ne_zero hc'
    rw [← ofReal_integral_eq_lintegral_ofReal hj.norm (Eventually.of_forall (fun w => norm_nonneg _))]
    simp_rw [hm]
    exact congrArg ENNReal.ofReal (Complex.reCLM.integral_comp_comm hj).symm
  have hw (w : ℝ) : Tendsto (fun c => ENNReal.ofReal ‖g c w‖) atTop
      (𝓝 (ENNReal.ofReal ‖𝓕 f w‖)) := by
    have h := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).ofReal.neg.mul_const ((‖w‖:ℂ)^2)).cexp.mul_const (𝓕 f w)
    simpa [g] using ENNReal.tendsto_ofReal h.norm
  have hfat := lintegral_liminf_le' (μ:=volume) (u:=atTop)
    (f:=fun c w => ENNReal.ofReal ‖g c w‖) (fun c => by unfold g; fun_prop)
  simp_rw [(fun w => (hw w).liminf_eq),hl.liminf_eq] at hfat
  refine ⟨hfc.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  exact lt_of_le_of_lt hfat ENNReal.one_lt_top

theorem of_fourier_nonneg {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (h0 : f 0 = 1) (hp : ∀ x : ℝ, 0 ≤ (𝓕 f x).re ∧ (𝓕 f x).im = 0) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ charFun μ = f := by
  have hfc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  have hi' := fourier_integrable hc hi h0 hfc hp
  let d := fun x => ENNReal.ofReal (𝓕 f x).re
  let ν : Measure ℝ := volume.withDensity d
  let T := fun x : ℝ => 2*π*x
  have hd : Measurable d := (Complex.continuous_re.comp hfc).measurable.ennreal_ofReal
  have hT : Measurable T := by unfold T; fun_prop
  have htotal : (∫ w, 𝓕 f w) = 1 := by
    have h := hi.fourierInv_fourier_eq hi' (hc.continuousAt (x:=0))
    simpa [Real.fourierInv_eq,h0] using h
  have hν : IsProbabilityMeasure ν := by
    constructor
    unfold ν d
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (f:=fun x => (𝓕 f x).re) hi'.re (Eventually.of_forall fun x => (hp x).1)]
    have h := Complex.reCLM.integral_comp_comm hi'
    change (∫ x, (𝓕 f x).re) = (∫ x, 𝓕 f x).re at h
    simp [h,htotal]
  refine ⟨ν.map T, Measure.isProbabilityMeasure_map hT.aemeasurable, ?_⟩
  funext t
  rw [charFun_apply_real,integral_map hT.aemeasurable
    (show Continuous (fun x : ℝ => cexp (t*x*I)) by fun_prop).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← hi.fourierInv_fourier_eq hi' hc.continuousAt,Real.fourierInv_eq]
  congr with x
  have he : ((𝓕 f x).re : ℂ) = 𝓕 f x := by apply Complex.ext <;> simp [(hp x).2]
  change _ = cexp (↑(2*π*(t*x)) * I) * 𝓕 f x
  simp only [d,T,ENNReal.toReal_ofReal (hp x).1,Complex.real_smul,he,ofReal_mul,ofReal_ofNat]
  rw [mul_comm (𝓕 f x)]
  congr 2
  ring

end MO498443
end

-- Law
section
open MeasureTheory Complex Real
open scoped FourierTransform ComplexConjugate

namespace MO498443

theorem candidate_transform (L x : ℝ) :
    𝓕 (candidate L) x = ∫ t : ℝ, integrand L (2*π*x) t := by
  rw [Real.fourier_eq]
  congr with t
  change cexp (↑(2*π*(-(x*t))) * I) * candidate L t = _
  unfold candidate integrand
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem transform_real (L x : ℝ) : (∫ t : ℝ, integrand L x t).im = 0 := by
  have h : conj (∫ t : ℝ, integrand L x t) = ∫ t : ℝ, integrand L x t := by
    rw [← integral_conj]
    refine Eq.trans ?_ (integral_neg_eq_self (fun t : ℝ => integrand L x t) volume)
    congr with t
    simp only [integrand,← Complex.exp_conj,map_sub,map_mul,map_pow,map_div₀,
      map_one,map_neg,map_ofNat,Complex.conj_ofReal,Complex.conj_I,ofReal_neg]
    ring_nf
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  linarith

theorem candidate_law {L : ℝ} (hL : 0 < L)
    (hp : ∀ x : ℝ, 0 < (∫ t : ℝ, integrand L x t).re) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ charFun μ = candidate L := by
  apply of_fourier_nonneg
  · unfold candidate
    fun_prop
  · unfold candidate
    simpa [integrand] using integrable_shift hL 0 0
  · simp [candidate]
  · intro x
    rw [candidate_transform]
    exact ⟨(hp _).le,transform_real _ _⟩

end MO498443
end

open MO498443

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498443.main) := by
  intro h
  obtain ⟨μ, hμ, hφ⟩ := candidate_law (L := 10^30) (by positivity) positive_transform
  letI := hμ
  exact not_qid (by positivity) hφ (h μ (entire_candidate hφ))

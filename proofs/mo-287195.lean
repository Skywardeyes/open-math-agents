import OMAStatements.S_mo_287195
import Mathlib

/-!
# Real solutions and asymptotics of a regularized triangular Riccati system

Source: Ivan, MathOverflow question 287195. The positive-initial-data branch
addresses the author's proposal in the comments following the question.
https://mathoverflow.net/questions/287195/limits-of-regularized-solutions-of-a-singular-ode
Credit: @Skywardeyes with OpenAI Codex.
-/

section
open Filter Topology
noncomputable section
namespace MO287195

/-- Time integral of the common singular coefficient. -/
def clock (ε t : ℝ) : ℝ := ε⁻¹ - (t+ε)⁻¹
def amp (ε x₀ t : ℝ) : ℝ := 1 + x₀*clock ε t
def solX (ε x₀ t : ℝ) : ℝ := x₀ / amp ε x₀ t
def solY (ε x₀ y₀ t : ℝ) : ℝ := y₀ * amp ε x₀ t
def solZ (ε x₀ y₀ z₀ d t : ℝ) : ℝ :=
  let u := clock ε t
  z₀ + d*t - y₀^2*(u + x₀*u^2 + x₀^2*u^3/3)



theorem clock_nonneg {ε t : ℝ} (he : 0<ε) (ht : 0≤t) : 0≤clock ε t := by
  unfold clock
  exact sub_nonneg.mpr (inv_anti₀ he (by linarith))

theorem amp_pos {ε x₀ t : ℝ} (he : 0<ε) (hx : 0≤ x₀) (ht : 0≤t) : 0<amp ε x₀ t := by
  unfold amp
  linarith [mul_nonneg hx (clock_nonneg he ht)]

theorem deriv_clock {ε t : ℝ} (h : t+ε ≠ 0) :
    HasDerivAt (clock ε) (1/(t+ε)^2) t := by
  have h0 := (hasDerivAt_id t).add_const ε
  have hh : HasDerivAt (clock ε) (-(-(1:ℝ)/(t+ε)^2)) t := (h0.inv h).const_sub ε⁻¹
  convert hh using 1
  ring

theorem explicit_solution {ε x₀ : ℝ} (he : 0<ε) (hx : 0≤x₀) (y₀ z₀ d : ℝ) :
    Solves ε 0 d x₀ y₀ z₀ (solX ε x₀) (solY ε x₀ y₀) (solZ ε x₀ y₀ z₀ d) := by
  have hA (t : ℝ) (ht : 0≤t) : HasDerivAt (amp ε x₀) (x₀*(1/(t+ε)^2)) t :=
    ((deriv_clock (show t+ε≠0 by linarith)).const_mul x₀).const_add 1
  constructor
  · simp [solX,solY,solZ,amp,clock]
  · intro t ht
    have hp := (amp_pos he hx ht).ne'
    have hs : t+ε≠0 := by linarith
    have hh : HasDerivAt (solX ε x₀) ((0*amp ε x₀ t-x₀*(x₀*(1/(t+ε)^2))) / (amp ε x₀ t)^2) t :=
      (hasDerivAt_const t x₀).div (hA t ht) hp
    convert hh using 1
    dsimp [solX]
    field_simp
    ring
  · intro t ht
    have hp := (amp_pos he hx ht).ne'
    have hs : t+ε≠0 := by linarith
    have hh : HasDerivAt (solY ε x₀ y₀) (y₀*(x₀*(1/(t+ε)^2))) t := (hA t ht).const_mul y₀
    convert hh using 1
    change x₀ / amp ε x₀ t * (y₀ * amp ε x₀ t) / (t+ε)^2 = _
    field_simp
  · intro t ht
    have hs : t+ε≠0 := by linarith
    have hu := deriv_clock hs
    have hv := (hu.add ((hu.pow 2).const_mul x₀)).add (((hu.pow 3).const_mul (x₀^2)).div_const 3)
    have hd := (((hasDerivAt_id t).const_mul d).const_add z₀).sub (hv.const_mul (y₀^2))
    convert hd using 1 <;> try rfl
    change d - (y₀ * (1+x₀*clock ε t))^2/(t+ε)^2 = _
    ring

theorem scaled_clock {t : ℝ} (ht : 0<t) :
    Tendsto (fun ε => ε*clock ε t) (𝓝[>] 0) (𝓝 1) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun ε : ℝ => t+ε) (𝓝[>] 0) (𝓝 t) := by simpa using (tendsto_const_nhds (x:=t)).add hi
  have hh := (tendsto_const_nhds (x:=(1:ℝ)) (f:=𝓝[>] (0:ℝ))).sub (hi.mul (hp.inv₀ ht.ne'))
  simp only [zero_mul,sub_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0<ε at hε
  simp [clock,mul_sub,hε.ne']

theorem scaled_amp {t : ℝ} (ht : 0<t) (x₀ : ℝ) :
    Tendsto (fun ε => ε*amp ε x₀ t) (𝓝[>] 0) (𝓝 x₀) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := hi.add ((tendsto_const_nhds (x:=x₀)).mul (scaled_clock ht))
  simpa only [zero_add,add_zero,mul_one,amp,mul_add,add_comm,mul_comm,mul_left_comm,mul_assoc] using hh

theorem solX_limit {t x₀ : ℝ} (ht : 0<t) (hx : 0<x₀) :
    Tendsto (fun ε => solX ε x₀ t) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := ((tendsto_const_nhds (x:=x₀)).mul hi).div (scaled_amp ht x₀) hx.ne'
  simp only [mul_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0<ε at hε
  change x₀*ε/(ε*amp ε x₀ t) = x₀/amp ε x₀ t
  rw [mul_comm x₀ ε, mul_div_mul_left _ _ hε.ne']

theorem solY_scaled {t : ℝ} (ht : 0<t) (x₀ y₀ : ℝ) :
    Tendsto (fun ε => ε*solY ε x₀ y₀ t) (𝓝[>] 0) (𝓝 (y₀*x₀)) := by
  simpa only [solY,mul_left_comm] using (tendsto_const_nhds (x:=y₀)).mul (scaled_amp ht x₀)

theorem solZ_scaled {t : ℝ} (ht : 0<t) (x₀ y₀ z₀ d : ℝ) :
    Tendsto (fun ε => ε^3*solZ ε x₀ y₀ z₀ d t) (𝓝[>] 0) (𝓝 (-(y₀^2*x₀^2/3))) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := scaled_clock ht
  have hpoly := (((hi.pow 2).mul hu).add ((hi.mul (hu.pow 2)).const_mul x₀)).add
      (((hu.pow 3).const_mul (x₀^2)).div_const 3)
  have hc := ((hi.pow 3).mul_const (z₀+d*t)).sub (hpoly.const_mul (y₀^2))
  norm_num at hc
  convert hc using 2 <;> (try unfold solZ) <;> ring

theorem solY_no_limit {t x₀ y₀ : ℝ} (ht : 0<t) (hx : x₀≠0) (hy : y₀≠0) :
    ¬ ∃ v : ℝ, Tendsto (fun ε => solY ε x₀ y₀ t) (𝓝[>] 0) (𝓝 v) := by
  rintro ⟨v,hv⟩
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply mul_ne_zero hy hx
  apply tendsto_nhds_unique (solY_scaled ht x₀ y₀)
  simpa only [zero_mul] using hi.mul hv

end MO287195
end
end

section
open MeasureTheory
noncomputable section
namespace MO287195

def plusCoeff (p q x₀ ε : ℝ) := (x₀/ε-q)/(p-q)
def minusCoeff (p q x₀ ε : ℝ) := (p-x₀/ε)/(p-q)
def realAmp (p q x₀ ε r : ℝ) : ℝ :=
  plusCoeff p q x₀ ε * r^p + minusCoeff p q x₀ ε * r^q
def weightedAmp (p q x₀ ε r : ℝ) : ℝ :=
  p * (plusCoeff p q x₀ ε * r^p) + q * (minusCoeff p q x₀ ε * r^q)
def ratioTime (ε t : ℝ) := 1+t/ε
def realX (p q x₀ ε t : ℝ) : ℝ :=
  (t+ε) * weightedAmp p q x₀ ε (ratioTime ε t) / realAmp p q x₀ ε (ratioTime ε t)
def realY (p q x₀ y₀ ε t : ℝ) : ℝ := y₀ * realAmp p q x₀ ε (ratioTime ε t)
def realZ (p q x₀ y₀ z₀ d ε t : ℝ) : ℝ :=
  z₀+d*t-y₀^2/ε*(∫ r in 1..ratioTime ε t, (realAmp p q x₀ ε r)^2/r^2)

theorem coeff_sum {p q : ℝ} (hpq : q < p) (x₀ ε : ℝ) :
    plusCoeff p q x₀ ε + minusCoeff p q x₀ ε = 1 := by
  unfold plusCoeff minusCoeff
  field_simp [(sub_pos.mpr hpq).ne']
  ring

theorem coeff_weighted_sum {p q : ℝ} (hpq : q < p) (x₀ ε : ℝ) :
    p * plusCoeff p q x₀ ε + q * minusCoeff p q x₀ ε = x₀ / ε := by
  unfold plusCoeff minusCoeff
  field_simp [(sub_pos.mpr hpq).ne']
  ring

theorem realAmp_pos {p q x₀ ε r : ℝ} (hpq : q<p) (hs : p+q = -1)
    (hx : 0≤x₀) (he : 0<ε) (hr : 1≤r) : 0<realAmp p q x₀ ε r := by
  have hA : 0≤plusCoeff p q x₀ ε := div_nonneg (by linarith [div_nonneg hx he.le]) (by linarith)
  have hdiff := Real.rpow_le_rpow_of_exponent_le hr hpq.le
  have hbase := Real.rpow_pos_of_pos (by linarith : 0<r) q
  have eq : realAmp p q x₀ ε r = r^q + plusCoeff p q x₀ ε*(r^p-r^q) := by
    unfold realAmp
    linear_combination r^q * coeff_sum hpq x₀ ε
  rw [eq]
  linarith [mul_nonneg hA (sub_nonneg.mpr hdiff)]

theorem deriv_ratioTime (ε t : ℝ) : HasDerivAt (ratioTime ε) (1/ε) t :=
  ((hasDerivAt_id t).div_const ε).const_add 1

theorem ratioTime_formula {ε : ℝ} (he : ε≠0) (t : ℝ) : ratioTime ε t = (t+ε)/ε := by
  unfold ratioTime
  field_simp
  ring

theorem deriv_ratio_pow {ε t : ℝ} (he : 0<ε) (ht : 0≤t) (u : ℝ) :
    HasDerivAt (fun s => (ratioTime ε s)^u) (u*(ratioTime ε t)^u/(t+ε)) t := by
  have hr : 0<ratioTime ε t := by unfold ratioTime; positivity
  have hh := (deriv_ratioTime ε t).rpow_const (p:=u) (Or.inl hr.ne')
  convert hh using 1
  rw [Real.rpow_sub_one hr.ne',ratioTime_formula he.ne']
  field_simp

theorem deriv_realAmp {ε t : ℝ} (he : 0<ε) (ht : 0≤t) (p q x₀ : ℝ) :
    HasDerivAt (fun s => realAmp p q x₀ ε (ratioTime ε s))
      (weightedAmp p q x₀ ε (ratioTime ε t)/(t+ε)) t := by
  have hh := ((deriv_ratio_pow he ht p).const_mul (plusCoeff p q x₀ ε)).add
    ((deriv_ratio_pow he ht q).const_mul (minusCoeff p q x₀ ε))
  convert hh using 1 <;> first | rfl | unfold weightedAmp; ring

theorem deriv_weightedAmp {ε t p q c : ℝ} (he : 0<ε) (ht : 0≤t) (hs : p+q = -1)
    (hc : p*(p+1)=c) (x₀ : ℝ) :
    HasDerivAt (fun s => weightedAmp p q x₀ ε (ratioTime ε s))
      ((c*realAmp p q x₀ ε (ratioTime ε t)-weightedAmp p q x₀ ε (ratioTime ε t))/(t+ε)) t := by
  have hq : q*(q+1)=c := by rw [show q = -1-p by linarith,←hc]; ring
  have hp' : p*p = c-p := by linarith only [hc]
  have hq' : q*q = c-q := by linarith only [hq]
  have hh := (((deriv_ratio_pow he ht p).const_mul (plusCoeff p q x₀ ε)).const_mul p).add
    (((deriv_ratio_pow he ht q).const_mul (minusCoeff p q x₀ ε)).const_mul q)
  convert hh using 1 <;> try rfl
  unfold weightedAmp realAmp
  have hn : t+ε ≠ 0 := by linarith
  field_simp
  linear_combination -(plusCoeff p q x₀ ε * (ratioTime ε t)^p)*hp' -
    (minusCoeff p q x₀ ε * (ratioTime ε t)^q)*hq'

end MO287195
end
end

section
open MeasureTheory Set
noncomputable section
namespace MO287195

theorem real_solution {ε p q c x₀ : ℝ} (he : 0<ε) (hpq : q<p)
    (hs : p+q = -1) (hc : p*(p+1)=c) (hx : 0≤x₀) (y₀ z₀ d : ℝ) :
    Solves ε c d x₀ y₀ z₀ (realX p q x₀ ε) (realY p q x₀ y₀ ε) (realZ p q x₀ y₀ z₀ d ε) := by
  have hT (t : ℝ) (ht : 0≤t) : 1≤ratioTime ε t := by
    unfold ratioTime
    linarith [div_nonneg ht he.le]
  constructor
  · simp [realX,realY,realZ,ratioTime,realAmp,weightedAmp,coeff_sum hpq,coeff_weighted_sum hpq]
    field_simp
  · intro t ht
    have hP := (realAmp_pos hpq hs hx he (hT t ht)).ne'
    have hN : t+ε ≠ 0 := by linarith
    have hA := deriv_realAmp he ht p q x₀
    have hB := deriv_weightedAmp he ht hs hc x₀
    have HH := (((hasDerivAt_id t).add_const ε).mul hB).div hA hP
    convert HH using 1 <;> try rfl
    change c-((t+ε)*weightedAmp _ _ _ _ _/realAmp _ _ _ _ _)^2/(t+ε)^2 = _
    dsimp only [id_eq,Pi.mul_apply]
    field_simp
    ring
  · intro t ht
    have hP := (realAmp_pos hpq hs hx he (hT t ht)).ne'
    have hN : t+ε ≠ 0 := by linarith
    have HH := (deriv_realAmp he ht p q x₀).const_mul y₀
    convert HH using 1 <;> try rfl
    unfold realX realY
    field_simp
  · intro t ht
    let F := fun r : ℝ => (realAmp p q x₀ ε r)^2/r^2
    have hcont (r : ℝ) (hr : 0<r) : ContinuousAt F r := by
      have h1 := Real.continuousAt_rpow_const r p (Or.inl hr.ne')
      have h2 := Real.continuousAt_rpow_const r q (Or.inl hr.ne')
      exact ((((continuousAt_const.mul h1).add (continuousAt_const.mul h2)).pow 2).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 hr.ne'))
    have hmeas : Measurable F := by
      dsimp [F,realAmp]
      fun_prop
    have hI : IntervalIntegrable F volume 1 (ratioTime ε t) := by
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_of_forall_continuousAt
      intro r hr
      rw [uIcc_of_le (hT t ht)] at hr
      exact hcont _ (lt_of_lt_of_le zero_lt_one hr.1)
    have hH := intervalIntegral.integral_hasDerivAt_right hI
      hmeas.stronglyMeasurable.stronglyMeasurableAtFilter
      (hcont _ (lt_of_lt_of_le zero_lt_one (hT t ht)))
    have hJ := (hH.comp t (deriv_ratioTime ε t)).const_mul (y₀^2/ε)
    have HH := (((hasDerivAt_id t).const_mul d).const_add z₀).sub hJ
    convert HH using 1 <;> try rfl
    unfold realY
    dsimp only [F]
    rw [ratioTime_formula he.ne']
    have hn : t+ε≠0 := by linarith
    field_simp

end MO287195
end
end

section
open Filter Topology
noncomputable section
namespace MO287195

theorem time_atTop {t : ℝ} (ht : 0<t) : Tendsto (fun ε => ratioTime ε t) (𝓝[>] 0) atTop := by
  have hu : Tendsto (fun ε : ℝ => t*ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.const_mul_atTop ht
  apply tendsto_atTop_mono (f:=fun ε : ℝ => t*ε⁻¹) _ hu
  intro ε
  simp [ratioTime,div_eq_mul_inv]

theorem time_negpow {t p q : ℝ} (ht : 0<t) (hpq : q<p) :
    Tendsto (fun ε => (ratioTime ε t)^(q-p)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [neg_sub,Function.comp_def] using
    (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).comp (time_atTop ht)

def mix (p q x₀ ε r u v : ℝ) : ℝ :=
  u*(plusCoeff p q x₀ ε * r^p) + v*(minusCoeff p q x₀ ε * r^q)

theorem scaled_mix_identity {p q x₀ ε r : ℝ} (he : ε≠0) (hr : 0<r) (u v : ℝ) :
    ε*mix p q x₀ ε r u v/(r^p) =
      u*((x₀-ε*q)/(p-q)) + v*((ε*p-x₀)/(p-q))*r^(q-p) := by
  unfold mix plusCoeff minusCoeff
  rw [Real.rpow_sub hr]
  have hnr := (Real.rpow_pos_of_pos hr p).ne'
  by_cases hd : p=q
  · simp [hd]
  · field_simp [sub_ne_zero.mpr hd]

theorem scale_mix_limit {p q t : ℝ} (hpq : q<p) (ht : 0<t) (x₀ u v : ℝ) :
    Tendsto (fun ε => ε*mix p q x₀ ε (ratioTime ε t) u v/(ratioTime ε t)^p)
      (𝓝[>] 0) (𝓝 (u*(x₀/(p-q)))) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := ((((tendsto_const_nhds (x:=x₀)).sub (hi.mul_const q)).div_const (p-q)).const_mul u).add
    (((((hi.mul_const p).sub_const x₀).div_const (p-q)).const_mul v).mul (time_negpow ht hpq))
  simp only [zero_mul,sub_zero,mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0<ε at hε
  exact (scaled_mix_identity hε.ne' (show 0<ratioTime ε t by unfold ratioTime; positivity) u v).symm

theorem realX_limit {p q t x₀ : ℝ} (hpq : q<p) (ht : 0<t) (hx : 0<x₀) :
    Tendsto (fun ε => realX p q x₀ ε t) (𝓝[>] 0) (𝓝 (p*t)) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hA := scale_mix_limit hpq ht x₀ 1 1
  simp only [mix,one_mul] at hA
  have hB := scale_mix_limit hpq ht x₀ p q
  have hnon : x₀/(p-q) ≠ 0 := (div_pos hx (sub_pos.mpr hpq)).ne'
  have hh := ((hi.const_add t).mul hB).div hA hnon
  have hval : (t+0)*(p*(x₀/(p-q)))/(x₀/(p-q)) = p*t := by
    rw [add_zero,←mul_assoc,mul_div_cancel_right₀ _ hnon,mul_comm t p]
  rw [hval] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0<ε at hε
  have hr : 0<ratioTime ε t := by unfold ratioTime; positivity
  have hnr := (Real.rpow_pos_of_pos hr p).ne'
  change (t+ε)*(ε*weightedAmp _ _ _ _ _/(ratioTime ε t)^p)/(ε*realAmp _ _ _ _ _/(ratioTime ε t)^p) = _
  unfold realX
  rw [div_div_eq_mul_div]
  field_simp

theorem realY_scaled {p q t x₀ y₀ : ℝ} (hpq : q<p) (ht : 0<t) :
    Tendsto (fun ε => ε^(p+1)*realY p q x₀ y₀ ε t) (𝓝[>] 0) (𝓝 (y₀*x₀*t^p/(p-q))) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hT := hi.const_add t
  rw [add_zero] at hT
  have hr := (Real.continuousAt_rpow_const t p (Or.inl ht.ne')).tendsto.comp hT
  have hA := scale_mix_limit hpq ht x₀ 1 1
  simp only [mix,one_mul] at hA
  have hh := (hr.mul hA).const_mul y₀
  have hz : y₀*(t^p*(x₀/(p-q)))=y₀*x₀*t^p/(p-q) := by ring
  rw [hz] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0<ε at hε
  have hr0 : 0<ratioTime ε t := by unfold ratioTime; positivity
  have hnr := (Real.rpow_pos_of_pos hr0 p).ne'
  have htime : (t+ε)^p = ε^p * (ratioTime ε t)^p := by
    rw [← Real.mul_rpow hε.le hr0.le,ratioTime_formula hε.ne']
    congr 1
    field_simp
  change y₀*((t+ε)^p*(ε*realAmp _ _ _ _ _/(ratioTime ε t)^p)) = _
  rw [htime,Real.rpow_add hε p 1,Real.rpow_one]
  unfold realY
  field_simp

end MO287195
end
end

section
open Set
noncomputable section
namespace MO287195

theorem zero_linear {T : ℝ} {w a : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 T))
    (hw : ∀ s ∈ Icc 0 T, HasDerivAt w (a s * w s) s) (h0 : w 0=0) :
    ∀ s ∈ Icc 0 T, w s=0 := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (continuousOn_of_forall_continuousAt (fun s hs => (hw s hs).continuousAt))
    (fun s hs => (hw s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt) h0 (K:=K)
  intro s hs
  exact (norm_mul (a s) (w s)).le.trans (mul_le_mul_of_nonneg_right (hK s ⟨hs.1,hs.2.le⟩) (norm_nonneg _))

theorem solves_unique {ε c d x₀ y₀ z₀ : ℝ} (he : 0<ε) {x y z X Y Z : ℝ→ℝ}
    (h : Solves ε c d x₀ y₀ z₀ x y z) (H : Solves ε c d x₀ y₀ z₀ X Y Z) :
    ∀ t, 0≤t → x t=X t ∧ y t=Y t ∧ z t=Z t := by
  intro T hT
  have cx : ContinuousOn x (Icc 0 T) := fun s hs => (h.first s hs.1).continuousAt.continuousWithinAt
  have cX : ContinuousOn X (Icc 0 T) := fun s hs => (H.first s hs.1).continuousAt.continuousWithinAt
  have ct : ContinuousOn (fun s : ℝ => (s+ε)^2) (Icc 0 T) := by fun_prop
  have nn : ∀ s ∈ Icc 0 T, (s+ε)^2≠0 := fun s hs => pow_ne_zero _ (by linarith [hs.1])
  have ex : ∀ s∈Icc 0 T, x s=X s := by
    have hz := zero_linear (w:=fun s => x s-X s)
      ((cx.add cX).neg.div ct nn) (fun s hs => by
        have hh := (h.first s hs.1).sub (H.first s hs.1)
        convert hh using 1 <;> first | rfl | dsimp; ring) (by simp [h.initial.1,H.initial.1])
    exact fun s hs => sub_eq_zero.mp (hz s hs)
  have ey : ∀ s∈Icc 0 T, y s=Y s := by
    have hz := zero_linear (w:=fun s => y s-Y s)
      (cx.div ct nn) (fun s hs => by
        have hh := (h.second s hs.1).sub (H.second s hs.1)
        rw [←ex s hs] at hh
        convert hh using 1 <;> first | rfl | dsimp; ring) (by simp [h.initial.2.1,H.initial.2.1])
    exact fun s hs => sub_eq_zero.mp (hz s hs)
  have ez : ∀ s∈Icc 0 T, z s=Z s := by
    have hz := zero_linear (w:=fun s => z s-Z s) (a:=fun _ => 0) continuousOn_const
      (fun s hs => by
        have hh := (h.third s hs.1).sub (H.third s hs.1)
        rw [←ey s hs] at hh
        rw [sub_self] at hh
        rw [zero_mul]
        exact hh) (by simp [h.initial.2.2,H.initial.2.2])
    exact fun s hs => sub_eq_zero.mp (hz s hs)
  exact ⟨ex T ⟨hT,le_rfl⟩,ey T ⟨hT,le_rfl⟩,ez T ⟨hT,le_rfl⟩⟩

end MO287195
end
end

section
open Set MeasureTheory Filter Topology
namespace MO287195.Energy
noncomputable section

def amplitude (p q x₀ ε r : ℝ) : ℝ :=
  ((x₀/ε-q)/(p-q))*r^p+((p-x₀/ε)/(p-q))*r^q

def energy (p q x₀ y₀ z₀ d t ε : ℝ) : ℝ :=
  z₀+d*t-y₀^2/ε*(∫ r in 1..1+t/ε,(amplitude p q x₀ ε r)^2/r^2)

def edge (t ε : ℝ) := 1+t/ε
def outer (p q x₀ ε : ℝ) := (x₀-ε*q)/(p-q)
def inner (p q x₀ ε : ℝ) := (ε*p-x₀)/(p-q)
def moment (k W : ℝ) : ℝ := if k=0 then Real.log W else (W^k-1)/k

theorem integral_moment (k : ℝ) {W : ℝ} (hW : 1≤W) :
    (∫ r : ℝ in 1..W, r^(k-1))=moment k W := by
  unfold moment
  split_ifs with hk
  · subst k
    simpa [Real.rpow_neg_one,one_div] using integral_one_div_of_pos (by norm_num : (0:ℝ)<1) (by linarith : 0<W)
  · have h0 : (0:ℝ)∉uIcc 1 W := by simp [uIcc_of_le hW]
    simpa using integral_rpow (a:=1) (b:=W) (r:=k-1) (Or.inr ⟨by intro e; apply hk; linarith,h0⟩)

private theorem rpow_integrable (k : ℝ) {W : ℝ} (hW : 1≤W) :
    IntervalIntegrable (fun r : ℝ ↦ r^(k-1)) volume 1 W := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hp : 0<x := lt_of_lt_of_le zero_lt_one ((uIcc_of_le hW ▸ hx).1)
  exact (Real.continuousAt_rpow_const _ _ (Or.inl hp.ne')).continuousWithinAt

private theorem pair_pow (a b : ℝ) {r : ℝ} (hr : 0<r) :
    r^a*r^b/r^2 = r^((a+b-1)-1) := by
  rw [← Real.rpow_add hr,show (a+b-1)-1 = (a+b)-(2:ℝ) by ring,Real.rpow_sub hr,Real.rpow_two]

theorem integral_energy_form (p q x₀ ε : ℝ) {W : ℝ} (hW : 1≤W) :
    (∫ r in 1..W, (amplitude p q x₀ ε r)^2/r^2) =
      ((x₀/ε-q)/(p-q))^2*moment (2*p-1) W +
      (2*((x₀/ε-q)/(p-q))*((p-x₀/ε)/(p-q)))*moment (p+q-1) W +
      ((p-x₀/ε)/(p-q))^2*moment (2*q-1) W := by
  let A := (x₀/ε-q)/(p-q)
  let B := (p-x₀/ε)/(p-q)
  let P := fun k r : ℝ ↦ r^(k-1)
  have hz : (∫ r in 1..W,(amplitude p q x₀ ε r)^2/r^2) =
      ∫r in 1..W, (A^2*P (2*p-1) r+2*A*B*P (p+q-1) r)+B^2*P (2*q-1) r := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hp : 0<r := lt_of_lt_of_le zero_lt_one ((uIcc_of_le hW ▸ hr).1)
    have hpp : r^p*r^p/r^2=P (2*p-1) r := by simpa [two_mul,P] using pair_pow p p hp
    have hqq : r^q*r^q/r^2=P (2*q-1) r := by simpa [two_mul,P] using pair_pow q q hp
    change (amplitude p q x₀ ε r)^2/r^2=A^2*P (2*p-1) r+2*A*B*P (p+q-1) r+B^2*P (2*q-1) r
    rw [← hpp,← hqq,show P (p+q-1) r = r^p*r^q/r^2 from (pair_pow p q hp).symm]
    change (A*r^p+B*r^q)^2/r^2 = _
    ring
  rw [hz,intervalIntegral.integral_add,intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul,P,integral_moment _ hW,A,B]
  · exact (rpow_integrable (2*p-1) hW).const_mul _
  · exact (rpow_integrable (p+q-1) hW).const_mul _
  · exact ((rpow_integrable (2*p-1) hW).const_mul _).add ((rpow_integrable (p+q-1) hW).const_mul _)
  · exact (rpow_integrable (2*q-1) hW).const_mul _

theorem scaled_energy (p q x₀ y₀ z₀ d : ℝ) {t ε : ℝ} (ht : 0<t) (hε : 0<ε) (hpq : p+q = -1) :
    ε^3*energy p q x₀ y₀ z₀ d t ε =
    ε^3*(z₀+d*t) - y₀^2 * ( (outer p q x₀ ε)^2*moment (2*p-1) (edge t ε) +
      2*outer p q x₀ ε*inner p q x₀ ε*moment (-2) (edge t ε) +
      (inner p q x₀ ε)^2*moment (2*q-1) (edge t ε)) := by
  unfold energy
  have he : 1≤1+t/ε := by linarith [div_pos ht hε]
  rw [integral_energy_form _ _ _ _ he,show p+q-1= -(2:ℝ) by linarith]
  unfold outer inner edge
  field_simp [hε.ne']

private theorem eps_lim : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

theorem edge_atTop {t : ℝ} (ht : 0<t) : Tendsto (edge t) (𝓝[>] 0) atTop := by
  change Tendsto (fun ε : ℝ ↦ 1+t/ε) _ _
  simpa only [edge,div_eq_mul_inv] using
    (tendsto_const_nhds (x:=(1:ℝ))).add_atTop
      (Filter.Tendsto.const_mul_atTop ht tendsto_inv_nhdsGT_zero)

private theorem outer_limit (p q x₀ : ℝ) :
    Tendsto (outer p q x₀) (𝓝[>] 0) (𝓝 (x₀/(p-q))) := by
  change Tendsto (fun ε : ℝ ↦ (x₀-ε*q)/(p-q)) _ _
  simpa [outer] using ((eps_lim.mul_const q).const_sub x₀).div_const (p-q)

private theorem inner_limit (p q x₀ : ℝ) :
    Tendsto (inner p q x₀) (𝓝[>] 0) (𝓝 (-x₀/(p-q))) := by
  change Tendsto (fun ε : ℝ ↦ (ε*p-x₀)/(p-q)) _ _
  simpa [inner] using ((eps_lim.mul_const p).sub_const x₀).div_const (p-q)

theorem moment_neg {t k : ℝ} (ht : 0<t) (hk : k<0) :
    Tendsto (fun ε ↦ moment k (edge t ε)) (𝓝[>] 0) (𝓝 (-1/k)) := by
  have hm : Tendsto (fun r : ℝ ↦ r^k) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hk)
  simpa [moment,hk.ne,Function.comp_def] using (((hm.comp (edge_atTop ht)).sub_const 1).div_const k)

theorem subcritical (p q c x₀ y₀ z₀ d t : ℝ) (ht : 0<t) (hs : p+q = -1)
    (hpq : q<p) (hc : p*(p+1)=c) (hl : p<1/2) :
    Tendsto (fun ε : ℝ ↦ ε^3*energy p q x₀ y₀ z₀ d t ε) (𝓝[>] 0)
      (𝓝 (-y₀^2*x₀^2/(3-4*c))) := by
  have hp := moment_neg ht (show 2*p-1<0 by linarith)
  have hq := moment_neg ht (show 2*q-1<0 by linarith)
  have hx := moment_neg ht (by norm_num : -(2:ℝ)<0)
  have ho := outer_limit p q x₀
  have hi := inner_limit p q x₀
  have h := ((eps_lim.pow 3).mul_const (z₀+d*t)).sub
    (((((ho.pow 2).mul hp).add (((ho.const_mul 2).mul hi).mul hx)).add ((hi.pow 2).mul hq)).const_mul (y₀^2))
  have hzero : (3-4*c)≠0 := by
    have he : 3-4*c=(1-2*p)*(1-2*q) := by rw [← hc]; nlinarith [congrArg (fun v : ℝ ↦ v*p) hs]
    rw [he]
    exact mul_ne_zero (by linarith) (by linarith)
  convert h.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε using
    (scaled_energy p q x₀ y₀ z₀ d ht (show 0<ε from hε) hs).symm) using 1
  congr 1
  have hden : 3-4*c=(2*p-1)*(2*q-1) := by rw [← hc]; nlinarith [congrArg (fun v : ℝ ↦ v*p) hs]
  rw [hden]
  simp only [zero_pow (by decide : 3≠0),zero_mul,zero_sub,neg_div,div_neg,neg_neg]
  field_simp [show p-q≠0 by linarith,show 2*p-1≠0 by linarith,show 2*q-1≠0 by linarith]
  rw [show q= -1-p by linarith]
  ring

theorem inverse_log_limit :
    Tendsto (fun ε : ℝ ↦ (Real.log (1/ε))⁻¹) (𝓝[>] 0) (𝓝 0) := by
  simpa only [one_div,Function.comp_def] using
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)

theorem log_moment_limit {t : ℝ} (ht : 0<t) :
    Tendsto (fun ε ↦ moment 0 (edge t ε)/Real.log (1/ε)) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun ε : ℝ ↦ t+ε) (𝓝[>] 0) (𝓝 t) := by simpa using eps_lim.const_add t
  have hm := ((Real.continuousAt_log ht.ne').tendsto.comp h0).mul inverse_log_limit
  have h := hm.const_add 1
  simp only [mul_zero,add_zero] at h
  apply h.congr'
  have hlt := eps_lim.eventually (p:=fun ε : ℝ ↦ ε<1) (Iio_mem_nhds (by norm_num))
  filter_upwards [hlt,self_mem_nhdsWithin] with ε h1 hε
  have he : 0<ε := hε
  have hlog : Real.log (1/ε)≠0 := (Real.log_pos ((lt_div_iff₀ he).mpr (by linarith))).ne'
  have hE : edge t ε=(t+ε)*(1/ε) := by unfold edge; field_simp; ring
  rw [moment,if_pos rfl,hE,Real.log_mul (add_pos ht he).ne' (one_div_ne_zero he.ne')]
  change 1+Real.log (t+ε)*(Real.log (1/ε))⁻¹=_
  field_simp [hlog]
  ring

theorem critical (x₀ y₀ z₀ d t : ℝ) (ht : 0<t) :
    Tendsto (fun ε : ℝ ↦ ε^3*energy (1/2) (-3/2) x₀ y₀ z₀ d t ε/Real.log (1/ε)) (𝓝[>] 0)
      (𝓝 (-y₀^2*x₀^2/4)) := by
  let p : ℝ := 1/2
  let q : ℝ := -3/2
  have hp : 2*p-1=0 := by norm_num [p]
  have hq := (moment_neg ht (show 2*q-1<0 by norm_num [q])).mul inverse_log_limit
  have hx := (moment_neg ht (by norm_num : -(2:ℝ)<0)).mul inverse_log_limit
  have ho := outer_limit p q x₀
  have hi := inner_limit p q x₀
  have hz := ((eps_lim.pow 3).mul_const (z₀+d*t)).mul inverse_log_limit
  have h := hz.sub (((((ho.pow 2).mul (log_moment_limit ht)).add
    (((ho.const_mul 2).mul hi).mul hx)).add ((hi.pow 2).mul hq)).const_mul (y₀^2))
  simp only [mul_zero,mul_one,add_zero,zero_sub] at h
  have hf := h.congr' (f₂:=fun ε : ℝ ↦ ε^3*energy p q x₀ y₀ z₀ d t ε/Real.log (1/ε)) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [scaled_energy p q x₀ y₀ z₀ d ht (show 0<ε from hε) (by norm_num [p,q]),hp]
    ring)
  convert hf using 1
  congr 1
  dsimp [p,q]
  ring

private theorem eps_rpow {k : ℝ} (hk : 0<k) :
    Tendsto (fun ε : ℝ ↦ ε^k) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hk.ne'] using
    (Real.continuousAt_rpow_const (0:ℝ) k (Or.inr hk.le)).continuousWithinAt (s:=Ioi 0) |>.tendsto

theorem scaled_moment {t k : ℝ} (ht : 0<t) (hk : 0<k) :
    Tendsto (fun ε : ℝ ↦ ε^k * moment k (edge t ε)) (𝓝[>] 0) (𝓝 (t^k/k)) := by
  have h0 : Tendsto (fun ε : ℝ ↦ ε+t) (𝓝[>] 0) (𝓝 t) := by simpa using eps_lim.add_const t
  have hp := (Real.continuousAt_rpow_const t k (Or.inl ht.ne')).tendsto.comp h0
  have h := (hp.sub (eps_rpow hk)).div_const k
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0<ε := hε
  have he' : 0<edge t ε := by unfold edge; positivity
  have hmul : ε+t=ε*edge t ε := by unfold edge; field_simp
  change ((ε+t)^k-ε^k)/k=_
  rw [hmul,Real.mul_rpow he.le he'.le,moment,if_neg hk.ne']
  ring

theorem supercritical (p q x₀ y₀ z₀ d t : ℝ) (ht : 0<t) (hs : p+q = -1) (hp : 1/2<p) :
    Tendsto (fun ε : ℝ ↦ ε^(2*p+2)*energy p q x₀ y₀ z₀ d t ε) (𝓝[>] 0)
      (𝓝 (-y₀^2*x₀^2*t^(2*p-1)/((p-q)^2*(2*p-1)))) := by
  let k := 2*p-1
  have hk : 0<k := by dsimp [k]; linarith
  have hq := (eps_rpow hk).mul (moment_neg ht (show 2*q-1<0 by linarith))
  have hx := (eps_rpow hk).mul (moment_neg ht (by norm_num : -(2:ℝ)<0))
  have ho := outer_limit p q x₀
  have hi := inner_limit p q x₀
  have hz := (eps_rpow hk).mul ((eps_lim.pow 3).mul_const (z₀+d*t))
  have h := hz.sub (((((ho.pow 2).mul (scaled_moment ht hk)).add
    (((ho.const_mul 2).mul hi).mul hx)).add ((hi.pow 2).mul hq)).const_mul (y₀^2))
  simp only [zero_mul,mul_zero,add_zero,zero_sub] at h
  have hf := h.congr' (f₂:=fun ε : ℝ ↦ ε^(2*p+2)*energy p q x₀ y₀ z₀ d t ε) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε'
    have hε : 0<ε := hε'
    have hpow : ε^(2*p+2)=ε^k*ε^(3:ℕ) := by
      rw [show 2*p+2=k+(3:ℝ) by dsimp [k]; ring, Real.rpow_add hε]
      norm_num
    rw [hpow,mul_assoc (ε^k) _ (energy p q x₀ y₀ z₀ d t ε),scaled_energy p q x₀ y₀ z₀ d ht hε hs]
    dsimp only [k]
    ring)
  convert hf using 1
  congr 1
  dsimp [k]
  rw [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

end
end MO287195.Energy
end

section
open MeasureTheory Filter Topology
namespace MO287195.Energy
noncomputable section

theorem zero_signal (p q x₀ z₀ d t ε : ℝ) : energy p q x₀ 0 z₀ d t ε=z₀+d*t := by
  simp [energy]

theorem zero_initial_form (p q y₀ z₀ d : ℝ) {t ε : ℝ} (ht : 0<t) (hε : 0<ε) (hs : p+q = -1) :
    ε*energy p q 0 y₀ z₀ d t ε=ε*(z₀+d*t)-y₀^2*((-q/(p-q))^2*moment (2*p-1) (edge t ε)+
      (2*(-q/(p-q))*(p/(p-q)))*moment (-2) (edge t ε)+(p/(p-q))^2*moment (2*q-1) (edge t ε)) := by
  unfold energy edge
  rw [integral_energy_form _ _ _ _ (by linarith [div_pos ht hε]),show p+q-1= -(2:ℝ) by linarith]
  simp only [zero_div,zero_sub,sub_zero]
  field_simp [hε.ne']

private theorem εzero : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

theorem zero_subcritical (p q c y₀ z₀ d t : ℝ) (ht : 0<t) (hs : p+q = -1)
    (hpq : q<p) (hc : p*(p+1)=c) (hl : p<1/2) :
    Tendsto (fun ε : ℝ ↦ ε*energy p q 0 y₀ z₀ d t ε) (𝓝[>] 0)
      (𝓝 (-y₀^2*(3-c)/(3-4*c))) := by
  have hp := moment_neg ht (show 2*p-1<0 by linarith)
  have hq := moment_neg ht (show 2*q-1<0 by linarith)
  have hx := moment_neg ht (by norm_num : -(2:ℝ)<0)
  have h := (εzero.mul_const (z₀+d*t)).sub
    ((((hp.const_mul ((-q/(p-q))^2)).add (hx.const_mul (2*(-q/(p-q))*(p/(p-q))))).add
      (hq.const_mul ((p/(p-q))^2))).const_mul (y₀^2))
  have hf := h.congr' (f₂:=fun ε : ℝ ↦ ε*energy p q 0 y₀ z₀ d t ε) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε using
      (zero_initial_form p q y₀ z₀ d ht (show 0<ε from hε) hs).symm)
  convert hf using 1
  congr 1
  have hden : 3-4*c=(2*p-1)*(2*q-1) := by rw [← hc]; nlinarith [congrArg (fun v : ℝ ↦ v*p) hs]
  rw [hden]
  simp only [zero_mul,zero_sub,neg_div,div_neg,neg_neg]
  field_simp [show p-q≠0 by linarith,show 2*p-1≠0 by linarith,show 2*q-1≠0 by linarith]
  rw [show q= -1-p by linarith,← hc]
  ring

theorem zero_critical (y₀ z₀ d t : ℝ) (ht : 0<t) :
    Tendsto (fun ε : ℝ ↦ ε*energy (1/2) (-3/2) 0 y₀ z₀ d t ε/Real.log (1/ε)) (𝓝[>] 0)
      (𝓝 (-9*y₀^2/16)) := by
  let p : ℝ := 1/2
  let q : ℝ := -3/2
  have hq := (moment_neg ht (show 2*q-1<0 by norm_num [q])).mul inverse_log_limit
  have hx := (moment_neg ht (by norm_num : -(2:ℝ)<0)).mul inverse_log_limit
  have hz := (εzero.mul_const (z₀+d*t)).mul inverse_log_limit
  have h := hz.sub (((((log_moment_limit ht).const_mul ((-q/(p-q))^2)).add
    (hx.const_mul (2*(-q/(p-q))*(p/(p-q))))).add
    (hq.const_mul ((p/(p-q))^2))).const_mul (y₀^2))
  have hf := h.congr' (f₂:=fun ε : ℝ ↦ ε*energy p q 0 y₀ z₀ d t ε/Real.log (1/ε)) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [zero_initial_form p q y₀ z₀ d ht (show 0<ε from hε) (by norm_num [p,q]),
      show 2*p-1=0 by norm_num [p]]
    ring)
  convert hf using 1
  congr 1
  dsimp [p,q]
  ring

theorem zero_supercritical (p q y₀ z₀ d t : ℝ) (ht : 0<t) (hs : p+q = -1) (hp : 1/2<p) :
    Tendsto (fun ε : ℝ ↦ ε^(2*p)*energy p q 0 y₀ z₀ d t ε) (𝓝[>] 0)
      (𝓝 (-y₀^2*q^2*t^(2*p-1)/((p-q)^2*(2*p-1)))) := by
  let k := 2*p-1
  have hk : 0<k := by dsimp [k]; linarith
  have hzero : Tendsto (fun ε : ℝ ↦ ε^k) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hk.ne'] using
      (Real.continuousAt_rpow_const (0:ℝ) k (Or.inr hk.le)).continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
  have hq := hzero.mul (moment_neg ht (show 2*q-1<0 by linarith))
  have hx := hzero.mul (moment_neg ht (by norm_num : -(2:ℝ)<0))
  have hz := hzero.mul (εzero.mul_const (z₀+d*t))
  have h := hz.sub (((((scaled_moment ht hk).const_mul ((-q/(p-q))^2)).add
    (hx.const_mul (2*(-q/(p-q))*(p/(p-q))))).add
    (hq.const_mul ((p/(p-q))^2))).const_mul (y₀^2))
  have hf := h.congr' (f₂:=fun ε : ℝ ↦ ε^(2*p)*energy p q 0 y₀ z₀ d t ε) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε'
    have hε : 0<ε := hε'
    have hpw : ε^(2*p)=ε^k*ε := by
      rw [show 2*p=k+1 by dsimp [k]; ring,Real.rpow_add hε,Real.rpow_one]
    rw [hpw,mul_assoc (ε^k) ε _,zero_initial_form p q y₀ z₀ d ht hε hs]
    dsimp only [k]
    ring)
  convert hf using 1
  congr 1
  simp only [zero_mul,mul_zero,add_zero,zero_sub]
  dsimp [k]
  rw [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

end
end MO287195.Energy
end

section
open Filter Topology
namespace MO287195.Energy
noncomputable section

def positiveRoot (c : ℝ) := (-1+Real.sqrt (1+4*c))/2
def negativeRoot (c : ℝ) := (-1-Real.sqrt (1+4*c))/2

theorem roots_data {c : ℝ} (hc : -1/4<c) :
    negativeRoot c<positiveRoot c ∧ positiveRoot c+negativeRoot c= -1 ∧
      positiveRoot c*(positiveRoot c+1)=c ∧
      (positiveRoot c<1/2 ↔ c<3/4) ∧ (1/2<positiveRoot c ↔ 3/4<c) := by
  have hr := Real.sqrt_pos.mpr (show 0<1+4*c by linarith)
  have he := Real.sq_sqrt (show 0≤1+4*c by linarith)
  dsimp [positiveRoot,negativeRoot]
  refine ⟨by linarith,by ring,by nlinarith,?_,?_⟩
  · constructor
    · intro h
      nlinarith [mul_pos (show 0<2-Real.sqrt (1+4*c) by linarith) (show 0<2+Real.sqrt (1+4*c) by linarith)]
    · intro h
      by_contra! hh
      nlinarith [mul_nonneg (show 0≤Real.sqrt (1+4*c)-2 by linarith) (show 0≤2+Real.sqrt (1+4*c) by linarith)]
  · constructor
    · intro h
      nlinarith [mul_pos (show 0<Real.sqrt (1+4*c)-2 by linarith) (show 0<2+Real.sqrt (1+4*c) by linarith)]
    · intro h
      by_contra! hh
      nlinarith [mul_nonneg (show 0≤2-Real.sqrt (1+4*c) by linarith) (show 0≤2+Real.sqrt (1+4*c) by linarith)]

theorem energy_eq_realZ (p q x₀ y₀ z₀ d t ε : ℝ) :
    energy p q x₀ y₀ z₀ d t ε = realZ p q x₀ y₀ z₀ d ε t := rfl

theorem realZ_subcritical {c t : ℝ} (hc : -1/4<c) (hcut : c<3/4) (ht : 0<t) (x₀ y₀ z₀ d : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε^3 * realZ (positiveRoot c) (negativeRoot c) x₀ y₀ z₀ d ε t)
      (𝓝[>] 0) (𝓝 (-y₀^2*x₀^2/(3-4*c))) := by
  obtain ⟨hr,hs,hp,hl,_⟩ := roots_data hc
  exact subcritical _ _ _ _ _ _ _ _ ht hs hr hp (hl.mpr hcut)

theorem realZ_critical {t : ℝ} (ht : 0<t) (x₀ y₀ z₀ d : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε^3*realZ (positiveRoot (3/4)) (negativeRoot (3/4)) x₀ y₀ z₀ d ε t/Real.log (1/ε))
      (𝓝[>] 0) (𝓝 (-y₀^2*x₀^2/4)) := by
  rw [show positiveRoot (3/4)=1/2 by norm_num [positiveRoot],
    show negativeRoot (3/4)= -3/2 by norm_num [negativeRoot]]
  exact critical x₀ y₀ z₀ d t ht

theorem realZ_supercritical {c t : ℝ} (hcut : 3/4<c) (ht : 0<t) (x₀ y₀ z₀ d : ℝ) :
    let p:=positiveRoot c
    let q:=negativeRoot c
    Tendsto (fun ε : ℝ ↦ ε^(2*p+2)*realZ p q x₀ y₀ z₀ d ε t) (𝓝[>] 0)
      (𝓝 (-y₀^2*x₀^2*t^(2*p-1)/((p-q)^2*(2*p-1)))) := by
  obtain ⟨_,hs,_,_,hp⟩ := roots_data (show -1/4<c by linarith)
  exact supercritical _ _ _ _ _ _ _ ht hs (hp.mpr hcut)

end
end MO287195.Energy
end

section
open Filter Set Topology
noncomputable section
namespace MO287195

def logClock (ε t : ℝ) := Real.log ((t+ε)/ε)

theorem logClock_deriv {ε t : ℝ} (he : 0<ε) (ht : 0<t+ε) :
    HasDerivAt (logClock ε) (1/(t+ε)) t := by
  have h := (((hasDerivAt_id t).add_const ε).div_const ε).log (ne_of_gt (div_pos ht he))
  convert h using 1 <;> first | rfl | (dsimp only [id_eq]; field_simp [ht.ne',he.ne'])

theorem logClock_nonneg {ε t : ℝ} (he : 0<ε) (ht : 0≤t) : 0≤logClock ε t :=
  Real.log_nonneg ((one_le_div he).mpr (by linarith))

theorem logClock_zero {ε : ℝ} (he : 0<ε) : logClock ε 0=0 := by
  simp [logClock,he.ne']

theorem logClock_exp {ε t : ℝ} (he : 0<ε) (hs : 0<t+ε) :
    Real.exp (-(logClock ε t)) = ε/(t+ε) := by
  rw [Real.exp_neg,logClock,Real.exp_log (div_pos hs he),inv_div]

theorem logClock_limit {t : ℝ} (ht : 0<t) : Tendsto (fun ε => logClock ε t) (𝓝[>] 0) atTop := by
  apply Real.tendsto_log_atTop.comp
  have hv := (tendsto_const_mul_atTop_of_pos ht).mpr tendsto_inv_nhdsGT_zero
  have h := tendsto_atTop_add_const_right _ (1:ℝ) hv
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ε he
  change t*ε⁻¹+1 = (t+ε)/ε
  field_simp [ne_of_gt (show 0<ε from he)]

def profileX (ε : ℝ) (k dk : ℝ→ℝ) (t : ℝ) := (t+ε)*(dk (logClock ε t)/k (logClock ε t))
def profileY (ε y₀ : ℝ) (k : ℝ→ℝ) (t : ℝ) := y₀*k (logClock ε t)

theorem profile_derivs {ε t c y₀ : ℝ} (he : 0<ε) (hs : 0<t+ε)
    {k dk : ℝ→ℝ} (hn : k (logClock ε t) ≠ 0)
    (h1 : HasDerivAt k (dk (logClock ε t)) (logClock ε t))
    (h2 : HasDerivAt dk (c*k (logClock ε t)-dk (logClock ε t)) (logClock ε t)) :
    HasDerivAt (profileX ε k dk) (c-(profileX ε k dk t)^2/(t+ε)^2) t ∧
    HasDerivAt (profileY ε y₀ k) (profileX ε k dk t * profileY ε y₀ k t/(t+ε)^2) t := by
  have hX := ((hasDerivAt_id t).add_const ε).mul ((h2.div h1 hn).comp t (logClock_deriv he hs))
  have hY := (h1.comp t (logClock_deriv he hs)).const_mul y₀
  constructor
  · convert hX using 1 <;> first | rfl | (dsimp [profileX, Function.comp_def]; field_simp [hn,hs.ne']; ring)
  · convert hY using 1 <;> first | rfl | (dsimp [profileX,profileY, Function.comp_def]; field_simp [hn,hs.ne'])

end MO287195
end
end

section
open Filter Set Topology
noncomputable section
namespace MO287195

def critA (x₀ ε : ℝ) := x₀/ε+1/2
def critK (A u : ℝ) := Real.exp (-u/2)*(1+A*u)
def critD (A u : ℝ) := Real.exp (-u/2)*(A-(1+A*u)/2)
def critPrim (A u : ℝ) := (1+A*u)^2/2+A*(1+A*u)/2+A^2/4

def critX (x₀ ε : ℝ) := profileX ε (critK (critA x₀ ε)) (critD (critA x₀ ε))
def critY (x₀ y₀ ε : ℝ) := profileY ε y₀ (critK (critA x₀ ε))
def critZ (x₀ y₀ z₀ d ε t : ℝ) := z₀+d*t - y₀^2/ε*
    (critPrim (critA x₀ ε) 0 - Real.exp (-2*logClock ε t)*critPrim (critA x₀ ε) (logClock ε t))

theorem critical_profile (A u : ℝ) :
    HasDerivAt (critK A) (critD A u) u ∧
    HasDerivAt (critD A) ((-1/4)*critK A u-critD A u) u := by
  have hx := ((hasDerivAt_id u).neg.div_const 2).exp
  have hy := ((hasDerivAt_id u).const_mul A).const_add 1
  constructor
  · convert hx.mul hy using 1 <;> first | rfl | (dsimp [critD,critK];ring)
  · convert hx.mul ((hy.div_const 2).const_sub A) using 1 <;> first | rfl | (dsimp [critD,critK];ring)

theorem critical_energy_deriv (A u : ℝ) : HasDerivAt
    (fun v => Real.exp (-2*v)*critPrim A v) (-Real.exp (-2*u)*(1+A*u)^2) u := by
  have hg := ((hasDerivAt_id u).const_mul A).const_add 1
  have hpoly := (((hg.pow 2).div_const 2).add ((hg.const_mul A).div_const 2)).add_const (A^2/4)
  convert (((hasDerivAt_id u).const_mul (-2)).exp.mul hpoly) using 1 <;> first | rfl | (dsimp [critPrim];ring)

theorem critZ_deriv {ε t : ℝ} (he : 0<ε) (ht : 0<t+ε) (x₀ y₀ z₀ d : ℝ) :
    HasDerivAt (critZ x₀ y₀ z₀ d ε) (d-(critY x₀ y₀ ε t)^2/(t+ε)^2) t := by
  let u := logClock ε t
  let A := critA x₀ ε
  have hh := (critical_energy_deriv A u).comp t (logClock_deriv he ht)
  have hh' := ((hh.const_sub (critPrim A 0)).const_mul (y₀^2/ε))
  have hd := (((hasDerivAt_id t).const_mul d).const_add z₀).sub hh'
  have he1 : Real.exp (-2*u) = (Real.exp (-u))^2 := by rw [sq,← Real.exp_add]; congr 1; ring
  have he2 : (Real.exp (-u/2))^2 = Real.exp (-u) := by rw [sq,← Real.exp_add]; congr 1; ring
  have heu : Real.exp (-u)=ε/(t+ε) := logClock_exp he ht
  convert hd using 1 <;> first | rfl | skip
  change d-(y₀*(Real.exp (-u/2)*(1+A*u)))^2/(t+ε)^2 =
      d*1 - y₀^2/ε * -(-Real.exp (-2*u)*(1+A*u)^2*(1/(t+ε)))
  rw [mul_pow,mul_pow,he2,he1,heu]
  field_simp [he.ne',ht.ne']

end MO287195
end
end

section
open Set Filter Topology
noncomputable section
namespace MO287195

theorem critY_scaled {t : ℝ} (ht : 0<t) (x₀ y₀ : ℝ) :
    Tendsto (fun ε => Real.sqrt ε * critY x₀ y₀ ε t / Real.log (1/ε))
      (𝓝[>] 0) (𝓝 (y₀*x₀/Real.sqrt t)) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hS : Tendsto (fun ε : ℝ => t+ε) (𝓝[>] 0) (𝓝 t) := by simpa using (tendsto_const_nhds (x:=t)).add he
  have hL : Tendsto (fun ε : ℝ=>Real.log (1/ε)) (𝓝[>] 0) atTop := by
    simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hU : Tendsto (fun ε : ℝ => logClock ε t/Real.log (1/ε)) (𝓝[>] 0) (𝓝 1) := by
    have H := ((hS.log ht.ne').div_atTop hL).add (tendsto_const_nhds (x:=(1:ℝ)))
    rw [zero_add] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)), (hL.eventually_gt_atTop 0)] with ε hε hlog
    have hh : 0<ε := hε
    change Real.log (t+ε)/Real.log (1/ε)+1=_
    have hu : logClock ε t = Real.log (t+ε) - Real.log ε := Real.log_div (by linarith : t+ε ≠ 0) hh.ne'
    rw [hu]
    have hi : Real.log (1/ε) = -Real.log ε := by rw [one_div,Real.log_inv]
    have heq : Real.log (t+ε)-Real.log ε = Real.log (t+ε)+Real.log (1/ε) := by rw [hi];ring
    rw [heq,add_div,div_self (ne_of_gt hlog)]
  have hA : Tendsto (fun ε : ℝ => x₀+ε/2) (𝓝[>] 0) (𝓝 x₀) := by simpa using (tendsto_const_nhds (x:=x₀)).add (he.div_const 2)
  have h := (((he.div_atTop hL).add (hA.mul hU)).const_mul y₀).div (hS.sqrt) (Real.sqrt_pos.mpr ht).ne'
  simp only [mul_one,zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),hL.eventually_gt_atTop 0] with ε hε hlog
  have hp : 0<ε := hε
  have hs : 0<t+ε := by linarith
  have hsqrt : Real.exp (-(logClock ε t)/2) = Real.sqrt ε/Real.sqrt (t+ε) := by
    rw [Real.exp_half,logClock_exp hp hs,Real.sqrt_div hp.le]
  change y₀*(ε/Real.log (1/ε)+(x₀+ε/2)*(logClock ε t/Real.log (1/ε)))/Real.sqrt (t+ε) = _
  rw [critY,profileY,critK,hsqrt]
  dsimp only [critA]
  field_simp [hp.ne',(Real.sqrt_pos.mpr hs).ne',ne_of_gt hlog]
  rw [Real.sq_sqrt hp.le]
  ring

end MO287195
end
end

section
open Filter Set Topology
noncomputable section
namespace MO287195

theorem critical_solution {ε x₀ : ℝ} (he : 0<ε) (hx : 0≤x₀) (y₀ z₀ d : ℝ) :
    Solves ε (-1/4) d x₀ y₀ z₀ (critX x₀ ε) (critY x₀ y₀ ε) (critZ x₀ y₀ z₀ d ε) := by
  have hA : 0<critA x₀ ε := by dsimp [critA]; positivity
  have hk (t : ℝ) (ht : 0≤t) : critK (critA x₀ ε) (logClock ε t) ≠ 0 := by
    exact (mul_pos (Real.exp_pos _) (by nlinarith [mul_nonneg hA.le (logClock_nonneg he ht)])).ne'
  have hxy (t : ℝ) (ht : 0≤t) := profile_derivs (c:=(-1/4)) (y₀:=y₀) he (by linarith : 0<t+ε)
    (hk t ht) (critical_profile _ _).1 (critical_profile _ _).2
  constructor
  · simp [critX,critY,critZ,profileX,profileY,logClock_zero he,critD,critK,critA]
    field_simp [he.ne']
  · exact fun t ht => (hxy t ht).1
  · exact fun t ht => (hxy t ht).2
  · exact fun t ht => critZ_deriv he (by linarith) _ _ _ _

private theorem eps_to_zero : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

private theorem eps_adj (x₀ : ℝ) : Tendsto (fun ε : ℝ => x₀+ε/2) (𝓝[>] 0) (𝓝 x₀) := by
  simpa using (tendsto_const_nhds (x:=x₀)).add (eps_to_zero.div_const 2)

theorem critX_limit {x₀ t : ℝ} (hx : 0<x₀) (ht : 0<t) :
    Tendsto (fun ε => critX x₀ ε t) (𝓝[>] 0) (𝓝 (-t/2)) := by
  have hclock := logClock_limit ht
  have hA : Tendsto (fun ε : ℝ => ε/(x₀+ε/2)) (𝓝[>] 0) (𝓝 0) := by
    have hh := eps_to_zero.div (eps_adj x₀) hx.ne'
    rw [zero_div] at hh
    exact hh
  have hh := hA.add_atTop hclock
  have hr := tendsto_inv_atTop_zero.comp hh
  have h1 := ((tendsto_const_nhds (x:=t)).add eps_to_zero).mul
    ((tendsto_const_nhds (x:=(-1/2:ℝ))).add hr)
  have htarget : (t+0)*(-1/2+0) = -t/2 := by ring
  rw [htarget] at h1
  apply h1.congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ε hε
  have he : 0<ε := hε
  let u := logClock ε t
  have hu : 0≤u := logClock_nonneg he ht.le
  have ha : 0<critA x₀ ε := by dsimp [critA]; positivity
  have hv : 0 < 1+critA x₀ ε*u := by nlinarith [mul_nonneg ha.le hu]
  change (t+ε)*(-1/2+(ε/(x₀+ε/2)+u)⁻¹)=
    (t+ε)*((Real.exp (-u/2)*(critA x₀ ε-(1+critA x₀ ε*u)/2))/(Real.exp (-u/2)*(1+critA x₀ ε*u)))
  congr 1
  have ha' : x₀+ε/2≠0 := by positivity
  have hi : ε/(x₀+ε/2)=1/critA x₀ ε := by dsimp [critA]; field_simp
  rw [hi]
  have hD : 0<1/critA x₀ ε+u := by positivity
  field_simp [ha.ne',hv.ne',hD.ne',Real.exp_ne_zero]
  ring

private def energyPoly (v a : ℝ) := v^2/2+a*v/2+a^2/4

private theorem energy_scale (ε A u : ℝ) :
    ε^2*critPrim A u = energyPoly (ε+ε*A*u) (ε*A) := by dsimp [critPrim,energyPoly]; ring

private theorem energy_decay (ε A u : ℝ) :
    ε^2*(Real.exp (-2*u)*critPrim A u) =
    energyPoly (ε*Real.exp (-u)+(ε*A)*(u*Real.exp (-u))) ((ε*A)*Real.exp (-u)) := by
  rw [show Real.exp (-2*u) = (Real.exp (-u))^2 by rw [sq,← Real.exp_add]; congr 1; ring]
  dsimp [critPrim,energyPoly]
  ring

theorem critZ_limit {t : ℝ} (ht : 0<t) (x₀ y₀ z₀ d : ℝ) :
    Tendsto (fun ε => ε^3 * critZ x₀ y₀ z₀ d ε t) (𝓝[>] 0) (𝓝 (-y₀^2*x₀^2/4)) := by
  let u := fun ε => logClock ε t
  have hU := logClock_limit ht
  have hExp : Tendsto (fun ε => Real.exp (-(u ε))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hU)
  have hUE : Tendsto (fun ε => u ε * Real.exp (-(u ε))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [pow_one,Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hU
  have hEA : Tendsto (fun ε=>ε*critA x₀ ε) (𝓝[>] 0) (𝓝 x₀) := by
    apply (eps_adj x₀).congr'
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ε he
    dsimp [critA]; field_simp [ne_of_gt (show 0<ε from he)]
  have hc (a b : ℝ) : ContinuousAt (fun p : ℝ×ℝ => energyPoly p.1 p.2) (a,b) := by unfold energyPoly; fun_prop
  have hinit := (hc 0 x₀).tendsto.comp (eps_to_zero.prodMk_nhds hEA)
  have hV : Tendsto (fun ε => ε*Real.exp (-(u ε))+(ε*critA x₀ ε)*(u ε*Real.exp (-(u ε)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (eps_to_zero.mul hExp).add (hEA.mul hUE)
  have hW : Tendsto (fun ε => (ε*critA x₀ ε)*Real.exp (-(u ε))) (𝓝[>] 0) (𝓝 0) := by simpa using hEA.mul hExp
  have htend := (hc 0 0).tendsto.comp (hV.prodMk_nhds hW)
  have h := ((eps_to_zero.pow 3).mul_const (z₀+d*t)).sub ((hinit.sub htend).const_mul (y₀^2))
  have hlim : (0:ℝ)^3*(z₀+d*t)-y₀^2*(energyPoly 0 x₀-energyPoly 0 0) = -y₀^2*x₀^2/4 := by
    dsimp [energyPoly];ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ε he
  have hε : 0<ε := he
  change ε^3*(z₀+d*t)-y₀^2*(energyPoly ε (ε*critA x₀ ε)-_) = ε^3*critZ x₀ y₀ z₀ d ε t
  dsimp only [Function.comp_apply]
  rw [← energy_decay ε (critA x₀ ε) (u ε)]
  have hi := energy_scale ε (critA x₀ ε) 0
  simp only [mul_zero,add_zero] at hi
  rw [← hi,critZ]
  dsimp only [u]
  field_simp [hε.ne']

end MO287195
end
end

section
open Filter Set Topology
noncomputable section
namespace MO287195

def initialAngle (ε x₀ ν : ℝ) := Real.arctan ((x₀/ε+1/2)/ν)
def poleTime (ε x₀ ν : ℝ) := ε*(Real.exp ((initialAngle ε x₀ ν+Real.pi/2)/ν)-1)
def oscAngle (ε x₀ ν t : ℝ) := initialAngle ε x₀ ν-ν*logClock ε t
def oscX (ε x₀ ν t : ℝ) := (t+ε)*(ν*Real.tan (oscAngle ε x₀ ν t)-1/2)

theorem poleTime_pos {ε ν : ℝ} (he : 0<ε) (hn : 0<ν) (x₀ : ℝ) : 0<poleTime ε x₀ ν := by
  have h := Real.neg_pi_div_two_lt_arctan ((x₀/ε+1/2)/ν)
  exact mul_pos he (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (by unfold initialAngle;linarith) hn)))

theorem osc_conserved {ε ν c t : ℝ} (he : 0<ε) (hn : 0<ν) (hc : c= -ν^2-1/4)
    {x : ℝ→ℝ} (ht : 0<t+ε) (hx : HasDerivAt x (c-(x t)^2/(t+ε)^2) t) :
    HasDerivAt (fun s => Real.arctan ((x s/(s+ε)+1/2)/ν)+ν*logClock ε s) 0 t := by
  have hv := (((hx.div ((hasDerivAt_id t).add_const ε) ht.ne').add_const (1/2)).div_const ν)
  have hd := hv.arctan.add ((logClock_deriv he ht).const_mul ν)
  convert hd using 1 <;> first | rfl | skip
  dsimp only [id_eq,Pi.div_apply]
  rw [hc]
  field_simp [hn.ne',ht.ne',show (1:ℝ)+((x t/(t+ε)+1/2)/ν)^2≠0 by positivity]
  ring

theorem osc_identity {ε c ν t : ℝ} (he : 0<ε) (hn : 0<ν) (hc : c= -ν^2-1/4)
    (ht : 0≤t) {x : ℝ→ℝ}
    (hx : ∀ s ∈ Icc 0 t, HasDerivAt x (c-(x s)^2/(s+ε)^2) s) :
    Real.arctan ((x t/(t+ε)+1/2)/ν) = oscAngle ε (x 0) ν t := by
  let F (s : ℝ) := Real.arctan ((x s/(s+ε)+1/2)/ν)+ν*logClock ε s
  have h0 : ∀ s ∈ Icc 0 t, HasDerivWithinAt F 0 (Icc 0 t) s := fun s hs =>
    (osc_conserved he hn hc (by linarith [hs.1]) (hx s hs)).hasDerivWithinAt
  have hm := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun _ => (0:ℝ)) h0 (C:=0) (fun _ _ => by simp)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  have heq : F t = F 0 := sub_eq_zero.mp (by simpa using hm)
  dsimp [F] at heq
  rw [logClock_zero he] at heq
  simp only [zero_add,mul_zero,add_zero] at heq
  dsimp [oscAngle,initialAngle]
  linarith

theorem before_pole {ε c ν t : ℝ} (he : 0<ε) (hn : 0<ν) (hc : c= -ν^2-1/4)
    (ht : 0≤t) {x : ℝ→ℝ} (hx : ∀ s ∈ Icc 0 t, HasDerivAt x (c-(x s)^2/(s+ε)^2) s) :
    t < poleTime ε (x 0) ν := by
  have hh := osc_identity he hn hc ht hx
  have hr := Real.neg_pi_div_two_lt_arctan ((x t/(t+ε)+1/2)/ν)
  rw [hh,oscAngle] at hr
  have hsmall : logClock ε t < (initialAngle ε (x 0) ν + Real.pi/2)/ν :=
    (lt_div_iff₀ hn).mpr (by nlinarith)
  have ht' := Real.exp_lt_exp.mpr hsmall
  rw [logClock,Real.exp_log (div_pos (by linarith) he)] at ht'
  have := (div_lt_iff₀ he).mp ht'
  unfold poleTime
  nlinarith

theorem positive_angle {ε ν t : ℝ} (he : 0<ε) (hn : 0<ν) (ht : 0≤t)
    (x₀ : ℝ) (hp : t < poleTime ε x₀ ν) :
    -(Real.pi/2)<oscAngle ε x₀ ν t ∧ oscAngle ε x₀ ν t < Real.pi/2 := by
  have hm : (t+ε)/ε < Real.exp ((initialAngle ε x₀ ν+Real.pi/2)/ν) := by
    rw [div_lt_iff₀ he]
    dsimp [poleTime] at hp
    nlinarith
  have hl := Real.log_lt_log (div_pos (by linarith) he) hm
  rw [Real.log_exp] at hl
  have hl' := (lt_div_iff₀ hn).mp hl
  have hup := Real.arctan_lt_pi_div_two ((x₀/ε+1/2)/ν)
  have hz := mul_nonneg hn.le (logClock_nonneg he ht)
  change _ < initialAngle ε x₀ ν-ν*logClock ε t ∧ _
  change logClock ε t*ν < _ at hl'
  change initialAngle ε x₀ ν < Real.pi/2 at hup
  unfold oscAngle
  constructor <;> nlinarith

theorem osc_solution {ε c ν : ℝ} (he : 0<ε) (hn : 0<ν) (hc : c= -ν^2-1/4)
    (x₀ : ℝ) : oscX ε x₀ ν 0=x₀ ∧ ∀ t, 0≤t → t<poleTime ε x₀ ν →
      HasDerivAt (oscX ε x₀ ν) (c-(oscX ε x₀ ν t)^2/(t+ε)^2) t := by
  constructor
  · simp [oscX,oscAngle,logClock_zero he,initialAngle,Real.tan_arctan]
    field_simp [he.ne',hn.ne']; ring
  · intro t ht hp
    have hS : 0<t+ε := by linarith
    have hθ := positive_angle he hn ht x₀ hp
    have hcos := (Real.cos_pos_of_mem_Ioo hθ).ne'
    have hθd := (((logClock_deriv he hS).const_mul ν).const_sub (initialAngle ε x₀ ν))
    have htan := (Real.hasDerivAt_tan hcos).comp t hθd
    have hxd := ((hasDerivAt_id t).add_const ε).mul ((htan.const_mul ν).sub_const (1/2))
    convert hxd using 1 <;> first | rfl | skip
    dsimp only [id_eq]
    change c-((t+ε)*(ν*Real.tan (oscAngle ε x₀ ν t)-1/2))^2/(t+ε)^2 =
      1*(ν*Real.tan (oscAngle ε x₀ ν t)-1/2)+(t+ε)*(ν*((1/(Real.cos (oscAngle ε x₀ ν t))^2)*(-(ν*(1/(t+ε))))))
    have hsec : 1/(Real.cos (oscAngle ε x₀ ν t))^2 = 1+(Real.tan (oscAngle ε x₀ ν t))^2 := by
      rw [← Real.inv_one_add_tan_sq hcos]; simp
    rw [hc,hsec]
    field_simp [hS.ne']; ring

end MO287195
end
end

section
open Filter Set Topology
noncomputable section
namespace MO287195

theorem pole_upper {ε ν : ℝ} (he : 0<ε) (hn : 0<ν) (x₀ : ℝ) :
    poleTime ε x₀ ν ≤ ε*(Real.exp (Real.pi/ν)-1) := by
  apply mul_le_mul_of_nonneg_left _ he.le
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ hn.le
  have h := Real.arctan_lt_pi_div_two ((x₀/ε+1/2)/ν)
  dsimp [initialAngle]
  linarith

theorem osc_eventually_no_solution {ν t : ℝ} (hn : 0<ν) (ht : 0<t) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ¬∃ x : ℝ→ℝ, ∀ s∈Icc 0 t,
      HasDerivAt x (-ν^2-1/4-(x s)^2/(s+ε)^2) s := by
  have hm : Tendsto (fun ε : ℝ => ε*(Real.exp (Real.pi/ν)-1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun ε : ℝ=>ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const (Real.exp (Real.pi/ν)-1)
  filter_upwards [hm.eventually (gt_mem_nhds ht),self_mem_nhdsWithin (s:=Ioi 0)] with ε hsmall hε
  rintro ⟨x,hx⟩
  have hbound := before_pole (show 0<ε from hε) hn rfl ht.le hx
  exact (not_lt_of_ge (pole_upper hε hn (x 0))) (hsmall.trans hbound)

theorem pole_ratio {x₀ ν : ℝ} (hx : 0<x₀) (hn : 0<ν) :
    Tendsto (fun ε => poleTime ε x₀ ν/ε) (𝓝[>] 0) (𝓝 (Real.exp (Real.pi/ν)-1)) := by
  have hxx : Tendsto (fun ε : ℝ => x₀/ε) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using (tendsto_const_mul_atTop_of_pos hx).mpr tendsto_inv_nhdsGT_zero
  have ht := tendsto_atTop_add_const_right _ (1/2:ℝ) hxx
  have ha : Tendsto (fun ε => initialAngle ε x₀ ν) (𝓝[>] 0) (𝓝 (Real.pi/2)) := by
    apply (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    exact (tendsto_div_const_atTop_of_pos hn).mpr ht
  have h := (((ha.add_const (Real.pi/2)).div_const ν).rexp.sub_const 1)
  rw [show Real.pi/2+Real.pi/2=Real.pi by ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε
  unfold poleTime
  field_simp [ne_of_gt (show 0<ε from hε)]

end MO287195
end
end

section
open Filter Set Topology
noncomputable section
namespace MO287195









theorem distinct_holds : DistinctRegime := by
  intro c x₀ y₀ z₀ d hc hx
  let p := Energy.positiveRoot c
  let q := Energy.negativeRoot c
  obtain ⟨hpq,hs,hp,_,_⟩ := Energy.roots_data hc
  change q<p at hpq
  change p+q = -1 at hs
  change p*(p+1)=c at hp
  refine ⟨realX p q x₀,realY p q x₀ y₀,realZ p q x₀ y₀ z₀ d,
    fun ε he => real_solution he hpq hs hp hx.le y₀ z₀ d,?_⟩
  intro t ht
  have h1 := realX_limit hpq ht hx
  have h2 := realY_scaled (x₀:=x₀) (y₀:=y₀) hpq ht
  refine ⟨?_,h1,h2,fun hl => Energy.realZ_subcritical hc hl ht x₀ y₀ z₀ d,?_,
    fun hl => Energy.realZ_supercritical hl ht x₀ y₀ z₀ d⟩
  · constructor
    · rintro ⟨_,L,_,_,hY,_⟩
      have he : 0<p+1 := by linarith
      have hε : Tendsto (fun ε : ℝ => ε^(p+1)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow he.ne'] using (Real.continuousAt_rpow_const 0 (p+1) (Or.inr he.le)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
      have hh := tendsto_nhds_unique h2 (by simpa only [zero_mul] using hε.mul hY)
      by_contra hy
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hy hx.ne') (Real.rpow_pos_of_pos ht p).ne') (sub_pos.mpr hpq).ne' hh
    · rintro rfl
      refine ⟨p*t,0,z₀+d*t,h1,?_,?_⟩ <;> simp [realY,realZ]
  · rintro rfl
    exact Energy.realZ_critical ht x₀ y₀ z₀ d

theorem repeated_holds : RepeatedRegime := by
  intro x₀ y₀ z₀ d hx
  refine ⟨critX x₀,critY x₀ y₀,critZ x₀ y₀ z₀ d,fun ε he => critical_solution he hx.le y₀ z₀ d,?_⟩
  intro t ht
  refine ⟨?_,critX_limit hx ht,critY_scaled ht x₀ y₀,critZ_limit ht x₀ y₀ z₀ d⟩
  constructor
  · rintro ⟨_,L,_,_,hY,_⟩
    have h0 : Tendsto (fun ε:ℝ=>ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hlog : Tendsto (fun ε:ℝ => (Real.log (1/ε))⁻¹) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
    have H := (h0.sqrt.mul hY).mul hlog
    simp only [Real.sqrt_zero,zero_mul] at H
    have he := tendsto_nhds_unique (critY_scaled ht x₀ y₀) (by simpa only [div_eq_mul_inv] using H)
    by_contra hy
    exact div_ne_zero (mul_ne_zero hy hx.ne') (Real.sqrt_pos.mpr ht).ne' he
  · rintro rfl
    refine ⟨-t/2,0,z₀+d*t,critX_limit hx ht,?_,?_⟩ <;>
      simp [critY,profileY,critZ]

theorem realClassification_holds : realClassification := by
  refine ⟨distinct_holds,repeated_holds,?_,fun _ _ _ _ _ _ he _ _ _ _ _ _ h H => solves_unique he h H⟩
  intro c t hc ht
  let ν := Real.sqrt (-c-1/4)
  have hv : 0<ν := Real.sqrt_pos.mpr (by linarith)
  have he : c = -ν^2-1/4 := by dsimp [ν]; rw [Real.sq_sqrt (by linarith)]; ring
  rw [he]
  exact osc_eventually_no_solution hv ht

end MO287195
end
end

section
open Filter Set Topology
noncomputable section
namespace MO287195

/-- The repeated-root solution at zero initial Riccati coordinate has its own energy scale. -/
theorem critZ_zero_limit {t : ℝ} (ht : 0<t) (y₀ z₀ d : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε*critZ 0 y₀ z₀ d ε t) (𝓝[>] 0) (𝓝 (-13*y₀^2/16)) := by
  let u := fun ε ↦ logClock ε t
  let E := fun ε ↦ Real.exp (-(u ε))
  have hu := logClock_limit ht
  have he : Tendsto E (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hu)
  have hue : Tendsto (fun ε ↦ u ε*E ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [pow_one,Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu
  have hv := he.add (hue.div_const 2)
  let P := fun a b : ℝ ↦ a^2/2+b*a/4+b^2/16
  have hp : Tendsto (fun ε ↦ P (E ε+u ε*E ε/2) (E ε)) (𝓝[>] 0) (𝓝 0) := by
    dsimp only [P]
    simpa using (((hv.pow 2).div_const 2).add ((he.mul hv).div_const 4)).add ((he.pow 2).div_const 16)
  have hl := ((show Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const
    (z₀+d*t)).sub ((hp.const_sub (13/16)).const_mul (y₀^2))
  norm_num only [zero_mul,sub_zero,zero_sub] at hl
  convert hl.congr' (f₂:=fun ε ↦ ε*critZ 0 y₀ z₀ d ε t) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε'
    have hε : 0<ε := hε'
    have hx : Real.exp (-2*(u ε))=(E ε)^2 := by
      dsimp only [E]; rw [sq,← Real.exp_add]; congr 1; ring
    change ε*(z₀+d*t)-y₀^2*(13/16-P (E ε+u ε*E ε/2) (E ε))=ε*critZ 0 y₀ z₀ d ε t
    rw [critZ]
    simp only [critA,zero_div,zero_add]
    change _=ε*(z₀+d*t-y₀^2/ε*(critPrim (1/2) 0-Real.exp (-2*(u ε))*critPrim (1/2) (u ε)))
    rw [hx]
    dsimp only [P,critPrim]
    field_simp [hε.ne']
    ring) using 1
  congr 1
  ring

end MO287195
end
end

theorem OMA.solution : type_of% @OMA.S_mo_287195.main := MO287195.realClassification_holds

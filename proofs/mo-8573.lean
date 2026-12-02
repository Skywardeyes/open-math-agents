import OMAStatements.S_mo_8573
import Mathlib

/-!
# Local Edgeworth expansions for two ternary triangular arrays

Source: https://mathoverflow.net/questions/8573/a-local-clt-with-large-variance
Credit: @Skywardeyes with OpenAI Codex. Petrov's 1962 paper on non-identical
lattice distributions is prior work on local expansions. The proof below uses
direct binomial Fourier estimates and computes the constants for this array.
-/

section
open MeasureTheory Set Real
noncomputable section
namespace MO8573

private theorem tail_indicator (r : ℝ) (f : ℝ → ℝ) :
    (fun x : ℝ => if r ≤ |x| then f x else 0) = (Ioo (-r) r)ᶜ.indicator f := by
  funext x
  simp only [Set.indicator,mem_compl_iff,mem_Ioo,←abs_lt,not_lt]

private theorem open_closed_integral (a b : ℝ) (f : ℝ → ℝ) :
    (∫ t in Ioo a b, f t) = ∫ t in Ioc a b, f t :=
  setIntegral_congr_set Ioo_ae_eq_Ioc

theorem split_integral {r : ℝ} (hr : 0≤r) {f : ℝ → ℝ} (hi : Integrable f) :
    (∫ t, f t) = (∫ t in -r..r, f t) + ∫ t, if r≤|t| then f t else 0 := by
  rw [tail_indicator,integral_indicator measurableSet_Ioo.compl,
    intervalIntegral.integral_of_le (by linarith : -r≤r),←open_closed_integral (-r) r f]
  exact (integral_add_compl measurableSet_Ioo hi).symm

theorem split_interval {r A : ℝ} (hr : 0≤r) (hA : r≤A) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in -A..A, f t) = (∫ t in -r..r, f t) +
      ∫ t in -A..A, if r≤|t| then f t else 0 := by
  have hle : -A≤A := by linarith
  have hi : Integrable f (volume.restrict (Ioc (-A) A)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hf.intervalIntegrable _ _)
  have hsub : Ioo (-r) r ⊆ Ioc (-A) A := fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hm := integral_add_compl (μ:=volume.restrict (Ioc (-A) A)) (s:=Ioo (-r) r) measurableSet_Ioo hi
  rw [Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr hsub] at hm
  rw [tail_indicator,intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le (by linarith : -r≤r),←open_closed_integral (-r) r f,
    integral_indicator measurableSet_Ioo.compl]
  exact hm.symm

theorem scaled_split {σ r : ℝ} (hσ : 0<σ) (hr : 0≤r) (hrσ : r≤σ*π) (f : ℝ → ℝ)
    (hf : Continuous f) :
    σ*(∫ t in -π..π, f t) = (∫ u in -r..r, f (u/σ)) +
      σ*(∫ t in -π..π, if r≤|σ*t| then f t else 0) := by
  let g (u : ℝ) := f (u/σ)
  have h (t : ℝ) : (σ*t)/σ=t := mul_div_cancel_left₀ _ hσ.ne'
  have h₀ := intervalIntegral.smul_integral_comp_mul_left (a:=-π) (b:=π) g σ
  have h₁ := intervalIntegral.smul_integral_comp_mul_left (a:=-π) (b:=π)
    (fun u => if r≤|u| then g u else 0) σ
  simp only [g,h,smul_eq_mul,mul_neg] at h₀ h₁
  rw [h₀,h₁]
  exact split_interval hr hrσ (hf.comp (continuous_id.div_const _))

end MO8573
end
end

section
open Finset
noncomputable section
namespace MO8573

def ternaryCF (s : ℝ) : ℝ := (1+2*Real.cos s)/3

def binomCF (n : ℕ) (s : ℝ) : ℝ :=
  ∏ j ∈ range (n+1), (ternaryCF (((j:ℝ)-n/2)*s))^(n.choose j)

theorem abs_ternaryCF_le (s : ℝ) :
    |ternaryCF s| ≤ Real.exp (-(1-Real.cos s)/3) := by
  have hc := Real.cos_le_one s
  have hc' := Real.neg_one_le_cos s
  calc
    |ternaryCF s| ≤ 1-(1-Real.cos s)/3 := by
      unfold ternaryCF
      rw [abs_le]
      constructor <;> linarith
    _ ≤ Real.exp (-(1-Real.cos s)/3) := by linarith [Real.add_one_le_exp (-(1-Real.cos s)/3)]

theorem binomial_cosine_sum (n : ℕ) (s : ℝ) :
    ∑ j ∈ range (n+1), (n.choose j:ℝ)*Real.cos (((j:ℝ)-n/2)*s) =
      (2:ℝ)^n * (Real.cos (s/2))^n := by
  let a : ℂ := (s/2:ℝ)
  let X := Complex.exp (a*Complex.I)
  let Y := Complex.exp ((-a)*Complex.I)
  have hxy : X+Y = ((2*Real.cos (s/2):ℝ):ℂ) := by
    dsimp [X,Y]
    rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    push_cast
    dsimp [a]
    push_cast
    ring
  have hh : (∑ j ∈ range (n+1), Complex.exp (((((j:ℝ)-n/2)*s:ℝ):ℂ)*Complex.I) * (n.choose j:ℂ)) =
      (((2*Real.cos (s/2))^n:ℝ):ℂ) := by
    rw [Complex.ofReal_pow,←hxy,add_pow]
    apply sum_congr rfl
    intro j hj
    congr 1
    dsimp [X,Y]
    rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1
    have hle : j ≤ n := by simpa only [mem_range,Nat.lt_succ_iff] using hj
    rw [Nat.cast_sub hle]
    dsimp [a]
    push_cast
    ring
  have hr := congrArg Complex.re hh
  rw [Complex.re_sum] at hr
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,
    Complex.exp_ofReal_mul_I_re,Complex.ofReal_re] at hr
  rw [mul_pow] at hr
  simpa only [mul_comm] using hr

theorem binomCF_abs_le (n : ℕ) (s : ℝ) :
    |binomCF n s| ≤ Real.exp (-(2:ℝ)^n * (1-(Real.cos (s/2))^n)/3) := by
  let v (j : ℕ) := ((j:ℝ)-n/2)*s
  have hn : (∑ j ∈ range (n+1), (n.choose j:ℝ)) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  have he : (∑ j ∈ range (n+1), (n.choose j:ℝ)*(-(1-Real.cos (v j))/3)) =
      -(2:ℝ)^n*(1-(Real.cos (s/2))^n)/3 := by
    calc
      _ = ((∑ j ∈ range (n+1), (n.choose j:ℝ)*Real.cos (v j)) -
          ∑ j ∈ range (n+1), (n.choose j:ℝ))/3 := by
        rw [←sum_sub_distrib,Finset.sum_div]
        apply sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [show (∑ j ∈ range (n+1),(n.choose j:ℝ)*Real.cos (v j)) = _ from
          binomial_cosine_sum n s,hn]; ring
  rw [←he,Real.exp_sum,binomCF,Finset.abs_prod]
  apply prod_le_prod (by intros; positivity)
  intro j hj
  rw [abs_pow,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_ternaryCF_le _) _

end MO8573
end
end

section
open MeasureTheory Real
noncomputable section
namespace MO8573



def latticeCF (w : List ℤ) (s : ℝ) := (w.map (fun a => ternaryCF ((a:ℝ)*s))).prod

theorem continuous_latticeCF (w : List ℤ) : Continuous (latticeCF w) := by
  induction w with
  | nil => exact continuous_const
  | cons a as ih =>
    change Continuous (fun s => ternaryCF ((a:ℝ)*s) * latticeCF as s)
    apply Continuous.mul _ ih
    unfold ternaryCF
    fun_prop

theorem integer_orthogonality (m : ℤ) :
    (∫ s in -π..π, cos ((m:ℝ)*s)) = 2*π*(if m=0 then 1 else 0) := by
  by_cases h : m=0
  · subst m
    simp
    ring
  · rw [intervalIntegral.integral_comp_mul_left Real.cos (by exact_mod_cast h : (m:ℝ)≠0),
      integral_cos,mul_neg,Real.sin_neg,Real.sin_int_mul_pi]
    simp [h]

theorem lattice_inversion (w : List ℤ) (m : ℤ) :
    (∫ s in -π..π, cos ((m:ℝ)*s) * latticeCF w s) = 2*π*latticeMass w m := by
  induction w generalizing m with
  | nil => simpa [latticeCF,latticeMass] using integer_orthogonality m
  | cons a w ih =>
    let f (j : ℤ) (s : ℝ) := cos ((j:ℝ)*s)*latticeCF w s
    have hi j : IntervalIntegrable (f j) volume (-π) π :=
      (Continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        (continuous_latticeCF w)).intervalIntegrable _ _
    have iden : (fun s => cos ((m:ℝ)*s) * latticeCF (a::w) s) =
        fun s => (f (m-a) s + f m s + f (m+a) s)/3 := by
      funext s
      change cos ((m:ℝ)*s)*(ternaryCF ((a:ℝ)*s)*latticeCF w s) =
        (cos (((m-a:ℤ):ℝ)*s)*latticeCF w s + cos ((m:ℝ)*s)*latticeCF w s +
          cos (((m+a:ℤ):ℝ)*s)*latticeCF w s)/3
      simp only [ternaryCF,Int.cast_sub,Int.cast_add,add_mul,sub_mul,Real.cos_add,Real.cos_sub]
      ring
    rw [iden,intervalIntegral.integral_div,
      intervalIntegral.integral_add ((hi _).add (hi _)) (hi _),
      intervalIntegral.integral_add (hi _) (hi _)]
    simp only [f,ih,latticeMass]
    ring



end MO8573
end
end

section
open Finset
noncomputable section
namespace MO8573

theorem abs_ternaryCF_le_one (s : ℝ) : |ternaryCF s| ≤ 1 := by
  unfold ternaryCF
  rw [abs_le]
  constructor <;> linarith [Real.neg_one_le_cos s,Real.cos_le_one s]

/-- Removing the original negative endpoint and adding the printed positive endpoint
does not change the transform of that one term, since the sign distribution is symmetric. -/
def literalCF (n : ℕ) (s : ℝ) : ℝ := binomCF n s *
  ∏ j ∈ range (n-1), ternaryCF ((((j:ℝ)+1)-n/2)*s)

theorem literalCF_le_binomCF (n : ℕ) (s : ℝ) : |literalCF n s| ≤ |binomCF n s| := by
  rw [literalCF,abs_mul,Finset.abs_prod]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => abs_ternaryCF_le_one _)

private theorem lower_exp_gap {u : ℝ} (hu : 0 ≤ u) :
    min 1 u/2 ≤ 1-Real.exp (-u) := by
  have hu1 : 0<1+u := by linarith
  have h : Real.exp (-u) ≤ 1/(1+u) := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ hu1 (by linarith [Real.add_one_le_exp u])
  have h' : min 1 u /2 ≤ 1-1/(1+u) := by
    rcases le_total u 1 with h₁|h₁
    · rw [min_eq_right h₁]
      have h₂ := mul_nonneg hu (sub_nonneg.mpr h₁)
      apply (le_sub_iff_add_le').mpr
      rw [div_add',div_le_iff₀ hu1] <;> nlinarith
    · rw [min_eq_left h₁]
      have hh := one_div_le_one_div_of_le (by norm_num : 0<(2:ℝ)) (by linarith : 2≤1+u)
      linarith
  linarith

/-- The tail bound with universal constants, valid on a complete lattice frequency period. -/
theorem binomCF_gaussian_tail (n : ℕ) (s : ℝ) (hs : |s| ≤ Real.pi) :
    |binomCF n s| ≤ Real.exp (-(2:ℝ)^n/6 * min 1 (n*(s^2/(2*Real.pi^2)))) := by
  let v := s^2/(2*Real.pi^2)
  have hv : 0≤v := by dsimp [v]; positivity
  have hπ := Real.pi_pos
  have hs' := abs_le.mp hs
  have hcos : 0 ≤ Real.cos (s/2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs'.1],by linarith [hs'.2]⟩
  have hc : Real.cos (s/2) ≤ Real.exp (-v) := by
    have hhalf : |s/2|≤Real.pi := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    have h := Real.cos_le_one_sub_mul_cos_sq hhalf
    have eq : 2/Real.pi^2*(s/2)^2=v := by dsimp [v]; ring
    rw [eq] at h
    linarith [Real.add_one_le_exp (-v)]
  have hp := pow_le_pow_left₀ hcos hc n
  rw [← Real.exp_nat_mul,mul_neg] at hp
  have hl := lower_exp_gap (mul_nonneg (Nat.cast_nonneg n) hv)
  apply (binomCF_abs_le n s).trans
  apply Real.exp_le_exp.mpr
  change _ ≤ -(2:ℝ)^n/6 * min 1 ((n:ℝ)*v)
  have hN : 0 ≤ (2:ℝ)^n := by positivity
  nlinarith [mul_nonneg hN (show 0 ≤ 1-(Real.cos (s/2))^n - min 1 ((n:ℝ)*v)/2 by linarith)]

theorem literalCF_gaussian_tail (n : ℕ) (s : ℝ) (hs : |s| ≤ Real.pi) :
    |literalCF n s| ≤ Real.exp (-(2:ℝ)^n/6 * min 1 (n*(s^2/(2*Real.pi^2)))) :=
  (literalCF_le_binomCF n s).trans (binomCF_gaussian_tail n s hs)

end MO8573
end
end

section
open Finset
noncomputable section
namespace MO8573



theorem shiftMoment_succ (n m : ℕ) (x : ℝ) : shiftMoment (n+1) m x =
    shiftMoment n m (x-1/2)+shiftMoment n m (x+1/2) := by
  unfold shiftMoment
  rw [Finset.sum_choose_succ_mul (fun j _ => (x+(j:ℝ)-((n+1:ℕ):ℝ)/2)^m) n]
  congr 1 <;> apply sum_congr rfl <;> intro j _ <;> push_cast <;> ring

@[simp] theorem shiftMoment_zero (m : ℕ) (x : ℝ) : shiftMoment 0 m x = x^m := by
  simp [shiftMoment]

private theorem shift2 (n : ℕ) (x : ℝ) : shiftMoment n 2 x =
    (2:ℝ)^n*(x^2+((n:ℝ)/4)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [shiftMoment_succ,ih,ih,pow_succ]; push_cast; ring

theorem moment2 (n : ℕ) : shiftMoment n 2 0 = (2:ℝ)^n*((n:ℝ)/4) := by
  simpa using shift2 n 0

private theorem shift4 (n : ℕ) (x : ℝ) : shiftMoment n 4 x =
    (2:ℝ)^n*(x^4+6*x^2*((n:ℝ)/4)+((3*(n:ℝ)^2-2*(n:ℝ))/16)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [shiftMoment_succ,ih,ih,pow_succ]; push_cast; ring

theorem moment4 (n : ℕ) : shiftMoment n 4 0 = (2:ℝ)^n*((3*(n:ℝ)^2-2*(n:ℝ))/16) := by
  simpa using shift4 n 0

private theorem shift6 (n : ℕ) (x : ℝ) : shiftMoment n 6 x =
    (2:ℝ)^n*(x^6+15*x^4*((n:ℝ)/4)+15*x^2*((3*(n:ℝ)^2-2*(n:ℝ))/16)+((15*(n:ℝ)^3-30*(n:ℝ)^2+16*(n:ℝ))/64)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [shiftMoment_succ,ih,ih,pow_succ]; push_cast; ring

theorem moment6 (n : ℕ) : shiftMoment n 6 0 = (2:ℝ)^n*((15*(n:ℝ)^3-30*(n:ℝ)^2+16*(n:ℝ))/64) := by
  simpa using shift6 n 0

private theorem shift8 (n : ℕ) (x : ℝ) : shiftMoment n 8 x =
    (2:ℝ)^n*(x^8+28*x^6*((n:ℝ)/4)+70*x^4*((3*(n:ℝ)^2-2*(n:ℝ))/16)+28*x^2*((15*(n:ℝ)^3-30*(n:ℝ)^2+16*(n:ℝ))/64)+((105*(n:ℝ)^4-420*(n:ℝ)^3+588*(n:ℝ)^2-272*(n:ℝ))/256)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [shiftMoment_succ,ih,ih,pow_succ]; push_cast; ring

theorem moment8 (n : ℕ) : shiftMoment n 8 0 = (2:ℝ)^n*((105*(n:ℝ)^4-420*(n:ℝ)^3+588*(n:ℝ)^2-272*(n:ℝ))/256) := by
  simpa using shift8 n 0

theorem variance_eq (n : ℕ) : (2/3:ℝ)*shiftMoment n 2 0 = (2:ℝ)^n*n/6 := by
  rw [moment2]
  ring

theorem fourthCoefficient {n : ℕ} (hn : 0<n) :
    ((-2/3:ℝ)*shiftMoment n 4 0)/(24*((2/3:ℝ)*shiftMoment n 2 0)^2) =
      -(3-2/(n:ℝ))/(16*2^n) := by
  rw [moment4,variance_eq]
  have hn' : (n:ℝ)≠0 := by positivity
  field_simp
  ring

theorem sixthCoefficient {n : ℕ} (hn : 0<n) :
    ((26/9:ℝ)*shiftMoment n 6 0)/(720*((2/3:ℝ)*shiftMoment n 2 0)^3) =
      (13/960:ℝ)*(15-30/(n:ℝ)+16/(n:ℝ)^2)/((2:ℝ)^n)^2 := by
  rw [moment6,variance_eq]
  have hn' : (n:ℝ)≠0 := by positivity
  field_simp
  ring

theorem squaredFourthCoefficient {n : ℕ} (hn : 0<n) :
    (((-2/3:ℝ)*shiftMoment n 4 0)/(24*((2/3:ℝ)*shiftMoment n 2 0)^2))^2/2 =
      (3-2/(n:ℝ))^2/(512*((2:ℝ)^n)^2) := by
  rw [fourthCoefficient hn]
  ring

theorem absoluteFourthAtZero {n : ℕ} (hn : 0<n) :
    |((-2/3:ℝ)*shiftMoment n 4 0)/(24*((2/3:ℝ)*shiftMoment n 2 0)^2)| *
      (3/Real.sqrt (2*Real.pi)) = 3*(3-2/(n:ℝ))/(16*2^n*Real.sqrt (2*Real.pi)) := by
  rw [fourthCoefficient hn,abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ)<16*2^n)]
  have hge : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hle : (2:ℝ)/(n:ℝ) ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  ring

end MO8573
end
end

section
open Finset
noncomputable section
namespace MO8573



theorem literal_even_decomposition {n : ℕ} (hn : 0<n) (k : ℕ) :
    literalMoment n (2*k) = shiftMoment n (2*k) 0+
      ∑ j ∈ range (n-1), (((j+1:ℕ):ℝ)-(n:ℝ)/2)^(2*k) := by
  let f (j : ℕ) := ((j:ℝ)-(n:ℝ)/2)^(2*k)
  have hsym : f 0 = f n := by
    dsimp [f]
    rw [Nat.cast_zero,zero_sub,show (n:ℝ)-(n:ℝ)/2 = (n:ℝ)/2 by ring]
    rw [pow_mul,pow_mul,neg_sq]
  have hb : shiftMoment n (2*k) 0 =
      (∑ j ∈ range n, (n.choose (j+1):ℝ)*f (j+1))+f 0 := by
    simp only [shiftMoment,zero_add]
    rw [sum_range_succ']
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
    rfl
  have he : (∑ j ∈ range n, f (j+1)) = (∑ j ∈ range (n-1), f (j+1))+f n := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [sum_range_succ]
    rfl
  rw [hb,hsym]
  change (∑ j ∈ range n, (((n.choose (j+1)+1:ℕ):ℝ))*f (j+1)) =
    ((∑ j ∈ range n, (n.choose (j+1):ℝ)*f (j+1))+f n)+∑ j ∈ range (n-1), f (j+1)
  simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,sum_add_distrib,he]
  ac_rfl

theorem literal_moment_bounds {n : ℕ} (hn : 0<n) (k : ℕ) :
    0 ≤ literalMoment n (2*k)-shiftMoment n (2*k) 0 ∧
    literalMoment n (2*k)-shiftMoment n (2*k) 0 ≤ ((n-1:ℕ):ℝ)*((n:ℝ)/2)^(2*k) := by
  rw [literal_even_decomposition hn,add_sub_cancel_left]
  constructor
  · exact sum_nonneg fun j _ => by rw [pow_mul]; positivity
  · calc
      _ ≤ ∑ _j ∈ range (n-1), ((n:ℝ)/2)^(2*k) := by
        apply sum_le_sum
        intro j hj
        have hjn : ((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast (show j+1≤n by have := mem_range.mp hj; omega)
        calc
          _ = |((j+1:ℕ):ℝ)-(n:ℝ)/2|^(2*k) := by rw [pow_mul,pow_mul,sq_abs]
          _ ≤ _ := by
            apply pow_le_pow_left₀ (abs_nonneg _)
            rw [abs_le]
            exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (j+1)],by linarith⟩
      _ = _ := by simp

private theorem unweighted_two (n : ℕ) (x : ℝ) :
    (∑ j ∈ range (n+1), (x+(j:ℝ)-(n:ℝ)/2)^2) =
      ((n:ℝ)+1)*x^2+n*(n+1:ℝ)*(n+2:ℝ)/12 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h (j : ℕ) : x+(j:ℝ)-((n+1:ℕ):ℝ)/2 = (x-1/2)+(j:ℝ)-(n:ℝ)/2 := by push_cast; ring
    simp_rw [h]
    rw [ih]
    push_cast
    ring

theorem literal_variance {n : ℕ} (hn : 0<n) :
    (2/3:ℝ)*literalMoment n 2 = (2:ℝ)^n*n/6+(n:ℝ)*(n-1:ℝ)*(n-2:ℝ)/18 := by
  have hd := literal_even_decomposition hn 1
  norm_num only [Nat.mul_one] at hd
  let f (j : ℕ) := ((j:ℝ)-(n:ℝ)/2)^2
  have hs : (∑ j ∈ range (n+1), f j) = (∑ j ∈ range (n-1), f (j+1))+f n+f 0 := by
    rw [sum_range_succ']
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [sum_range_succ]
    rfl
  have h := unweighted_two n 0
  simp only [zero_add,zero_pow (by decide : 2≠0),mul_zero] at h
  change (∑ j ∈ range (n+1), f j) = _ at h
  rw [hs] at h
  dsimp [f] at h
  rw [hd,moment2]
  push_cast at h ⊢
  linarith

/-- Division-free identity including frequencies at which an endpoint factor vanishes. -/
theorem literal_product {M : Type*} [CommMonoid M] {n : ℕ} (hn : 0<n)
    (f : ℕ → M) (h : f 0=f n) :
    (∏ j ∈ range n, (f (j+1))^(n.choose (j+1)+1)) =
      (∏ j ∈ range (n+1), (f j)^(n.choose j))*(∏ j ∈ range (n-1), f (j+1)) := by
  have he : (∏ j ∈ range n, f (j+1)) = (∏ j ∈ range (n-1), f (j+1))*f n := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [prod_range_succ]
    rfl
  rw [prod_range_succ' (fun j => (f j)^(n.choose j))]
  simp only [pow_succ,prod_mul_distrib,Nat.choose_zero_right,pow_zero,one_mul,he,h]
  ac_rfl

end MO8573
end
end

section
open Finset
noncomputable section
namespace MO8573

theorem literalCF_as_printed {n : ℕ} (hn : 0<n) (s : ℝ) :
    literalCF n s = ∏ j ∈ range n,
      ternaryCF ((((j:ℝ)+1)-n/2)*s)^(n.choose (j+1)+1) := by
  let b (j : ℕ) := ternaryCF (((j:ℝ)-n/2)*s)
  have hend : b 0 = b n := by
    dsimp [b,ternaryCF]
    simp only [Nat.cast_zero,zero_sub]
    rw [show -((n:ℝ)/2)*s= -(((n:ℝ)-n/2)*s) by ring,Real.cos_neg]
  simpa only [b,Nat.cast_add_one,literalCF,binomCF] using (literal_product hn b hend).symm

end MO8573
end
end

section
open Finset MeasureTheory Real
noncomputable section
namespace MO8573





private theorem latticeCF_cons (a : ℤ) (w : List ℤ) (s : ℝ) :
    latticeCF (a::w) s = ternaryCF ((a:ℝ)*s)*latticeCF w s := rfl

theorem latticeCF_append (a b : List ℤ) (s : ℝ) :
    latticeCF (a++b) s = latticeCF a s*latticeCF b s := by
  induction a with
  | nil => simp [latticeCF]
  | cons j a ih => rw [List.cons_append,latticeCF_cons,latticeCF_cons,ih,mul_assoc]

theorem latticeCF_replicate (a : ℤ) (n : ℕ) (s : ℝ) :
    latticeCF (List.replicate n a) s = (ternaryCF ((a:ℝ)*s))^n := by
  induction n with
  | zero => simp [latticeCF]
  | succ n ih => rw [List.replicate_succ,latticeCF_cons,ih,pow_succ']

theorem latticeCF_blocks (f : ℕ → ℕ) (w : ℕ → ℤ) (a : ℕ) (s : ℝ) :
    latticeCF ((List.range a).flatMap (fun i => List.replicate (f i) (w i))) s =
      ∏ j ∈ range a,(ternaryCF (((w j):ℝ)*s))^(f j) := by
  induction a with
  | zero => simp [latticeCF]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,latticeCF_append,prod_range_succ,ih]
    simp [latticeCF_replicate]

theorem binomialWeights_CF (k : ℕ) (s : ℝ) : latticeCF (binomialWeights k) s = binomCF (2*k) s := by
  rw [binomialWeights,latticeCF_blocks]
  unfold binomCF
  apply prod_congr rfl
  intro i _
  push_cast
  congr 3
  ring

theorem literalWeights_CF {k : ℕ} (hk : 0<k) (s : ℝ) :
    latticeCF (literalWeights k) s = literalCF (2*k) s := by
  rw [literalWeights,latticeCF_blocks,literalCF_as_printed (by omega : 0<2*k)]
  apply prod_congr rfl
  intro i _
  push_cast
  congr 3
  ring

end MO8573
end
end

section
open MeasureTheory ProbabilityTheory Complex Polynomial
open scoped ENNReal ContDiff
noncomputable section
namespace MO8573




theorem gaussianKernel_smooth : ContDiff ℝ ∞ gaussianKernel := by
  unfold gaussianKernel
  fun_prop

theorem gaussianKernel_iterate (k : ℕ) (z : ℝ) :
    iteratedDeriv k gaussianKernel z = (-1:ℝ)^k * aeval z (hermite k) * gaussianKernel z := by
  rw [iteratedDeriv_eq_iterate]
  exact deriv_gaussian_eq_hermite_mul_gaussian k z

theorem iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    iteratedDeriv k (fun t => (f t : ℂ)) = fun t => ((iteratedDeriv k f t : ℝ) : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,ih]
    funext t
    have hd : DifferentiableAt ℝ (iteratedDeriv k f) t :=
      ((hf.of_le (show (↑(k+1:ℕ):ℕ∞ω) ≤ (∞ : ℕ∞ω) from mod_cast le_top)).differentiable_iteratedDeriv' k).differentiableAt
    exact hd.hasDerivAt.ofReal_comp.deriv

theorem standard_charFun : charFun (gaussianReal 0 1) = fun t => (gaussianKernel t : ℂ) := by
  funext t
  rw [charFun_gaussianReal]
  simp [gaussianKernel,Complex.ofReal_exp]

/-- Fourier transforms of the Gaussian moments at any order. -/
theorem normal_moment_transform (k : ℕ) (z : ℝ) :
    I^k * (∫ t : ℝ, (t:ℂ)^k * exp ((z:ℂ)*t*I) ∂gaussianReal 0 1) =
      (((-1:ℝ)^k * aeval z (hermite k) * gaussianKernel z : ℝ) : ℂ) := by
  have hm : MemLp id (k : ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by simp)
  rw [← iteratedDeriv_charFun hm,standard_charFun,iteratedDeriv_ofReal gaussianKernel_smooth]
  exact congrArg Complex.ofReal (gaussianKernel_iterate k z)

end MO8573
end
end

section
open ProbabilityTheory MeasureTheory Complex Polynomial
open scoped ENNReal NNReal
noncomputable section
namespace MO8573



theorem hermite_four_eval (z : ℝ) : aeval z (hermite 4) = H4 z := by
  have h₂ : (aeval z) (2 : ℤ[X]) = (2 : ℝ) := map_ofNat _ _
  norm_num [hermite,Polynomial.derivative_mul,H4,h₂]
  ring

theorem oscillatory_integrable (k : ℕ) (z : ℝ) :
    Integrable (fun t : ℝ => (t:ℂ)^k * exp ((z:ℂ)*t*I)) (gaussianReal 0 1) := by
  have h : MemLp id (k : ℝ≥0∞) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  apply h.integrable_norm_pow'.mono' (by fun_prop)
  filter_upwards with t
  simp [Complex.norm_exp]

theorem re_gaussian_moment (k : ℕ) (z : ℝ) :
    (∫ t : ℝ, (t:ℂ)^k*exp ((z:ℂ)*t*I) ∂gaussianReal 0 1).re =
      ∫ t : ℝ, t^k * Real.cos (z*t) ∂gaussianReal 0 1 := by
  apply (integral_re (oscillatory_integrable k z)).symm.trans
  apply integral_congr_ae
  filter_upwards with t
  change (((t:ℂ)^k) * exp ((z:ℂ)*t*I)).re = _
  rw [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero]

theorem normal_moment_zero (z : ℝ) :
    (∫ t : ℝ, Real.cos (z*t) ∂gaussianReal 0 1) = gaussianKernel z := by
  have h := congrArg Complex.re (normal_moment_transform 0 z)
  simp only [pow_zero,one_mul,hermite_zero,map_one,one_mul,Complex.ofReal_re] at h
  simpa using (re_gaussian_moment 0 z).symm.trans (by simpa using h)

theorem normal_moment_four (z : ℝ) :
    (∫ t : ℝ, t^4 * Real.cos (z*t) ∂gaussianReal 0 1) = H4 z * gaussianKernel z := by
  have h := congrArg Complex.re (normal_moment_transform 4 z)
  rw [show I^4=(1:ℂ) by rw [show 4=2*2 by rfl,pow_mul,I_sq]; norm_num,one_mul] at h
  rw [←re_gaussian_moment 4 z]
  rw [hermite_four_eval,show (-1:ℝ)^4=1 by norm_num,one_mul,Complex.ofReal_re] at h
  exact h

theorem scaled_normal_moment (f : ℝ → ℝ) :
    (∫ t, gaussianKernel t*f t) = Real.sqrt (2*Real.pi)*(∫ t, f t ∂gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [gaussianPDFReal,gaussianKernel,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul]
  rw [show -(t ^ 2 / 2) = -t ^ 2 / 2 by ring]
  have h : Real.sqrt (2*Real.pi) ≠ 0 := by positivity
  field_simp

theorem gaussianKernel_moment_integrable (k : ℕ) :
    Integrable (fun t : ℝ => t^k*gaussianKernel t) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
    (show (-1:ℝ)<(k:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) k])
  convert h using 2 with t
  rw [Real.rpow_natCast]
  congr 2
  unfold gaussianKernel
  congr 1
  ring

theorem oscillatory_kernel_integrable (k : ℕ) (z : ℝ) :
    Integrable (fun t : ℝ => gaussianKernel t*(t^k*Real.cos (z*t))) := by
  apply (gaussianKernel_moment_integrable k).norm.mono' (by
    apply Continuous.aestronglyMeasurable
    unfold gaussianKernel
    fun_prop)
  filter_upwards with t
  simp only [Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ |gaussianKernel t| * (|t^k| * 1) := by
      gcongr
      exact Real.abs_cos_le_one _
    _ = _ := by ring

theorem first_fourier_inversion (c z : ℝ) :
    (∫ t : ℝ, Real.cos (z*t)*(gaussianKernel t*(1+c*t^4))) =
      2*Real.pi*(normalDensity z*(1+c*H4 z)) := by
  have h₀ := scaled_normal_moment (fun t => Real.cos (z*t))
  have h₄ := scaled_normal_moment (fun t => t^4*Real.cos (z*t))
  rw [normal_moment_zero] at h₀
  rw [normal_moment_four] at h₄
  let f (u : ℝ) := gaussianKernel u * Real.cos (z*u)
  let g (u : ℝ) := gaussianKernel u * (u^4*Real.cos (z*u))
  have hf : Integrable f := by simpa [f] using oscillatory_kernel_integrable 0 z
  have hg : Integrable g := oscillatory_kernel_integrable 4 z
  have he : (fun t : ℝ => Real.cos (z*t)*(gaussianKernel t*(1+c*t^4))) =
      fun t => f t + c*g t := by funext t; dsimp [f,g]; ring
  rw [he,integral_add hf (hg.const_mul c),integral_const_mul]
  change (∫ t, gaussianKernel t*Real.cos (z*t)) + c*(∫ t, gaussianKernel t*(t^4*Real.cos (z*t))) = _
  rw [h₀,h₄]
  unfold normalDensity
  have hs := Real.sq_sqrt (by positivity : 0≤2*Real.pi)
  have hp : Real.sqrt (2*Real.pi)≠0 := by positivity
  field_simp
  nlinarith only [congrArg (fun v => v*(gaussianKernel z*(1+c*H4 z))) hs]

end MO8573
end
end

section
open Finset
noncomputable section
namespace MO8573

theorem binomialCosh (n : ℕ) (t x : ℝ) :
    ∑ j ∈ range (n+1), (n.choose j:ℝ)*Real.cosh (t*(x+(j:ℝ)-(n:ℝ)/2)) =
      Real.cosh (t*x)*(2*Real.cosh (t/2))^n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_choose_succ_mul (fun j _ => Real.cosh (t*(x+(j:ℝ)-((n+1:ℕ):ℝ)/2))) n]
    have h₁ (j : ℕ) : x+(j:ℝ)-((n+1:ℕ):ℝ)/2 = (x-1/2)+j-(n:ℝ)/2 := by push_cast; ring
    have h₂ (j : ℕ) : x+((j+1:ℕ):ℝ)-((n+1:ℕ):ℝ)/2 = (x+1/2)+j-(n:ℝ)/2 := by push_cast; ring
    simp only [h₂,h₁,ih,pow_succ]
    rw [show t*(x-1/2)=t*x-t/2 by ring,show t*(x+1/2)=t*x+t/2 by ring,
      Real.cosh_sub,Real.cosh_add]
    ring

private theorem even_term_le_cosh (y : ℝ) (k : ℕ) :
    y^(2*k) ≤ ((2*k).factorial:ℝ)*Real.cosh y := by
  have h := y.hasSum_cosh.summable.sum_le_tsum ({k}:Finset ℕ) (fun i _ => by
    rw [pow_mul]
    positivity)
  rw [y.hasSum_cosh.tsum_eq] at h
  simp only [sum_singleton] at h
  have hf : (0:ℝ) < (2*k).factorial := by positivity
  linarith [(div_le_iff₀ hf).mp h]

/-- A uniform arbitrary-order moment bound, with an explicit constant independent of n. -/
theorem evenMoment_bound {n : ℕ} (hn : 0<n) (k : ℕ) :
    shiftMoment n (2*k) 0 ≤ ((2*k).factorial:ℝ)*Real.exp (1/8)*(2:ℝ)^n*(n:ℝ)^k := by
  let s := Real.sqrt (n:ℝ)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0<s := Real.sqrt_pos.mpr hn'
  have hss : s^2=(n:ℝ) := Real.sq_sqrt hn'.le
  have hterm (a : ℝ) : a^(2*k) ≤ (n:ℝ)^k*((2*k).factorial:ℝ)*Real.cosh (s⁻¹*a) := by
    have he : a^(2*k) = (n:ℝ)^k * (s⁻¹*a)^(2*k) := by
      rw [← hss,← pow_mul,← mul_pow]
      field_simp
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left (even_term_le_cosh _ _) (by positivity)
  have hcos : (Real.cosh (s⁻¹/2))^n ≤ Real.exp (1/8) := by
    apply (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) n).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [← hss]
    field_simp
    norm_num
  unfold shiftMoment
  calc
    _ ≤ ∑ j ∈ range (n+1), ((n:ℝ)^k*((2*k).factorial:ℝ))*
        ((n.choose j:ℝ)*Real.cosh (s⁻¹*(0+(j:ℝ)-(n:ℝ)/2))) := by
      apply sum_le_sum
      intro j _
      simpa only [mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul_of_nonneg_left (hterm (0+(j:ℝ)-(n:ℝ)/2)) (Nat.cast_nonneg (α:=ℝ) (n.choose j))
    _ = ((n:ℝ)^k*((2*k).factorial:ℝ)) * ((2:ℝ)^n * (Real.cosh (s⁻¹/2))^n) := by
      rw [← mul_sum,binomialCosh]
      simp [mul_pow]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ (n:ℝ)^k*((2*k).factorial:ℝ)*(2:ℝ)^n)
      linarith

end MO8573
end
end

section
noncomputable section
namespace MO8573

/-- n^k is dominated by 2^n with an explicit k-dependent constant. -/
theorem polynomial_le_dyadic (n k : ℕ) :
    (n:ℝ)^k ≤ ((k.factorial:ℝ)/(Real.log 2)^k)*2^n := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.pow_div_factorial_le_exp ((n:ℝ)*Real.log 2)
    (mul_nonneg (Nat.cast_nonneg _) hl.le) k
  rw [mul_pow,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  have h' := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

theorem literal_all_even_bound {n : ℕ} (hn : 0<n) (k : ℕ) :
    literalMoment n (2*k) ≤
      (((2*k).factorial:ℝ)*Real.exp (1/8)+((k+1).factorial:ℝ)/(Real.log 2)^(k+1))*
        (2:ℝ)^n*(n:ℝ)^k := by
  have he := (literal_moment_bounds hn k).2
  have hb := evenMoment_bound hn k
  have hn' : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(n:ℝ)/2)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (n:ℝ)/2 ≤ n) (2*k)
  have hd : literalMoment n (2*k)-shiftMoment n (2*k) 0 ≤ (n:ℝ)^(k+1)*(n:ℝ)^k := by
    apply he.trans
    apply (mul_le_mul hn' hpow (by positivity) (by positivity)).trans
    rw [show 2*k=k+k by omega,pow_add,pow_succ]
    ring_nf
    rfl
  have hp := mul_le_mul_of_nonneg_right (polynomial_le_dyadic n (k+1)) (by positivity : (0:ℝ)≤(n:ℝ)^k)
  linarith

end MO8573
end
end

section
open Filter
open scoped Topology
noncomputable section
namespace MO8573







def arrayMomentConst (k : ℕ) : ℝ :=
  ((2*k).factorial:ℝ)*Real.exp (1/8)+((k+1).factorial:ℝ)/(Real.log 2)^(k+1)

theorem arrayMomentConst_pos (k : ℕ) : 0<arrayMomentConst k := by
  have : 0<Real.log 2 := Real.log_pos (by norm_num)
  unfold arrayMomentConst
  positivity

theorem arrayMoment_nonneg (l : Bool) (n k : ℕ) : 0≤arrayMoment l n (2*k) := by
  cases l <;> simp only [arrayMoment,Bool.false_eq_true,if_false,if_true,literalMoment,shiftMoment] <;>
    apply Finset.sum_nonneg <;> intros <;> rw [pow_mul] <;> positivity

theorem arrayMoment_bound (l : Bool) {n : ℕ} (hn : 0<n) (k : ℕ) :
    arrayMoment l n (2*k) ≤ arrayMomentConst k*(2:ℝ)^n*(n:ℝ)^k := by
  cases l with
  | true => exact literal_all_even_bound hn k
  | false =>
    apply (evenMoment_bound hn k).trans
    have : 0<Real.log 2 := Real.log_pos (by norm_num)
    unfold arrayMomentConst
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_add_of_nonneg_right
    positivity

private theorem variance_lower (l : Bool) {n : ℕ} (hn : 0<n) :
    (2:ℝ)^n*n/6 ≤ (2/3:ℝ)*arrayMoment l n 2 := by
  rw [← variance_eq]
  cases l with
  | false => rfl
  | true =>
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (literal_moment_bounds hn 1).1) (by norm_num)

theorem arraySigma_sq (l : Bool) (n : ℕ) : (arraySigma l n)^2 = (2/3:ℝ)*arrayMoment l n 2 :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (arrayMoment_nonneg l n 1))

theorem arraySigma_sq_lower (l : Bool) {n : ℕ} (hn : 0<n) :
    (2:ℝ)^n*n/6 ≤ (arraySigma l n)^2 := by rw [arraySigma_sq];exact variance_lower l hn

theorem arraySigma_pos (l : Bool) {n : ℕ} (hn : 0<n) : 0<arraySigma l n :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (variance_lower l hn))

theorem arraySigma_sq_upper_eventually (l : Bool) :
    ∀ᶠ n : ℕ in atTop, (arraySigma l n)^2 ≤ (2:ℝ)^n*n := by
  have hpow := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).eventually_lt_const
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [hpow,eventually_gt_atTop 2] with n ht hn
  have hN := (div_lt_one (by positivity : (0:ℝ)<2^n)).mp ht
  rw [arraySigma_sq]
  cases l with
  | false =>
    change (2/3:ℝ)*shiftMoment n 2 0 ≤ _
    rw [variance_eq]
    linarith [show 0≤(2:ℝ)^n*n by positivity]
  | true =>
    change (2/3:ℝ)*literalMoment n 2 ≤ _
    rw [literal_variance (by omega)]
    have hn' : (2:ℝ) < n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hN.le (Nat.cast_nonneg (α:=ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show (0:ℝ)≤3*n-2 by linarith)]

theorem arraySigma_ge_square_eventually (l : Bool) : ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 ≤ arraySigma l n := by
  have hpow := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ)<2)).eventually_lt_const
    (show (0:ℝ)<1/6 by norm_num)
  filter_upwards [hpow,eventually_gt_atTop 0] with n ht hn
  have hN := (div_lt_iff₀ (by positivity : (0:ℝ)<2^n)).mp ht
  have hσ := arraySigma_sq_lower l hn
  have hσp := arraySigma_pos l hn
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  apply (sq_le_sq₀ (sq_nonneg (n:ℝ)) hσp.le).mp
  nlinarith [mul_le_mul_of_nonneg_right hN.le hn0]

theorem arraySmallWeights (l : Bool) : ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, ∀ u : ℝ, |u| ≤ n →
    |((j:ℝ)-n/2)*(u/arraySigma l n)| ≤ 1 := by
  filter_upwards [arraySigma_ge_square_eventually l,eventually_gt_atTop 0] with n hb hn
  have hσp := arraySigma_pos l hn
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  intro j hj u hu
  have hj' : (j:ℝ)≤n := by exact_mod_cast hj
  have ha : |(j:ℝ)-n/2| ≤ n := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j],by linarith⟩
  rw [abs_mul,abs_div,abs_of_pos hσp,mul_div_assoc',div_le_one hσp]
  exact (mul_le_mul ha hu (abs_nonneg _) hn0).trans (by simpa [sq] using hb)

theorem normalized_even_bound (l : Bool) {n : ℕ} (hn : 0<n) (k : ℕ) :
    arrayMoment l n (2*k)/(arraySigma l n)^(2*k) ≤
      arrayMomentConst k*6^k*(2:ℝ)^n/((2:ℝ)^n)^k := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hpos := arraySigma_pos l hn
  have hlo := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(2:ℝ)^n*n/6) (arraySigma_sq_lower l hn) k
  rw [pow_mul]
  calc
    _ ≤ (arrayMomentConst k*(2:ℝ)^n*(n:ℝ)^k)/(((2:ℝ)^n*n/6)^k) :=
      div_le_div₀ (by positivity [arrayMomentConst_pos k]) (arrayMoment_bound l hn k) (by positivity) hlo
    _ = _ := by rw [div_pow,mul_pow];field_simp

theorem arrayFourth_bounds (l : Bool) {n : ℕ} (hn : 0<n) :
    0 ≤ arrayFourth l n ∧ arrayFourth l n ≤ arrayMomentConst 2/(2:ℝ)^n := by
  have h := normalized_even_bound l hn 2
  have hσ := arraySigma_pos l hn
  constructor
  · exact div_nonneg (arrayMoment_nonneg l n 2) (by positivity)
  · unfold arrayFourth
    norm_num only [Nat.reduceMul,reduceCtorEq] at h
    calc
      _ = (arrayMoment l n 4/(arraySigma l n)^4)/36 := by ring
      _ ≤ _ := by
        apply (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤36)).trans
        apply le_of_eq
        field_simp

theorem arraySixth_bounds (l : Bool) {n : ℕ} (hn : 0<n) :
    0 ≤ arrayMoment l n 6/(arraySigma l n)^6 ∧
      arrayMoment l n 6/(arraySigma l n)^6 ≤ (216*arrayMomentConst 3)/((2:ℝ)^n)^2 := by
  have h := normalized_even_bound l hn 3
  norm_num only [Nat.reduceMul] at h
  refine ⟨div_nonneg (arrayMoment_nonneg l n 3) (by positivity),h.trans (le_of_eq ?_)⟩
  field_simp

theorem natSquare_le_dyadic_eventually : ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 ≤ (2:ℝ)^n := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).eventually_lt_const
    (show (0:ℝ)<1 by norm_num)] with n h
  exact ((div_lt_one (by positivity)).mp h).le

theorem arraySigma_le_dyadic_eventually (l : Bool) : ∀ᶠ n : ℕ in atTop, arraySigma l n ≤ (2:ℝ)^n := by
  filter_upwards [arraySigma_sq_upper_eventually l] with n h
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  change (arraySigma l n)^2 ≤ ((2:ℝ)^n)^2
  have hn : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (show n<2^n from Nat.lt_two_pow_self).le
  nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ)≤2^n)]

theorem cutoff_le_pi_sigma_eventually (l : Bool) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ Real.pi*arraySigma l n := by
  filter_upwards [arraySigma_ge_square_eventually l,eventually_gt_atTop 0] with n h hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hσ := arraySigma_pos l hn
  nlinarith [Real.pi_gt_three,mul_nonneg (show 0≤Real.pi-1 by linarith [Real.pi_gt_three]) hσ.le,
    mul_nonneg (sub_nonneg.mpr hn') (Nat.cast_nonneg (α:=ℝ) n)]

end MO8573
end
end

section
open Finset
noncomputable section
namespace MO8573

def arrayWeights (literal : Bool) (n j : ℕ) : ℕ :=
  if literal then if j=0 then 0 else n.choose j+1 else n.choose j

def arrayCF (literal : Bool) (n : ℕ) (t : ℝ) : ℝ :=
  if literal then literalCF n t else binomCF n t

theorem arrayMoment_as_sum (l : Bool) (n m : ℕ) :
    arrayMoment l n m = ∑ j ∈ range (n+1), (arrayWeights l n j:ℝ)*((j:ℝ)-n/2)^m := by
  cases l with
  | false => simp [arrayWeights,arrayMoment,shiftMoment]
  | true =>
    rw [sum_range_succ']
    simp [arrayWeights,arrayMoment,literalMoment]

theorem arrayCF_as_product (l : Bool) {n : ℕ} (hn : 0<n) (t : ℝ) :
    arrayCF l n t = ∏ j ∈ range (n+1), ternaryCF (((j:ℝ)-n/2)*t)^(arrayWeights l n j) := by
  cases l with
  | false => rfl
  | true =>
    rw [prod_range_succ']
    simp [arrayWeights,arrayCF,literalCF_as_printed hn]

end MO8573
end
end

section
open MeasureTheory Real Filter
noncomputable section
namespace MO8573

theorem weighted_CF (l : Bool) {k : ℕ} (hk : 0<k) (t : ℝ) :
    latticeCF (weights l k) t = arrayCF l (2*k) t := by
  cases l
  · exact binomialWeights_CF k t
  · exact literalWeights_CF hk t

/-- Fourier inversion converts an integrated central expansion and two absolute
tail bounds into a point-probability error independent of the lattice index. -/
theorem fourier_transfer (w : List ℤ) (m : ℤ) {σ r : ℝ} (hσ : 0<σ) (hr : 0≤r)
    (hrσ : r≤σ*π) (F G : ℝ → ℝ) (hw : ∀ t, latticeCF w t = F t)
    (hG : Continuous G) (hgi : Integrable (fun t => cos ((m/σ)*t)*G t))
    {value ε₁ ε₂ ε₃ : ℝ}
    (hg : (∫ t : ℝ, cos ((m/σ)*t)*G t) = 2*π*value)
    (hc : |∫ t in -r..r, cos ((m/σ)*t)*(F (t/σ)-G t)| ≤ ε₁)
    (ht : |σ*(∫ t in -π..π, if r≤|σ*t| then cos ((m:ℝ)*t)*F t else 0)|≤ε₂)
    (hgt : |∫ t : ℝ, if r≤|t| then cos ((m/σ)*t)*G t else 0|≤ε₃) :
    |σ*latticeMass w m-value| ≤ (ε₁+ε₂+ε₃)/(2*π) := by
  let A (t : ℝ) := cos (((m:ℝ)/σ)*t)*F (t/σ)
  let B (t : ℝ) := cos (((m:ℝ)/σ)*t)*G t
  let D (t : ℝ) := cos ((m:ℝ)*t)*F t
  have hF : Continuous F := (funext hw) ▸ continuous_latticeCF w
  have hD : Continuous D := (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hF
  have hA : Continuous A := (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
    (hF.comp (continuous_id.div_const σ))
  have hB : Continuous B := (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hG
  have hid : (fun t : ℝ => D (t/σ)) = A := by
    funext t
    dsimp [D,A]
    rw [mul_div_left_comm]
    ring_nf
  have hs := scaled_split hσ hr hrσ D hD
  rw [hid] at hs
  have hinv : (∫ t in -π..π, D t) = 2*π*latticeMass w m := by
    simpa only [D,←hw] using lattice_inversion w m
  rw [hinv] at hs
  have hsg := split_integral hr hgi
  rw [hg] at hsg
  have he : (fun t : ℝ => cos ((m/σ)*t)*(F (t/σ)-G t)) = fun t => A t-B t := by
    funext t; dsimp [A,B]; ring
  rw [he,intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)] at hc
  change _ = (∫ t in -r..r, B t) + _ at hsg
  change |σ * (∫ t in -π..π, if r≤|σ*t| then D t else 0)|≤ε₂ at ht
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*π)).mpr
  rw [←abs_of_pos (by positivity : (0:ℝ)<2*π),←abs_mul,abs_le]
  rw [abs_le] at ht hc hgt
  constructor <;> nlinarith only [ht.1,ht.2,hc.1,hc.2,hgt.1,hgt.2,hs,hsg]

theorem even_atTop : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
  apply tendsto_atTop_mono (fun k => show k≤2*k by omega) tendsto_id

end MO8573
end
end

section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal
noncomputable section
namespace MO8573

theorem H4_zero : H4 0=3 := by norm_num [H4]
theorem gaussianKernel_zero : gaussianKernel 0=1 := by simp [gaussianKernel]

theorem sharp_gaussian_four (z : ℝ) : |H4 z*normalDensity z| ≤ 3/Real.sqrt (2*π) := by
  have hm : MemLp id (4:ℝ≥0∞) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  have hi : Integrable (fun t : ℝ => t^4) (gaussianReal 0 1) := by
    convert (hm.integrable_norm_pow' (p:=4)) using 2 with t
    simp [Real.norm_eq_abs,←abs_pow,abs_of_nonneg (show 0≤t^4 by positivity)]
  have hzero : (∫ t : ℝ, t^4 ∂gaussianReal 0 1)=3 := by
    simpa [H4_zero,gaussianKernel_zero] using normal_moment_four 0
  have h : |H4 z*gaussianKernel z|≤3 := by
    rw [←normal_moment_four,←hzero]
    apply (abs_integral_le_integral_abs).trans
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => abs_nonneg _)) hi
    filter_upwards with t
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤t^4)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (z*t))
      (by positivity : 0≤t^4)
  rw [normalDensity,←mul_div_assoc,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

theorem sharp_gaussian_four_at_zero :
    H4 0*normalDensity 0 = 3/Real.sqrt (2*π) := by
  rw [H4_zero,normalDensity,gaussianKernel_zero]
  ring

/-- An expansion uniform in all lattice points identifies its own optimal
first-order sup norm because its leading Hermite correction peaks at zero. -/
theorem sup_error {f : ℤ → ℝ} {σ a ε : ℝ} (ha : 0≤a) (_hε : 0≤ε)
    (h : ∀ m : ℤ, |f m-normalDensity (m/σ)*(1-a*H4 (m/σ))| ≤ ε) :
    |(⨆ m : ℤ, |f m-normalDensity (m/σ)|) - a*(3/Real.sqrt (2*π))| ≤ ε := by
  let M := (3:ℝ)/Real.sqrt (2*π)
  have hM : 0≤M := by dsimp [M]; positivity
  let W (m : ℤ) := |f m-normalDensity (m/σ)|
  have upper (m : ℤ) : W m ≤ a*M+ε := by
    set z : ℝ := (m:ℝ)/σ
    have he : f m-normalDensity z =
        (f m-normalDensity z*(1-a*H4 z)) - a*(H4 z*normalDensity z) := by ring
    change |f m-normalDensity z| ≤ _
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg ha]
    linarith [h m,mul_le_mul_of_nonneg_left (sharp_gaussian_four z) ha]
  have bdd : BddAbove (Set.range W) := ⟨a*M+ε,by rintro _ ⟨m,rfl⟩; exact upper m⟩
  have lo : a*M-ε≤W 0 := by
    have hz := h 0
    have hz' : normalDensity 0*H4 0=M := by rw [mul_comm]; exact sharp_gaussian_four_at_zero
    dsimp only [W] at ⊢
    simp only [Int.cast_zero,zero_div] at hz ⊢
    change a*M-ε≤|f 0-normalDensity 0|
    have eq : normalDensity 0*(1-a*H4 0)=normalDensity 0-a*M := by
      rw [←hz']; ring
    rw [eq,abs_le] at hz
    linarith [neg_abs_le (f 0-normalDensity 0)]
  change |(⨆ m, W m)-a*M|≤ε
  rw [abs_le]
  exact ⟨by linarith [le_ciSup bdd (0:ℤ)],by linarith [ciSup_le upper]⟩

end MO8573
end
end

section
open Finset Real Set
noncomputable section
namespace MO8573

theorem cos_quartic_bound (x : ℝ) :
    |cos x - (1-x^2/2+x^4/24)| ≤ x^6/720 := by
  by_cases h : 0=x
  · subst x; norm_num
  obtain ⟨y,-,hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=5) h
    Real.contDiff_cos.contDiffOn
  have hd (j : ℕ) : iteratedDerivWithin j cos (uIcc 0 x) 0 = iteratedDeriv j cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h) Real.contDiff_cos.contDiffAt left_mem_uIcc
  have hc : taylorWithinEval cos 5 (uIcc 0 x) 0 x = 1-x^2/2+x^4/24 := by
    rw [taylor_within_apply]
    norm_num [sum_range_succ,hd,iteratedDeriv_succ,Nat.factorial,smul_eq_mul]
    ring
  rw [←hc,hT,abs_div,abs_mul]
  norm_num [Nat.factorial,abs_of_nonneg (show 0≤x^6 by positivity)]
  have hv := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one y)
    (show 0≤x^6 by positivity)
  nlinarith

theorem ternaryCF_central_pos {x : ℝ} (hx : |x|≤1) : 0<ternaryCF x := by
  have hsq : x^2 ≤ 1 := by simpa using (sq_le_sq.mpr (show |x|≤|(1:ℝ)| by simpa using hx))
  unfold ternaryCF
  linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]

/-- One symmetric ternary sign has quartic log coefficient -1/36. -/
theorem log_ternaryCF_quartic {x : ℝ} (hx : |x|≤1) :
    |log (ternaryCF x) + x^2/3 + x^4/36| ≤ x^6 := by
  let q := 2*(1-cos x)/3
  let a := x^2/3
  have hx2 : x^2 ≤ 1 := by simpa using (sq_le_sq.mpr (show |x|≤|(1:ℝ)| by simpa using hx))
  have hx64 : x^6 ≤ x^4 := by nlinarith [mul_nonneg (show 0≤x^4 by positivity) (sub_nonneg.mpr hx2)]
  have hq : 0≤q := by dsimp [q]; linarith [Real.cos_le_one x]
  have hqa : q≤a := by dsimp [q,a]; linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]
  have ha : 0≤a := by dsimp [a]; positivity
  have hq1 : q ≤ 1/3 := hqa.trans (by dsimp [a]; linarith)
  have hp : ternaryCF x = 1-q := by unfold ternaryCF q; ring
  have hh := Real.abs_log_sub_add_sum_range_le (x:=q) (by rw [abs_of_nonneg hq]; linarith) 2
  norm_num [sum_range_succ,abs_of_nonneg hq] at hh
  have hlog : |q+q^2/2+log (1-q)| ≤ 2*q^3 := by
    apply hh.trans
    apply (div_le_iff₀ (by linarith : 0<1-q)).2
    nlinarith [mul_nonneg (show 0≤q^3 by positivity) (show 0≤1-2*q by linarith)]
  have hcos := abs_le.mp (cos_quartic_bound x)
  have hr : |q-a+x^4/36| ≤ x^6/1080 := by
    dsimp [q,a]; exact abs_le.mpr ⟨by linarith [hcos.2],by linarith [hcos.1]⟩
  have hdiff : a-q ≤ x^4/30 := by linarith [(abs_le.mp hr).1]
  have hdiff2 : a^2-q^2 ≤ (x^4/30)*(2*a) := by
    calc
      a^2-q^2 = (a-q)*(a+q) := by ring
      _ ≤ _ := mul_le_mul hdiff (by linarith) (by linarith) (by positivity)
  have hq3 := pow_le_pow_left₀ hq hqa 3
  have hs := abs_le.mp hlog
  rw [hp,abs_le]
  dsimp [a] at hq3 hdiff2 hqa hr
  have hdiff0 := sq_le_sq' (show -(x^2/3) ≤ q by linarith) hqa
  constructor <;> nlinarith [(abs_le.mp hr).1,(abs_le.mp hr).2,hs.1,hs.2]

theorem weighted_log_quartic {ι : Type*} (s : Finset ι) (w : ι → ℕ) (z : ι → ℝ)
    (hz : ∀ i ∈ s, |z i| ≤ 1) :
    |∑ i ∈ s, (w i : ℝ) * (log (ternaryCF (z i)) + (z i)^2/3 + (z i)^4/36)| ≤
      ∑ i ∈ s, (w i : ℝ)*(z i)^6 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (log_ternaryCF_quartic (hz i hi)) (Nat.cast_nonneg _)

theorem log_weighted_product {ι : Type*} (T : Finset ι) (w : ι → ℕ) (a : ι → ℝ) (s : ℝ)
    (h : ∀ j ∈ T, |a j*s|≤1) :
    |log (∏ j ∈ T, (ternaryCF (a j*s))^w j) +
      (∑ j ∈ T, (w j : ℝ)*(a j)^2)*s^2/3 + (∑ j ∈ T, (w j : ℝ)*(a j)^4)*s^4/36| ≤
       (∑ j ∈ T, (w j : ℝ)*(a j)^6)*s^6 := by
  rw [Real.log_prod (fun j hj => pow_ne_zero _ (ternaryCF_central_pos (h j hj)).ne')]
  simp only [log_pow]
  have ht := weighted_log_quartic T w (fun j => a j*s) h
  simpa only [mul_pow,div_eq_mul_inv,mul_add,Finset.sum_add_distrib,Finset.sum_mul,
    mul_assoc] using ht

theorem log_binomCF_quartic (n : ℕ) (s : ℝ)
    (h : ∀ j ∈ range (n+1), |((j:ℝ)-n/2)*s| ≤ 1) :
    |log (binomCF n s) + shiftMoment n 2 0*s^2/3 + shiftMoment n 4 0*s^4/36| ≤
      shiftMoment n 6 0*s^6 := by
  simpa only [binomCF,shiftMoment,zero_add] using
    log_weighted_product (range (n+1)) n.choose (fun j => (j:ℝ)-n/2) s h

theorem log_binomCF_standardized {n : ℕ} (hn : 0<n) (u σ : ℝ) (hσ : 0<σ)
    (hv : σ^2 = (2/3:ℝ)*shiftMoment n 2 0)
    (hc : ∀ j ∈ range (n+1), |((j:ℝ)-n/2)*(u/σ)| ≤ 1) :
    |log (binomCF n (u/σ)) + u^2/2 + (3-2/(n:ℝ))*u^4/(16*2^n)| ≤
      shiftMoment n 6 0*(u/σ)^6 := by
  have h := log_binomCF_quartic n (u/σ) hc
  have v₂ : shiftMoment n 2 0*(u/σ)^2/3=u^2/2 := by
    field_simp
    nlinarith [congrArg (fun z : ℝ => z*u^2) hv]
  have q := fourthCoefficient hn
  rw [← hv] at q
  have v₄ : shiftMoment n 4 0*(u/σ)^4/36 = (3-2/(n:ℝ))*u^4/(16*2^n) := by
    field_simp at q ⊢
    nlinarith [congrArg (fun z : ℝ => z*u^4) q]
  simpa only [v₂,v₄] using h

end MO8573
end
end

section
open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
namespace MO8573

/-- Exponentiate a log remainder, keeping the quartic perturbation separate. -/
theorem central_exp_bound {p v a e : ℝ} (hp : 0<p) (ha : 0≤a) (ha1 : a≤1)
    (he : |e|≤1) (hlog : log p+v+a=e) :
    |p-exp (-v)*(1-a)| ≤ exp (-v)*(2*|e|+a^2) := by
  have ha' : |-a|≤1 := by rwa [abs_neg,abs_of_nonneg ha]
  have hae := abs_exp_sub_one_sub_id_le ha'
  have hee := abs_exp_sub_one_le he
  have hex : exp (-a)≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hp' : p=exp (-v)*(exp (-a)*exp e) := by
    rw [←exp_add,←exp_add,show -v+(-a+e)=log p by linarith,exp_log hp]
  rw [hp',←mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  calc
    _ = |exp (-a)*(exp e-1)+(exp (-a)-1-(-a))| := by congr 1; ring
    _ ≤ |exp (-a)*(exp e-1)|+|exp (-a)-1-(-a)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_pos (exp_pos _)]
      have h₁ := mul_le_mul hex hee (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
      nlinarith

theorem gaussian_monomial_integrable (k : ℕ) :
    Integrable (fun u : ℝ => gaussianKernel u*u^k) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
    (show (-1:ℝ)<(k:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) k])
  apply h.congr (Filter.Eventually.of_forall fun u => ?_)
  change u^(k:ℝ)*exp (-(1/2:ℝ)*u^2)=_
  rw [Real.rpow_natCast,gaussianKernel,show -(1/2:ℝ)*u^2= -(u^2/2) by ring,mul_comm]

def centerMajorant (A B u : ℝ) : ℝ :=
  A*(gaussianKernel u*u^6)+B*(gaussianKernel u*u^8)

theorem centerMajorant_integrable (A B : ℝ) : Integrable (centerMajorant A B) :=
  ((gaussian_monomial_integrable 6).const_mul A).add
    ((gaussian_monomial_integrable 8).const_mul B)

theorem majorant_integral_bound {n : ℕ} {f : ℝ→ℝ} {A B D : ℝ} (hA : 0≤A)
    (hB : 0≤B) (hD : 0<D) (h : ∀ u : ℝ, |u| ≤ n → |f u| ≤ centerMajorant A B u/D) :
    |∫ u in -(n:ℝ)..n, f u| ≤ (∫ u : ℝ, centerMajorant A B u)/D := by
  have hI := (centerMajorant_integrable A B).div_const D
  have hn : -(n:ℝ)≤n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hi := intervalIntegral.norm_integral_le_of_norm_le (f:=f) hn
    (Filter.Eventually.of_forall fun u hu => by
      simpa only [Real.norm_eq_abs] using h u (abs_le.mpr ⟨hu.1.le,hu.2⟩))
    hI.intervalIntegrable
  rw [Real.norm_eq_abs] at hi
  apply hi.trans
  rw [intervalIntegral.integral_of_le hn,← integral_div]
  exact setIntegral_le_integral hI (Filter.Eventually.of_forall fun u => by
    unfold centerMajorant gaussianKernel
    positivity)

end MO8573
end
end

section
open MeasureTheory Real Finset Filter
open scoped Topology
noncomputable section
namespace MO8573

theorem array_center_log (l : Bool) {n : ℕ} (hn : 0<n) (u : ℝ)
    (h : ∀ j ∈ range (n+1), |((j:ℝ)-n/2)*(u/arraySigma l n)|≤1) :
    0<arrayCF l n (u/arraySigma l n) ∧
    |log (arrayCF l n (u/arraySigma l n))+u^2/2+arrayFourth l n*u^4| ≤
       (arrayMoment l n 6/(arraySigma l n)^6)*u^6 := by
  have hp := arraySigma_pos l hn
  have hv := arraySigma_sq l n
  have H := log_weighted_product (range (n+1)) (arrayWeights l n)
    (fun j => (j:ℝ)-n/2) (u/arraySigma l n) h
  rw [←arrayCF_as_product l hn,←arrayMoment_as_sum,←arrayMoment_as_sum,←arrayMoment_as_sum] at H
  refine ⟨?_,?_⟩
  · rw [arrayCF_as_product l hn]
    exact prod_pos fun j hj => pow_pos (ternaryCF_central_pos (h j hj)) _
  · have h₂ : arrayMoment l n 2*(u/arraySigma l n)^2/3=u^2/2 := by
      field_simp
      nlinarith [congrArg (fun z : ℝ => z*u^2) hv]
    have h₄ : arrayMoment l n 4*(u/arraySigma l n)^4/36=arrayFourth l n*u^4 := by
      unfold arrayFourth
      ring
    have h₆ : arrayMoment l n 6*(u/arraySigma l n)^6=(arrayMoment l n 6/(arraySigma l n)^6)*u^6 := by ring
    simpa only [h₂,h₄,h₆] using H

private theorem centerSmall (A : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, A*(n:ℝ)^k/(2:ℝ)^n ≤ 1 := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).const_mul A
  have hzero : A*0<(1:ℝ) := by simp
  filter_upwards [ht.eventually_lt_const hzero] with n h
  simpa only [mul_div_assoc] using h.le

/-- A common integrable majorant, for the printed and binomial conventions. -/
theorem array_center_pointwise (l : Bool) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ n →
    |arrayCF l n (u/arraySigma l n)-gaussianKernel u*(1-arrayFourth l n*u^4)| ≤
      centerMajorant (432*arrayMomentConst 3) ((arrayMomentConst 2)^2) u/((2:ℝ)^n)^2 := by
  filter_upwards [eventually_gt_atTop 0,arraySmallWeights l,centerSmall (arrayMomentConst 2) 4,
    centerSmall (216*arrayMomentConst 3) 6] with n hn hw h₄ h₆
  intro u hu
  let N := (2:ℝ)^n
  have hN : 1≤N := one_le_pow₀ (by norm_num)
  have hpN : 0<N := by dsimp [N]; positivity
  let a := arrayFourth l n*u^4
  let e := log (arrayCF l n (u/arraySigma l n))+u^2/2+a
  have HL := array_center_log l hn u (fun j hj => hw j (by have := mem_range.mp hj; omega) u hu)
  have hb := arrayFourth_bounds l hn
  have h6 := arraySixth_bounds l hn
  have hc := arrayMomentConst_pos 3
  have hc' := arrayMomentConst_pos 2
  have hu4 : u^4≤(n:ℝ)^4 := by simpa only [←abs_pow,abs_of_nonneg (show 0≤u^4 by positivity)] using pow_le_pow_left₀ (abs_nonneg u) hu 4
  have hu6 : u^6≤(n:ℝ)^6 := by simpa only [←abs_pow,abs_of_nonneg (show 0≤u^6 by positivity)] using pow_le_pow_left₀ (abs_nonneg u) hu 6
  have h₁ : a≤(arrayMomentConst 2/N)*u^4 := mul_le_mul_of_nonneg_right hb.2 (by positivity)
  have ha : 0≤a := mul_nonneg hb.1 (by positivity)
  have ha1 : a≤1 := h₁.trans ((mul_le_mul_of_nonneg_left hu4 (by positivity)).trans
    (by simpa only [N,div_mul_eq_mul_div] using h₄))
  have h₂ : |e| ≤ ((216*arrayMomentConst 3)/N^2)*u^6 :=
    HL.2.trans (mul_le_mul_of_nonneg_right h6.2 (by positivity))
  have he : |e|≤1 := by
    apply h₂.trans
    have hnn : (216*arrayMomentConst 3)/N^2≤(216*arrayMomentConst 3)/N :=
      div_le_div_of_nonneg_left (by positivity) hpN (by nlinarith)
    calc
      _ ≤ ((216*arrayMomentConst 3)/N)*(n:ℝ)^6 := mul_le_mul hnn hu6 (by positivity) (by positivity)
      _ ≤ 1 := by simpa only [N,div_mul_eq_mul_div] using h₆
  have hs := central_exp_bound HL.1 ha ha1 he (show log (arrayCF l n (u/arraySigma l n))+u^2/2+a=e by rfl)
  have hsq := pow_le_pow_left₀ ha h₁ 2
  apply hs.trans
  unfold centerMajorant gaussianKernel
  change exp (-(u^2/2))*(2*|e|+a^2) ≤ _
  calc
    _ ≤ exp (-(u^2/2))*(2*(((216*arrayMomentConst 3)/N^2)*u^6)+((arrayMomentConst 2/N)*u^4)^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ = _ := by dsimp [N]; ring

theorem array_center_integral (l : Bool) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ phase : ℝ→ℝ, (∀ u, |phase u|≤1) →
      |∫ u in -(n:ℝ)..n, phase u*(arrayCF l n (u/arraySigma l n)-
        gaussianKernel u*(1-arrayFourth l n*u^4))| ≤ C/((2:ℝ)^n)^2 := by
  refine ⟨∫ u : ℝ, centerMajorant (432*arrayMomentConst 3) ((arrayMomentConst 2)^2) u,?_⟩
  filter_upwards [array_center_pointwise l] with n hn
  intro phase hp
  apply majorant_integral_bound (by positivity [arrayMomentConst_pos 3]) (by positivity) (by positivity)
  intro u hu
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hp u) (abs_nonneg _)).trans (by simpa only [one_mul] using hn u hu)

end MO8573
end
end

section
open MeasureTheory Real Set
noncomputable section
namespace MO8573

/-- At normalized distance n or more the full-period bound is exponentially small in n². -/
theorem minor_frequency_bound {n : ℕ} {σ θ : ℝ} {F : ℝ → ℝ} (_hσ : 0<σ)
    (hvar : σ^2 ≤ (2:ℝ)^n*n) (hc : (n:ℝ)^2 ≤ (2:ℝ)^n)
    (hf : ∀ s : ℝ, |s| ≤ π → |F s| ≤ exp (-(2:ℝ)^n/6 * min 1 (n*(s^2/(2*π^2)))))
    (hθ : |θ| ≤ π) (hu : (n:ℝ) ≤ |σ*θ|) :
    |F θ| ≤ exp (-((n:ℝ)^2/(12*π^2))) := by
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have hp := Real.pi_gt_three
  have hp2 : 1 ≤ 2*π^2 := by nlinarith [sq_nonneg (π-3)]
  have hs : (n:ℝ)^2 ≤ σ^2*θ^2 := by
    have hh := sq_le_sq.mpr (show |(n:ℝ)| ≤ |σ*θ| by simpa [abs_of_nonneg hn] using hu)
    simpa only [mul_pow] using hh
  have hst := hs.trans (mul_le_mul_of_nonneg_right hvar (sq_nonneg θ))
  apply (hf θ hθ).trans
  apply Real.exp_le_exp.mpr
  rcases le_total 1 ((n:ℝ)*(θ^2/(2*π^2))) with h1|h1
  · rw [min_eq_left h1]
    have h := (hc.trans (le_mul_of_one_le_right (by positivity) hp2))
    field_simp
    nlinarith
  · rw [min_eq_right h1]
    field_simp
    nlinarith

/-- A Gaussian tail at distance n dominates any prescribed inverse dyadic power. -/
theorem quadratic_tail_to_dyadic {n K : ℕ} (hn : 12*π^2*(K:ℝ) ≤ n) :
    exp (-((n:ℝ)^2/(12*π^2))) ≤ 1/(((2:ℝ)^n)^K) := by
  have h : ((K:ℝ)*n) ≤ (n:ℝ)^2/(12*π^2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) n)]
  have h2 : (2:ℝ)^n ≤ exp n := by
    have he : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa only [←Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) he n
  calc
    _ ≤ exp (-((K:ℝ)*n)) := Real.exp_le_exp.mpr (neg_le_neg h)
    _ = 1/(exp (n:ℝ))^K := by rw [Real.exp_neg,Real.exp_nat_mul,one_div]
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h2 _)

/-- Bound the normalized discarded integral in Fourier inversion. This applies to
any real phase factor of absolute value at most one, uniformly in its lattice index. -/
theorem minor_integral {n K : ℕ} {σ : ℝ} {F phase : ℝ → ℝ}
    (hσ : 0<σ) (hvar : σ^2 ≤ (2:ℝ)^n*n) (hc : (n:ℝ)^2 ≤ (2:ℝ)^n)
    (hsz : σ ≤ (2:ℝ)^n) (hn : 12*π^2*((K+1:ℕ):ℝ) ≤ n)
    (hf : ∀ s : ℝ, |s| ≤ π → |F s| ≤ exp (-(2:ℝ)^n/6 * min 1 (n*(s^2/(2*π^2)))))
    (hp : ∀ θ, |phase θ|≤1) :
    |σ * ∫ θ in -π..π, if (n:ℝ) ≤ |σ*θ| then phase θ*F θ else 0|
      ≤ 2*π/(((2:ℝ)^n)^K) := by
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (C := 1/(((2:ℝ)^n)^(K+1)))
    (f := fun θ : ℝ => if (n:ℝ)≤|σ*θ| then phase θ*F θ else 0)
    (by
      intro θ hθ
      rw [uIoc_of_le (by linarith [Real.pi_pos] : -π≤π)] at hθ
      have hθ' : |θ|≤π := abs_le.mpr ⟨hθ.1.le,hθ.2⟩
      split_ifs with h
      · rw [Real.norm_eq_abs,abs_mul]
        apply (mul_le_mul_of_nonneg_right (hp θ) (abs_nonneg _)).trans
        rw [one_mul]
        exact (minor_frequency_bound hσ hvar hc hf hθ' h).trans (quadratic_tail_to_dyadic hn)
      · simp)
  simp only [Real.norm_eq_abs,sub_neg_eq_add,abs_of_nonneg (by positivity : 0≤π+π)] at hI
  rw [abs_mul,abs_of_pos hσ]
  apply (mul_le_mul hsz hI (abs_nonneg _) (by positivity)).trans
  rw [pow_succ]
  field_simp
  ring_nf
  norm_num

end MO8573
end
end

section
open MeasureTheory Real Filter
noncomputable section
namespace MO8573

theorem array_minor_integral_eventually (l : Bool) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ phase : ℝ → ℝ, (∀ θ, |phase θ|≤1) →
      |arraySigma l n * ∫ θ in -π..π, if (n:ℝ)≤|arraySigma l n*θ| then
        phase θ*arrayCF l n θ else 0| ≤ 2*π/((2:ℝ)^n)^K := by
  obtain ⟨k,hk⟩ := exists_nat_ge (12*π^2*((K+1:ℕ):ℝ))
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0,arraySigma_sq_upper_eventually l,
    natSquare_le_dyadic_eventually,arraySigma_le_dyadic_eventually l] with n hk' hn hvar hc hsz
  intro phase hphase
  apply minor_integral (arraySigma_pos l hn) hvar hc hsz (hk.trans (by exact_mod_cast hk')) _ hphase
  intro s hs
  cases l
  · exact binomCF_gaussian_tail n s hs
  · exact literalCF_gaussian_tail n s hs

theorem first_array_tail_eventually (l : Bool) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℤ,
      |arraySigma l n * ∫ θ in -π..π, if (n:ℝ)≤|arraySigma l n*θ| then
        cos ((m:ℝ)*θ)*arrayCF l n θ else 0| ≤ 2*π/((2:ℝ)^n)^2 := by
  filter_upwards [array_minor_integral_eventually l 2] with n hn
  exact fun m => hn (fun θ => cos ((m:ℝ)*θ)) (fun θ => abs_cos_le_one _)

end MO8573
end
end

section
open MeasureTheory Real
noncomputable section
namespace MO8573

def gaussianMajorant (k : ℕ) (u : ℝ) := (1+|u|^k)*exp (-(1/4)*u^2)

theorem gaussianMajorant_nonneg (k : ℕ) (u : ℝ) : 0≤gaussianMajorant k u := by
  unfold gaussianMajorant
  positivity

theorem gaussianMajorant_integrable (k : ℕ) : Integrable (gaussianMajorant k) := by
  have h0 := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  have hk := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
    (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (-1:ℝ)<k)).norm
  change Integrable (fun x : ℝ => (1+|x|^k)*exp (-(1/4)*x^2))
  simpa only [Pi.add_def,add_mul,one_mul,Real.rpow_natCast,Real.norm_eq_abs,abs_mul,
    abs_pow,abs_of_pos (Real.exp_pos _)] using h0.add hk

def gaussianMomentBound (k : ℕ) : ℝ := ∫ u : ℝ, gaussianMajorant k u

theorem gaussianMomentBound_nonneg (k : ℕ) : 0≤gaussianMomentBound k :=
  integral_nonneg (gaussianMajorant_nonneg k)

/-- A Gaussian times any uniformly polynomially bounded multiplier has
arbitrarily small dyadic tails beyond the standardized cutoff n. -/
theorem gaussian_minor_integral {n K k : ℕ} {C : ℝ} {f : ℝ → ℝ} (hC : 0≤C)
    (hn : 12*π^2*(K:ℝ) ≤ n) (hf : ∀ u, |f u| ≤ C*(1+|u|^k)) :
    |∫ u : ℝ, if (n:ℝ)≤|u| then f u*exp (-(u^2/2)) else 0| ≤
      C*gaussianMomentBound k / ((2:ℝ)^n)^K := by
  let d := 1/(((2:ℝ)^n)^K)
  have hd : 0≤d := by dsimp [d]; positivity
  have htail (u : ℝ) (hu : (n:ℝ)≤|u|) : exp (-(u^2/4)) ≤ d := by
    apply le_trans _ (quadratic_tail_to_dyadic hn)
    apply Real.exp_le_exp.mpr
    have hu' : (n:ℝ)^2 ≤ u^2 := sq_le_sq.mpr (by simpa using hu)
    have hπ := Real.pi_gt_three
    have hπ' : 4 ≤ 12*π^2 := by nlinarith [sq_nonneg (π-3)]
    have hs := div_le_div_of_nonneg_left (sq_nonneg (n:ℝ)) (by norm_num : (0:ℝ)<4) hπ'
    linarith
  have hpt (u : ℝ) : ‖if (n:ℝ)≤|u| then f u*exp (-(u^2/2)) else 0‖ ≤
      (C*d)*gaussianMajorant k u := by
    split_ifs with hu
    · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      rw [show -(u^2/2)=-(1/4)*u^2+ -(u^2/4) by ring,Real.exp_add]
      calc
        _ ≤ (C*(1+|u|^k))*(exp (-(1/4)*u^2)*d) := mul_le_mul (hf u)
          (mul_le_mul_of_nonneg_left (htail u hu) (Real.exp_pos _).le) (by positivity) (by positivity)
        _ = _ := by unfold gaussianMajorant; ring
    · simpa using mul_nonneg (mul_nonneg hC hd) (gaussianMajorant_nonneg k u)
  have hh := norm_integral_le_of_norm_le ((gaussianMajorant_integrable k).const_mul (C*d))
    (Filter.Eventually.of_forall hpt)
  rw [Real.norm_eq_abs,integral_const_mul] at hh
  change _ ≤ C*d*gaussianMomentBound k at hh
  exact hh.trans_eq (by dsimp [d]; ring)

/-- The first Edgeworth approximation, uniformly over the oscillation and the coefficient. -/
theorem first_gaussian_tail_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ c : ℝ, |c|≤1 → ∀ z : ℝ,
      |∫ t : ℝ, if (n:ℝ)≤|t| then
        cos (z*t)*(gaussianKernel t*(1+c*t^4)) else 0| ≤
        gaussianMomentBound 4 / ((2:ℝ)^n)^2 := by
  obtain ⟨k,hk⟩ := exists_nat_ge (12*π^2*(2:ℝ))
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  intro c hc z
  have hf (t : ℝ) : |cos (z*t)*(1+c*t^4)| ≤ (1:ℝ)*(1+|t|^4) := by
    rw [abs_mul,one_mul]
    apply (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans
    rw [one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_one,abs_mul,abs_pow]
    linarith [mul_le_mul_of_nonneg_right hc (show 0≤|t|^4 by positivity)]
  have hh := gaussian_minor_integral (n:=n) (K:=2) (k:=4) (by norm_num : (0:ℝ)≤1)
    (hk.trans (by exact_mod_cast hn)) hf
  simpa only [gaussianKernel,mul_assoc,mul_left_comm,mul_comm,one_mul,mul_one] using hh

end MO8573
end
end

section
open MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace MO8573





theorem fourth_eventually_le_one (l : Bool) : ∀ᶠ n : ℕ in atTop, |arrayFourth l n|≤1 := by
  have hg : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_gt_atTop 0,hg.eventually_ge_atTop (arrayMomentConst 2)] with n hn h
  rw [abs_of_nonneg (arrayFourth_bounds l hn).1]
  exact (arrayFourth_bounds l hn).2.trans ((div_le_one (by positivity)).mpr h)

/-- The first local Edgeworth expansion is uniform over the entire integer lattice. -/
theorem uniform_first (l : Bool) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℤ,
      let n := 2*k
      let σ := arraySigma l n
      let z := (m:ℝ)/σ
      |σ*pointMass l k m-normalDensity z*(1-arrayFourth l n*H4 z)|≤C/((2:ℝ)^n)^2 := by
  obtain ⟨C,hc⟩ := array_center_integral l
  let D := (|C|+2*π+|gaussianMomentBound 4|+1)/(2*π)
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  filter_upwards [even_atTop.eventually hc,even_atTop.eventually (first_array_tail_eventually l),
    even_atTop.eventually first_gaussian_tail_eventually,even_atTop.eventually (fourth_eventually_le_one l),
    even_atTop.eventually (cutoff_le_pi_sigma_eventually l), eventually_gt_atTop 0] with k hc ht hg ha hs hk
  intro m
  let n := 2*k
  let σ := arraySigma l n
  let a := arrayFourth l n
  let z := (m:ℝ)/σ
  let G (t : ℝ) := gaussianKernel t*(1-a*t^4)
  have hσ : 0<σ := arraySigma_pos l (by dsimp [n]; omega)
  have hG : Continuous G := by
    dsimp [G,gaussianKernel]
    fun_prop
  have hgi : Integrable (fun t : ℝ => cos (z*t)*G t) := by
    have h0 := oscillatory_kernel_integrable 0 z
    have h4 := (oscillatory_kernel_integrable 4 z).const_mul a
    apply (h0.sub h4).congr
    filter_upwards with t
    dsimp [G]
    ring
  have hid := first_fourier_inversion (-a) z
  simp only [neg_mul,←sub_eq_add_neg] at hid
  have htail := hg (-a) (by simpa only [abs_neg] using ha) z
  simp only [neg_mul,←sub_eq_add_neg] at htail
  have h := fourier_transfer (weights l k) m hσ (r:=(n:ℝ)) (by positivity)
    (by rw [mul_comm σ π]; exact hs) (arrayCF l n) G (weighted_CF l hk) hG hgi hid
    (hc (fun u => cos (z*u)) (fun u => abs_cos_le_one _)) (ht m) htail
  apply h.trans
  have hN : 0<((2:ℝ)^n)^2 := by positivity
  dsimp [D]
  field_simp
  nlinarith [le_abs_self C,le_abs_self (gaussianMomentBound 4),Real.pi_pos]

theorem corrected_sup (l : Bool) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop,
      |gaussianError l k-arrayFourth l (2*k)*(3/Real.sqrt (2*π))|≤C/((2:ℝ)^(2*k))^2 := by
  obtain ⟨C,hC,he⟩ := uniform_first l
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with k hk hk0
  exact sup_error (f:=fun m => arraySigma l (2*k)*pointMass l k m)
    (σ:=arraySigma l (2*k)) (arrayFourth_bounds l (by omega : 0<2*k)).1 (by positivity) hk

end MO8573
end
end

section
open Filter
open scoped Topology
noncomputable section
namespace MO8573

theorem literal_normalized_moment_error (k : ℕ) :
    Tendsto (fun n : ℕ => (literalMoment n (2*k)-shiftMoment n (2*k) 0)/
      ((2:ℝ)^n*(n:ℝ)^k)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (0:ℝ))
    tendsto_const_nhds (tendsto_pow_const_div_const_pow_of_one_lt (k+1) (by norm_num : (1:ℝ)<2))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_nonneg (literal_moment_bounds hn k).1 (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have he := (literal_moment_bounds hn k).2
    have hnle : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(n:ℝ)/2) (by linarith : (n:ℝ)/2 ≤ n) (2*k)
    have hd := he.trans (mul_le_mul hnle hp (by positivity) (by positivity))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ)≤2^n)
    rw [show (n:ℝ)^(2*k)=(n:ℝ)^k*(n:ℝ)^k by rw [← pow_add]; congr 1; omega] at hm
    rw [pow_succ]
    linarith

private theorem literal_moment_transfer (k : ℕ) (c : ℝ)
    (h : Tendsto (fun n : ℕ => shiftMoment n (2*k) 0/((2:ℝ)^n*(n:ℝ)^k)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => literalMoment n (2*k)/((2:ℝ)^n*(n:ℝ)^k)) atTop (𝓝 c) := by
  simpa only [sub_div,sub_add_cancel,zero_add] using (literal_normalized_moment_error k).add h

theorem literal_second_limit :
    Tendsto (fun n : ℕ => literalMoment n 2/((2:ℝ)^n*(n:ℝ))) atTop (𝓝 (1/4)) := by
  simpa only [Nat.mul_one,pow_one] using
    literal_moment_transfer 1 (1/4) (by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [Nat.mul_one,pow_one,moment2]
      have hn' : (n:ℝ)≠0 := by positivity
      field_simp)

theorem literal_fourth_limit :
    Tendsto (fun n : ℕ => literalMoment n 4/((2:ℝ)^n*(n:ℝ)^2)) atTop (𝓝 (3/16)) := by
  apply literal_moment_transfer 2
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x:=(3/16:ℝ)) (f:=atTop (α:=ℕ))).sub (hi.const_mul (1/8))
  simp only [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ)≠0 := by positivity
  change 3/16-(1/8)*(n:ℝ)⁻¹ = shiftMoment n 4 0/_
  rw [moment4]
  field_simp
  ring

theorem literal_fourthCoefficient_limit :
    Tendsto (fun n : ℕ => (2:ℝ)^n*((-2/3:ℝ)*literalMoment n 4)/
      (24*((2/3:ℝ)*literalMoment n 2)^2)) atTop (𝓝 (-3/16)) := by
  have hq := (literal_fourth_limit.const_mul (-1/16)).div (literal_second_limit.pow 2) (by norm_num)
  norm_num at hq
  rw [show (-3/16:ℝ) = -(3/16) by ring]
  apply hq.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ)≠0 := by positivity
  dsimp
  field_simp
  ring

end MO8573
end
end

section
open Filter
open scoped Topology
noncomputable section
namespace MO8573

theorem arrayFourth_as_cumulant (l : Bool) (n : ℕ) :
    -arrayFourth l n = ((-2/3:ℝ)*arrayMoment l n 4)/(24*((2/3:ℝ)*arrayMoment l n 2)^2) := by
  unfold arrayFourth
  rw [show (arraySigma l n)^4=((arraySigma l n)^2)^2 by ring,arraySigma_sq]
  ring

theorem binomial_arrayFourth {n : ℕ} (hn : 0<n) :
    arrayFourth false n = (3-2/(n:ℝ))/(16*2^n) := by
  have h := (arrayFourth_as_cumulant false n).trans (fourthCoefficient hn)
  rw [neg_div] at h
  exact neg_injective h

theorem arrayFourth_scaled_limit (l : Bool) :
    Tendsto (fun n : ℕ => (2:ℝ)^n*arrayFourth l n) atTop (𝓝 (3/16)) := by
  cases l with
  | false =>
    have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht := (tendsto_const_nhds (x:=(3/16:ℝ)) (f:=atTop (α:=ℕ))).sub (hi.const_mul (1/8))
    simp only [mul_zero,sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [binomial_arrayFourth hn]
    have hn' : (n:ℝ)≠0 := by positivity
    field_simp
    ring
  | true =>
    have ht := literal_fourthCoefficient_limit.neg
    norm_num at ht
    apply ht.congr'
    filter_upwards with n
    have h := arrayFourth_as_cumulant true n
    change -arrayFourth true n = ((-2/3:ℝ)*literalMoment n 4)/(24*((2/3:ℝ)*literalMoment n 2)^2) at h
    linear_combination (2:ℝ)^n * h

end MO8573
end
end

section
open Filter Real
open scoped Topology
noncomputable section
namespace MO8573

/-- The exact leading error in the Gaussian lattice approximation, for either
of the two index conventions in the original question. -/
theorem sharp_limit (l : Bool) :
    Tendsto (fun k : ℕ => (2:ℝ)^(2*k)*gaussianError l k) atTop
      (𝓝 (9/(16*Real.sqrt (2*π)))) := by
  obtain ⟨C,_,hc⟩ := corrected_sup l
  let N (k : ℕ) := (2:ℝ)^(2*k)
  let M := (3:ℝ)/Real.sqrt (2*π)
  have hM : Tendsto (fun k : ℕ => (N k*arrayFourth l (2*k))*M) atTop (𝓝 ((3/16:ℝ)*M)) :=
    ((arrayFourth_scaled_limit l).comp even_atTop).mul_const M
  have hN : Tendsto N atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp even_atTop
  have hC : Tendsto (fun k => C/N k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hN
  have h := hM.sub hC
  have h' := hM.add hC
  simp only [sub_zero,add_zero] at h h'
  suffices Tendsto (fun k => N k*gaussianError l k) atTop (𝓝 ((3/16:ℝ)*M)) by
    convert this using 2
    dsimp [M]
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h h'
  all_goals
    filter_upwards [hc] with k hk
    have hp : 0<N k := by dsimp [N]; positivity
    change |gaussianError l k-arrayFourth l (2*k)*M| ≤ C/(N k)^2 at hk
    rw [abs_le] at hk
    obtain ⟨hl,hu⟩ := hk
    have hl' := mul_le_mul_of_nonneg_left hl hp.le
    have hu' := mul_le_mul_of_nonneg_left hu hp.le
    field_simp [hp.ne'] at hl' hu' ⊢
    nlinarith only [hl',hu']

end MO8573
end
end

section
open ProbabilityTheory MeasureTheory Polynomial Real
open Complex (I I_sq)
noncomputable section
namespace MO8573




private theorem hermite_poly_values (z : ℝ) :
    aeval z (hermite 6)=H6 z ∧ aeval z (hermite 8)=H8 z := by
  have h2 : (aeval z) (2 : ℤ[X]) = (2 : ℝ) := map_ofNat _ _
  have h6 : (aeval z) (6 : ℤ[X]) = (6 : ℝ) := map_ofNat _ _
  have h24 : (aeval z) (24 : ℤ[X]) = (24 : ℝ) := map_ofNat _ _
  constructor <;> norm_num [hermite,Polynomial.derivative_mul,H6,H8,h2,h6,h24] <;> ring

private theorem six_moment (z : ℝ) :
    (∫ t : ℝ, t^6*cos (z*t) ∂gaussianReal 0 1) = -(H6 z*gaussianKernel z) := by
  have h := congrArg Complex.re (normal_moment_transform 6 z)
  rw [show I^6=-(1:ℂ) by rw [show 6=2*3 by rfl,pow_mul,I_sq]; norm_num,
    neg_one_mul,Complex.neg_re,re_gaussian_moment,(hermite_poly_values z).1] at h
  norm_num at h
  linarith

private theorem eight_moment (z : ℝ) :
    (∫ t : ℝ, t^8*cos (z*t) ∂gaussianReal 0 1) = H8 z*gaussianKernel z := by
  have h := congrArg Complex.re (normal_moment_transform 8 z)
  rw [show I^8=(1:ℂ) by rw [show 8=2*4 by rfl,pow_mul,I_sq]; norm_num,
    one_mul,re_gaussian_moment,(hermite_poly_values z).2] at h
  rw [show (-1:ℝ)^8=1 by norm_num,one_mul,Complex.ofReal_re] at h
  exact h

theorem second_fourier_inversion (a b z : ℝ) :
    (∫ t : ℝ, cos (z*t)*(gaussianKernel t*(1-a*t^4-b*t^6+a^2*t^8/2))) =
      2*π*(normalDensity z*(1-a*H4 z+b*H6 z+a^2*H8 z/2)) := by
  let f (k : ℕ) (t : ℝ) := gaussianKernel t*(t^k*cos (z*t))
  have hi (k) : Integrable (f k) := oscillatory_kernel_integrable k z
  have hfirst := first_fourier_inversion (-a) z
  have h6 := scaled_normal_moment (fun t => t^6*cos (z*t))
  have h8 := scaled_normal_moment (fun t => t^8*cos (z*t))
  rw [six_moment] at h6
  rw [eight_moment] at h8
  let g (t : ℝ) := cos (z*t)*(gaussianKernel t*(1+(-a)*t^4))
  have hg : g = fun t => f 0 t - a*f 4 t := by funext t; dsimp [g,f]; ring
  have hgi : Integrable g := hg ▸ (hi 0).sub ((hi 4).const_mul a)
  have he : (fun t : ℝ => cos (z*t)*(gaussianKernel t*(1-a*t^4-b*t^6+a^2*t^8/2))) =
      fun t => (g t - b*f 6 t) + (a^2/2)*f 8 t := by funext t; dsimp [g,f]; ring
  rw [he,integral_add (f:=fun t => g t-b*f 6 t) (g:=fun t => (a^2/2)*f 8 t)
    (hgi.sub ((hi 6).const_mul b)) ((hi 8).const_mul _),
    integral_sub hgi ((hi 6).const_mul b),integral_const_mul,integral_const_mul]
  change (∫ t, g t) - b*(∫ t, f 6 t) + _*(∫ t, f 8 t) = _
  change (∫ t, f 6 t) = _ at h6
  change (∫ t, f 8 t) = _ at h8
  change (∫ t, g t) = _ at hfirst
  rw [hfirst,h6,h8]
  have hs := Real.sq_sqrt (by positivity : 0≤2*π)
  have hn : Real.sqrt (2*π)≠0 := by positivity
  have hid : Real.sqrt (2*π)*gaussianKernel z = 2*π*normalDensity z := by
    unfold normalDensity
    field_simp
    nlinarith only [congrArg (fun v => v*gaussianKernel z) hs]
  linear_combination (b*H6 z+a^2*H8 z/2)*hid

private theorem abs_pow_le_one_add_eighth (t : ℝ) {k : ℕ} (hk : k≤8) :
    |t|^k ≤ 1+|t|^8 := by
  rcases le_total |t| 1 with h|h
  · have hh := pow_le_one₀ (abs_nonneg _) h (n:=k)
    linarith [pow_nonneg (abs_nonneg t) 8]
  · linarith [pow_le_pow_right₀ h hk]

private theorem second_multiplier_bound {a b : ℝ} (ha : |a|≤1) (hb : |b|≤1) (z t : ℝ) :
    |cos (z*t)*(1-a*t^4-b*t^6+a^2*t^8/2)| ≤ 4*(1+|t|^8) := by
  have h4 := abs_pow_le_one_add_eighth t (by norm_num : 4≤8)
  have h6 := abs_pow_le_one_add_eighth t (by norm_num : 6≤8)
  have h8 := pow_nonneg (abs_nonneg t) 8
  have ha2 := pow_le_one₀ (abs_nonneg a) ha (n:=2)
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans
  rw [one_mul]
  have h₁ := abs_add_le (1:ℝ) (-(a*t^4))
  have h₂ := abs_add_le (1-a*t^4) (-(b*t^6))
  have h₃ := abs_add_le (1-a*t^4-b*t^6) (a^2*t^8/2)
  simp only [←sub_eq_add_neg,abs_neg,abs_mul,abs_pow,abs_div,abs_one,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₁ h₂ h₃
  linarith [mul_le_mul_of_nonneg_right ha (pow_nonneg (abs_nonneg t) 4),
    mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg t) 6),mul_le_mul_of_nonneg_right ha2 h8]

theorem second_gaussian_tail_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a b : ℝ, |a|≤1 → |b|≤1 → ∀ z : ℝ,
      |∫ t : ℝ, if (n:ℝ)≤|t| then
        cos (z*t)*(gaussianKernel t*(1-a*t^4-b*t^6+a^2*t^8/2)) else 0| ≤
        4*gaussianMomentBound 8 / ((2:ℝ)^n)^3 := by
  obtain ⟨k,hk⟩ := exists_nat_ge (12*π^2*(3:ℝ))
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  intro a b ha hb z
  have h := gaussian_minor_integral (n:=n) (K:=3) (k:=8) (by norm_num : (0:ℝ)≤4)
    (hk.trans (by exact_mod_cast hn)) (second_multiplier_bound ha hb z)
  simpa only [gaussianKernel,mul_assoc,mul_left_comm,mul_comm] using h

end MO8573
end
end

section
open Finset Real Set
noncomputable section
namespace MO8573

private theorem cos_sixth_bound (x : ℝ) :
    |cos x - (1-x^2/2+x^4/24-x^6/720)| ≤ x^8/40320 := by
  by_cases h : 0=x
  · subst x; norm_num
  obtain ⟨y,-,hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=7) h Real.contDiff_cos.contDiffOn
  have hd (j : ℕ) : iteratedDerivWithin j cos (uIcc 0 x) 0 = iteratedDeriv j cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h) Real.contDiff_cos.contDiffAt left_mem_uIcc
  have hc : taylorWithinEval cos 7 (uIcc 0 x) 0 x = 1-x^2/2+x^4/24-x^6/720 := by
    rw [taylor_within_apply]
    norm_num [sum_range_succ,hd,iteratedDeriv_succ,Nat.factorial,smul_eq_mul]
    ring
  rw [←hc,hT,abs_div,abs_mul]
  norm_num [Nat.factorial,abs_of_nonneg (show 0≤x^8 by positivity)]
  linarith [mul_le_mul_of_nonneg_right (Real.abs_cos_le_one y) (by positivity : 0 ≤ x^8)]

private def logCubic (q : ℝ) := q+q^2/2+q^3/3
private def cosineCubic (z : ℝ) := z/3-z^2/36+z^3/1080
private def targetCubic (z : ℝ) := z/3+z^2/36+13*z^3/3240

private theorem logCubic_lipschitz {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    |logCubic p-logCubic q| ≤ 3*|p-q| := by
  have he : logCubic p-logCubic q = (p-q)*(1+(p+q)/2+(p^2+p*q+q^2)/3) := by unfold logCubic; ring
  rw [he,abs_mul,abs_of_nonneg (by positivity [hp.1,hq.1] : 0 ≤ 1+(p+q)/2+(p^2+p*q+q^2)/3),mul_comm 3]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hpp := pow_le_one₀ hp.1 hp.2 (n:=2)
  have hqq := pow_le_one₀ hq.1 hq.2 (n:=2)
  have hpq := mul_le_mul hp.2 hq.2 hq.1 zero_le_one
  linarith [hp.2,hq.2]

private theorem cubicComposition_error {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    |logCubic (cosineCubic z)-targetCubic z| ≤ z^4 := by
  let R := (z^5-90*z^4+3780*z^3-90180*z^2+1263600*z-9039600)/3779136000
  have h (j : ℕ) := pow_le_one₀ hz.1 hz.2 (n:=j)
  have h' (j : ℕ) := pow_nonneg hz.1 j
  have hR : |R|≤1 := by
    rw [abs_le]
    dsimp [R]
    constructor <;> linarith [h 2,h 3,h 4,h 5,h' 2,h' 3,h' 4,h' 5,hz.1,hz.2]
  rw [show logCubic (cosineCubic z)-targetCubic z = z^4*R by
    dsimp [logCubic,cosineCubic,targetCubic,R]; ring, abs_mul,abs_of_nonneg (by positivity : 0 ≤ z^4)]
  exact mul_le_of_le_one_right (by positivity) hR

/-- True sixth-order logarithm of the ternary characteristic function, with a uniform cutoff. -/
theorem log_ternaryCF_sixth {x : ℝ} (hx : |x|≤1) :
    |log (ternaryCF x)+x^2/3+x^4/36+13*x^6/3240| ≤ 4*x^8 := by
  let z := x^2
  let q := 2*(1-cos x)/3
  have hz : z ∈ Icc (0:ℝ) 1 := ⟨by dsimp [z]; positivity,
    by simpa [z] using (sq_le_sq.mpr (show |x|≤|(1:ℝ)| by simpa using hx))⟩
  have hq : 0 ≤ q := by dsimp [q]; linarith [Real.cos_le_one x]
  have hqz : q ≤ z/3 := by dsimp [q,z]; linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]
  have hq1 : q ≤ 1/3 := by linarith [hz.2]
  have hp : cosineCubic z ∈ Icc (0:ℝ) 1 := by
    have h2 : z^2 ≤ z := by nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
    have h3 := pow_le_one₀ hz.1 hz.2 (n:=3)
    unfold cosineCubic
    constructor <;> linarith [hz.1,hz.2,pow_nonneg hz.1 3,sq_nonneg z]
  have hqerr : |q-cosineCubic z| ≤ z^4/60480 := by
    have hc := abs_le.mp (cos_sixth_bound x)
    dsimp [q,z,cosineCubic]
    rw [abs_le]
    constructor <;> linarith [hc.1,hc.2]
  have hqpow := pow_le_pow_left₀ hq (show q ≤ z by linarith [hz.1]) 4
  have hlog : |log (1-q)+logCubic q| ≤ 2*z^4 := by
    have hh := Real.abs_log_sub_add_sum_range_le (x:=q) (by rw [abs_of_nonneg hq]; linarith) 3
    norm_num [sum_range_succ,abs_of_nonneg hq] at hh
    apply le_trans _ (mul_le_mul_of_nonneg_left hqpow (by norm_num : (0:ℝ)≤2))
    calc
      _ = |q+q^2/2+q^3/3+log (1-q)| := by unfold logCubic; congr 1; ring
      _ ≤ _ := hh.trans (by
        apply (div_le_iff₀ (by linarith : 0<1-q)).mpr
        nlinarith [mul_nonneg (show 0≤q^4 by positivity) (show 0≤1-2*q by linarith)])
  have hc := cubicComposition_error hz
  have hl := logCubic_lipschitz hp (show q∈Set.Icc 0 1 from ⟨hq,by linarith⟩)
  rw [abs_sub_comm (cosineCubic z) q] at hl
  have he : log (ternaryCF x)+x^2/3+x^4/36+13*x^6/3240 =
      (log (1-q)+logCubic q) + (logCubic (cosineCubic z)-logCubic q) -
        (logCubic (cosineCubic z)-targetCubic z) := by
    rw [show ternaryCF x=1-q by dsimp [ternaryCF,q];ring]
    dsimp [targetCubic,z]
    ring
  rw [he,show x^8=z^4 by dsimp [z];ring]
  have hsum := abs_add_le (log (1-q)+logCubic q) (logCubic (cosineCubic z)-logCubic q)
  have htriangle := abs_sub (log (1-q)+logCubic q+(logCubic (cosineCubic z)-logCubic q))
    (logCubic (cosineCubic z)-targetCubic z)
  linarith [show 0≤z^4 by positivity]

end MO8573
end
end

section
open Finset
noncomputable section
namespace MO8573

/-- Finite multiplicities may be arbitrary. No division by a characteristic factor occurs. -/
theorem log_product_sixth {ι : Type*} (J : Finset ι) (a : ι → ℝ) (c : ι → ℕ) (t : ℝ)
    (h : ∀ j ∈ J, |a j*t|≤1) :
    |Real.log (∏ j ∈ J, ternaryCF (a j*t)^(c j))+
      (∑ j ∈ J, (c j:ℝ)*(a j)^2)*t^2/3+
      (∑ j ∈ J, (c j:ℝ)*(a j)^4)*t^4/36+
      13*(∑ j ∈ J, (c j:ℝ)*(a j)^6)*t^6/3240| ≤
      4*(∑ j ∈ J, (c j:ℝ)*(a j)^8)*t^8 := by
  classical
  rw [Real.log_prod (fun j hj => (pow_pos (ternaryCF_central_pos (h j hj)) _).ne')]
  simp only [Real.log_pow]
  have he :
      (∑ j ∈ J, (c j:ℝ)*Real.log (ternaryCF (a j*t)))+
      (∑ j ∈ J, (c j:ℝ)*(a j)^2)*t^2/3+
      (∑ j ∈ J, (c j:ℝ)*(a j)^4)*t^4/36+
      13*(∑ j ∈ J, (c j:ℝ)*(a j)^6)*t^6/3240 =
      ∑ j ∈ J, (c j:ℝ)*(Real.log (ternaryCF (a j*t))+(a j*t)^2/3+
        (a j*t)^4/36+13*(a j*t)^6/3240) := by
    simp only [mul_add,sum_add_distrib,mul_pow,Finset.sum_mul,Finset.sum_div,Finset.mul_sum]
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ J, (c j:ℝ)*(4*(a j*t)^8) := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (log_ternaryCF_sixth (h j hj)) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_pow]
      apply sum_congr rfl
      intros
      ring

theorem binomCF_log_sixth (n : ℕ) (t : ℝ)
    (h : ∀ j ∈ range (n+1), |((j:ℝ)-n/2)*t| ≤ 1) :
    |Real.log (binomCF n t)+shiftMoment n 2 0*t^2/3+
      shiftMoment n 4 0*t^4/36+13*shiftMoment n 6 0*t^6/3240| ≤
      4*shiftMoment n 8 0*t^8 := by
  simpa only [binomCF,shiftMoment,zero_add] using log_product_sixth (range (n+1))
    (fun j => (j:ℝ)-n/2) (n.choose) t h

theorem literalCF_log_sixth {n : ℕ} (hn : 0<n) (t : ℝ)
    (h : ∀ j ∈ range n, |((((j+1:ℕ):ℝ)) - n/2)*t| ≤ 1) :
    |Real.log (literalCF n t)+literalMoment n 2*t^2/3+
      literalMoment n 4*t^4/36+13*literalMoment n 6*t^6/3240| ≤
      4*literalMoment n 8*t^8 := by
  rw [literalCF_as_printed hn]
  simpa only [literalMoment,Nat.cast_add_one] using log_product_sixth (range n)
    (fun j => ((j+1:ℕ):ℝ)-n/2) (fun j => n.choose (j+1)+1) t h

end MO8573
end
end

section
open Finset Real Filter
open scoped Topology
noncomputable section
namespace MO8573



def secondFrequency (l : Bool) (n : ℕ) (u : ℝ) : ℝ :=
  gaussianKernel u*(1-arrayFourth l n*u^4-arraySixth l n*u^6+(arrayFourth l n)^2*u^8/2)

def sixthBoundConstant : ℝ := 216*arrayMomentConst 3
def eighthBoundConstant : ℝ := 5184*arrayMomentConst 4

theorem arraySixth_coefficient_bounds (l : Bool) {n : ℕ} (hn : 0<n) :
    0 ≤ arraySixth l n ∧ arraySixth l n ≤ sixthBoundConstant/((2:ℝ)^n)^2 := by
  have h := arraySixth_bounds l hn
  rw [show arraySixth l n = (13/3240:ℝ)*(arrayMoment l n 6/(arraySigma l n)^6) by unfold arraySixth;ring]
  exact ⟨mul_nonneg (by norm_num) h.1, (mul_le_of_le_one_left h.1 (by norm_num)).trans h.2⟩

theorem arrayEighth_log_bound (l : Bool) {n : ℕ} (hn : 0<n) :
    4*arrayMoment l n 8/(arraySigma l n)^8 ≤ eighthBoundConstant/((2:ℝ)^n)^3 := by
  have h := normalized_even_bound l hn 4
  norm_num only [Nat.reduceMul] at h
  rw [mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤4)).trans
  apply le_of_eq
  unfold eighthBoundConstant
  field_simp
  ring

theorem array_log_sixth (l : Bool) {n : ℕ} (hn : 0<n) (u : ℝ)
    (h : ∀ j ∈ range (n+1), |((j:ℝ)-n/2)*(u/arraySigma l n)|≤1) :
    0<arrayCF l n (u/arraySigma l n) ∧
      |log (arrayCF l n (u/arraySigma l n))+u^2/2+arrayFourth l n*u^4+arraySixth l n*u^6| ≤
      (eighthBoundConstant/((2:ℝ)^n)^3)*u^8 := by
  have hp := arraySigma_pos l hn
  have hv := arraySigma_sq l n
  have H := log_product_sixth (range (n+1)) (fun j => (j:ℝ)-n/2) (arrayWeights l n)
    (u/arraySigma l n) h
  rw [←arrayCF_as_product l hn,←arrayMoment_as_sum,←arrayMoment_as_sum,←arrayMoment_as_sum,
    ←arrayMoment_as_sum] at H
  refine ⟨?_,?_⟩
  · rw [arrayCF_as_product l hn]
    exact prod_pos fun j hj => pow_pos (ternaryCF_central_pos (h j hj)) _
  · have h₂ : arrayMoment l n 2*(u/arraySigma l n)^2/3=u^2/2 := by
      field_simp
      nlinarith [congrArg (fun z : ℝ => z*u^2) hv]
    have h₄ : arrayMoment l n 4*(u/arraySigma l n)^4/36=arrayFourth l n*u^4 := by unfold arrayFourth; ring
    have h₆ : 13*arrayMoment l n 6*(u/arraySigma l n)^6/3240=arraySixth l n*u^6 := by unfold arraySixth; ring
    have h₈ : 4*arrayMoment l n 8*(u/arraySigma l n)^8=(4*arrayMoment l n 8/(arraySigma l n)^8)*u^8 := by ring
    rw [h₂,h₄,h₆,h₈] at H
    exact H.trans (mul_le_mul_of_nonneg_right (arrayEighth_log_bound l hn) (by positivity))

theorem binomial_arraySixth {n : ℕ} (hn : 0<n) :
    arraySixth false n = (13/960:ℝ)*(15-30/(n:ℝ)+16/(n:ℝ)^2)/((2:ℝ)^n)^2 := by
  rw [← sixthCoefficient hn,arraySixth,show (arraySigma false n)^6=((arraySigma false n)^2)^3 by ring,
    arraySigma_sq]
  change 13*shiftMoment n 6 0/(3240*((2/3:ℝ)*shiftMoment n 2 0)^3) = _
  ring

end MO8573
end
end

section
open MeasureTheory Filter Real
noncomputable section
namespace MO8573

theorem second_array_inversion (l : Bool) (n : ℕ) (z : ℝ) :
    (∫ t : ℝ, cos (z*t)*secondFrequency l n t) =
      2*π*(normalDensity z*(1-arrayFourth l n*H4 z+arraySixth l n*H6 z+
        (arrayFourth l n)^2*H8 z/2)) :=
  second_fourier_inversion _ _ _

theorem second_array_gaussian_tail (l : Bool) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, |∫ t : ℝ, if (n:ℝ)≤|t| then
      cos (z*t)*secondFrequency l n t else 0| ≤
      4*gaussianMomentBound 8 / ((2:ℝ)^n)^3 := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max (arrayMomentConst 2) sixthBoundConstant)
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0,second_gaussian_tail_eventually]
    with n hm' hn htail
  have hN : (n:ℝ)≤(2:ℝ)^n := by exact_mod_cast (show n<2^n from Nat.lt_two_pow_self).le
  have hM := hm.trans ((show (m:ℝ)≤n by exact_mod_cast hm').trans hN)
  have ha := arrayFourth_bounds l hn
  have hb := arraySixth_coefficient_bounds l hn
  have hn1 : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  apply htail (arrayFourth l n) (arraySixth l n)
  · rw [abs_of_nonneg ha.1]
    exact ha.2.trans ((div_le_one (by positivity)).mpr ((le_max_left _ _).trans hM))
  · rw [abs_of_nonneg hb.1]
    apply hb.2.trans ((div_le_one (by positivity)).mpr _)
    apply ((le_max_right _ _).trans hM).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (by positivity : 0≤(2:ℝ)^n)]

end MO8573
end
end

section
open Finset Real
noncomputable section
namespace MO8573

theorem second_exp_bound {p v a b e : ℝ} (hp : 0<p) (ha : 0≤a) (hb : 0≤b)
    (ha1 : a≤1) (hb1 : b≤1) (he : |e|≤1) (hlog : log p+v+a+b=e) :
    |p-exp (-v)*(1-a-b+a^2/2)| ≤ exp (-v)*(2*|e|+a^3+b^2+2*a*b) := by
  have ha' : |-a| ≤ 1 := by rwa [abs_neg,abs_of_nonneg ha]
  have hb' : |-b| ≤ 1 := by rwa [abs_neg,abs_of_nonneg hb]
  let A := exp (-a)
  let B := exp (-b)
  have hA : A≤1 := exp_le_one_iff.mpr (by linarith)
  have hB : B≤1 := exp_le_one_iff.mpr (by linarith)
  have hA0 : 0≤A := (exp_pos _).le
  have hB0 : 0≤B := (exp_pos _).le
  have hs := Real.exp_bound (n:=3) ha' (by decide)
  norm_num [sum_range_succ,Nat.factorial,abs_of_nonneg ha] at hs
  have hA3 : |A-(1-a+a^2/2)| ≤ a^3 := by
    calc
      _ = |exp (-a)-(1+-a+a^2/2)| := by rfl
      _ ≤ _ := by convert! hs.trans (show a^3*(2/9:ℝ) ≤ a^3 by nlinarith [pow_nonneg ha 3]) using 1
  have hB2 : |B-1+b| ≤ b^2 := by
    simpa only [B,sub_neg_eq_add,neg_sq] using Real.abs_exp_sub_one_sub_id_le hb'
  have hA1 : |1-A|≤2*a := by
    rw [abs_sub_comm]
    simpa only [A,abs_neg,abs_of_nonneg ha] using Real.abs_exp_sub_one_le ha'
  have hE := Real.abs_exp_sub_one_le he
  have hp' : p = exp (-v)*(A*B*exp e) := by
    dsimp [A,B]
    rw [← exp_add,← exp_add,← exp_add,show -v+(-a+ -b+e)=log p by linarith,exp_log hp]
  rw [hp',← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hAB : A*B≤1 := (mul_le_mul hA hB hB0 zero_le_one).trans (by norm_num)
  have h1 : |A*B*(exp e-1)| ≤ 2*|e| := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hA0 hB0)]
    simpa using mul_le_mul hAB hE (abs_nonneg _) zero_le_one
  have h2 : |A*(B-1+b)| ≤ b^2 := by
    rw [abs_mul,abs_of_nonneg hA0]
    simpa using mul_le_mul hA hB2 (abs_nonneg _) zero_le_one
  have h3 : |b*(1-A)| ≤ 2*a*b := by
    rw [abs_mul,abs_of_nonneg hb,mul_comm b]
    exact mul_le_mul_of_nonneg_right hA1 hb
  rw [show A*B*exp e-(1-a-b+a^2/2)=A*B*(exp e-1)+(A-(1-a+a^2/2))+A*(B-1+b)+b*(1-A) by ring]
  have hsum := abs_add_le (A*B*(exp e-1)+(A-(1-a+a^2/2))) (A*(B-1+b))
  have htotal := abs_add_le (A*B*(exp e-1)+(A-(1-a+a^2/2))+A*(B-1+b)) (b*(1-A))
  linarith [abs_add_le (A*B*(exp e-1)) (A-(1-a+a^2/2))]

end MO8573
end
end

section
open Finset MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
namespace MO8573

private def secondMajorant (A B D u : ℝ) : ℝ :=
  (2*D)*(gaussianKernel u*u^8)+(2*A*B)*(gaussianKernel u*u^10)+
    (A^3+B^2)*(gaussianKernel u*u^12)

private theorem secondMajorant_integrable (A B D : ℝ) : Integrable (secondMajorant A B D) :=
  (((gaussian_monomial_integrable 8).const_mul (2*D)).add
    ((gaussian_monomial_integrable 10).const_mul (2*A*B))).add
    ((gaussian_monomial_integrable 12).const_mul (A^3+B^2))

private theorem small_scaled (A : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (A/(2:ℝ)^n)*(n:ℝ)^k ≤ 1 := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).const_mul A
  filter_upwards [h.eventually_lt_const (show A*0<(1:ℝ) by simp)] with n hn
  simpa only [div_mul_eq_mul_div,mul_div_assoc] using hn.le

private theorem second_error_algebra {a b e A B D N u : ℝ}
    (hN : 1≤N) (hA : 0≤A)
    (ha : 0≤a) (hb : 0≤b) (h₁ : a≤A/N*u^4) (h₂ : b≤B/N^2*u^6) (h₃ : |e|≤D/N^3*u^8) :
    2*|e|+a^3+b^2+2*a*b ≤ (2*D*u^8+2*A*B*u^10+(A^3+B^2)*u^12)/N^3 := by
  have hN0 : 0<N := by linarith
  have ha3 := pow_le_pow_left₀ ha h₁ 3
  have hb2 := pow_le_pow_left₀ hb h₂ 2
  have hab := mul_le_mul h₁ h₂ hb (by positivity)
  have hp : (B/N^2*u^6)^2 ≤ B^2*u^12/N^3 := by
    rw [show (B/N^2*u^6)^2=(B^2*u^12/N^3)/N by ring]
    exact div_le_self (by positivity) hN
  calc
    _ ≤ 2*(D/N^3*u^8)+(A/N*u^4)^3+B^2*u^12/N^3+2*((A/N*u^4)*(B/N^2*u^6)) := by
      linarith
    _ = _ := by ring

private theorem array_second_pointwise (l : Bool) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u|≤n →
      |arrayCF l n (u/arraySigma l n)-secondFrequency l n u| ≤
        secondMajorant (arrayMomentConst 2) sixthBoundConstant eighthBoundConstant u/((2:ℝ)^n)^3 := by
  let A := arrayMomentConst 2
  let B := sixthBoundConstant
  let D := eighthBoundConstant
  have hA : 0≤A := (arrayMomentConst_pos 2).le
  have hB : 0≤B := by dsimp [B,sixthBoundConstant]; positivity [arrayMomentConst_pos 3]
  have hD : 0≤D := by dsimp [D,eighthBoundConstant]; positivity [arrayMomentConst_pos 4]
  filter_upwards [arraySmallWeights l,eventually_gt_atTop 0,small_scaled A 4,small_scaled B 6,small_scaled D 8]
    with n hw hn hA1 hB1 hD1
  intro u hu
  let N := (2:ℝ)^n
  let a := arrayFourth l n*u^4
  let b := arraySixth l n*u^6
  let p := arrayCF l n (u/arraySigma l n)
  let e := log p+u^2/2+a+b
  have hN : 1≤N := one_le_pow₀ (by norm_num)
  have hN0 : 0<N := by dsimp [N]; positivity
  have hpow (j : ℕ) : u^(2*j) ≤ (n:ℝ)^(2*j) := by
    rw [← abs_of_nonneg (by rw [pow_mul]; positivity : 0≤u^(2*j)),abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  have H := array_log_sixth l hn u (fun j hj => hw j (by simpa using hj) u hu)
  have hf := arrayFourth_bounds l hn
  have hg := arraySixth_coefficient_bounds l hn
  have ha : 0≤a := mul_nonneg hf.1 (by positivity)
  have hb : 0≤b := mul_nonneg hg.1 (by positivity)
  have h₁ : a≤A/N*u^4 := mul_le_mul_of_nonneg_right hf.2 (by positivity)
  have h₂ : b≤B/N^2*u^6 := mul_le_mul_of_nonneg_right hg.2 (by positivity)
  have h₃ : |e|≤D/N^3*u^8 := H.2
  have ha1 : a≤1 := h₁.trans ((mul_le_mul_of_nonneg_left (hpow 2) (by positivity)).trans hA1)
  have hb1 : b≤1 := by
    have hbN : B/N^2 ≤ B/N := div_le_div_of_nonneg_left hB hN0
      (by nlinarith [mul_nonneg hN0.le (sub_nonneg.mpr hN)])
    exact h₂.trans ((mul_le_mul hbN (hpow 3) (by positivity : 0≤u^6) (div_nonneg hB hN0.le)).trans hB1)
  have he : |e|≤1 := by
    have hdN : D/N^3 ≤ D/N := div_le_div_of_nonneg_left hD hN0
      (by simpa only [pow_one] using pow_le_pow_right₀ hN (show 1≤3 by decide))
    exact h₃.trans ((mul_le_mul hdN (hpow 4) (by positivity : 0≤u^8) (div_nonneg hD hN0.le)).trans hD1)
  have hE := second_exp_bound H.1 ha hb ha1 hb1 he (show log p+u^2/2+a+b=e from rfl)
  have hbound := second_error_algebra hN hA ha hb h₁ h₂ h₃
  have ht : secondFrequency l n u = exp (-(u^2/2))*(1-a-b+a^2/2) := by
    dsimp [secondFrequency,a,b,gaussianKernel];ring
  rw [ht]
  apply hE.trans
  apply (mul_le_mul_of_nonneg_left hbound (exp_pos _).le).trans
  apply le_of_eq
  change gaussianKernel u*((2*D*u^8+2*A*B*u^10+(A^3+B^2)*u^12)/N^3) = secondMajorant A B D u/N^3
  unfold secondMajorant
  ring

theorem array_second_center_integral (l : Bool) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ phase : ℝ→ℝ, (∀ u, |phase u|≤1) →
      |∫ u in -(n:ℝ)..n, phase u*(arrayCF l n (u/arraySigma l n)-secondFrequency l n u)| ≤
        C/((2:ℝ)^n)^3 := by
  let M := secondMajorant (arrayMomentConst 2) sixthBoundConstant eighthBoundConstant
  have hM : Integrable M := secondMajorant_integrable _ _ _
  have hM0 (u) : 0≤M u := by
    dsimp [M,secondMajorant,sixthBoundConstant,eighthBoundConstant,gaussianKernel]
    positivity [arrayMomentConst_pos 2,arrayMomentConst_pos 3,arrayMomentConst_pos 4]
  refine ⟨∫ u : ℝ, M u,?_⟩
  filter_upwards [array_second_pointwise l] with n he
  intro phase hp
  let d := ((2:ℝ)^n)^3
  have hd : 0<d := by dsimp [d];positivity
  have hpt (u : ℝ) (hu : |u|≤n) :
      |phase u*(arrayCF l n (u/arraySigma l n)-secondFrequency l n u)| ≤ M u/d := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hp _) (abs_nonneg _)).trans (by simpa only [one_mul] using he u hu)
  have hn : -(n:ℝ)≤n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (f:=fun u => phase u*(arrayCF l n (u/arraySigma l n)-secondFrequency l n u)) hn
    (Filter.Eventually.of_forall fun u hu => by
      simpa only [Real.norm_eq_abs] using hpt u (abs_le.mpr ⟨hu.1.le,hu.2⟩))
    (hM.div_const d).intervalIntegrable
  rw [Real.norm_eq_abs] at hi
  apply hi.trans
  rw [intervalIntegral.integral_of_le hn,←integral_div]
  exact setIntegral_le_integral (hM.div_const d) (Filter.Eventually.of_forall fun u => div_nonneg (hM0 u) hd.le)

end MO8573
end
end

section
open MeasureTheory Filter Real
noncomputable section
namespace MO8573

/-- Two terms beyond the Gaussian with an absolute error uniform in every
integer lattice point, for the exact printed indexing and the stated row size. -/
theorem uniform_second (l : Bool) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℤ,
      let n := 2*k
      let σ := arraySigma l n
      let z := (m:ℝ)/σ
      let a := arrayFourth l n
      let b := arraySixth l n
      |σ*pointMass l k m-normalDensity z*(1-a*H4 z+b*H6 z+a^2*H8 z/2)|≤C/((2:ℝ)^n)^3 := by
  obtain ⟨C,hc⟩ := array_second_center_integral l
  let D := (|C|+2*π+4*|gaussianMomentBound 8|+1)/(2*π)
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  filter_upwards [even_atTop.eventually hc,even_atTop.eventually (array_minor_integral_eventually l 3),
    even_atTop.eventually (second_array_gaussian_tail l),
    even_atTop.eventually (cutoff_le_pi_sigma_eventually l), eventually_gt_atTop 0] with k hc ht hg hs hk
  intro m
  let n := 2*k
  let σ := arraySigma l n
  let a := arrayFourth l n
  let b := arraySixth l n
  let z := (m:ℝ)/σ
  let G := secondFrequency l n
  have hσ : 0<σ := arraySigma_pos l (by dsimp [n]; omega)
  have hG : Continuous G := by unfold G secondFrequency gaussianKernel; fun_prop
  have hgi : Integrable (fun t : ℝ => cos (z*t)*G t) := by
    have h0 := oscillatory_kernel_integrable 0 z
    have h4 := (oscillatory_kernel_integrable 4 z).const_mul a
    have h6 := (oscillatory_kernel_integrable 6 z).const_mul b
    have h8 := (oscillatory_kernel_integrable 8 z).const_mul (a^2/2)
    apply (((h0.sub h4).sub h6).add h8).congr
    filter_upwards with t
    dsimp [G,secondFrequency,a,b]
    ring
  have h := fourier_transfer (weights l k) m hσ (r:=(n:ℝ)) (by positivity)
    (by rw [mul_comm σ π]; exact hs) (arrayCF l n) G (weighted_CF l hk) hG hgi
    (second_array_inversion l n z) (hc (fun u => cos (z*u)) (fun u => abs_cos_le_one _))
    (ht (fun s => cos ((m:ℝ)*s)) (fun s => abs_cos_le_one _)) (hg z)
  apply h.trans
  dsimp [D]
  field_simp
  nlinarith [le_abs_self C,le_abs_self (gaussianMomentBound 8),Real.pi_pos]

end MO8573
end
end

section
open BigOperators Finset
noncomputable section
namespace MO8573

/-- A Cartesian product of one independent, equiprobable ternary choice per weight. -/
def Choices : List ℤ → Type
  | [] => PUnit
  | _::rest => Fin 3 × Choices rest

instance finiteChoices : (w : List ℤ) → Fintype (Choices w)
  | [] => inferInstanceAs (Fintype PUnit)
  | _::w => @instFintypeProd (Fin 3) (Choices w) inferInstance (finiteChoices w)

def ternarySign (i : Fin 3) : ℤ := (i.val:ℤ)-1

def sampleTotal : (w : List ℤ) → Choices w → ℤ
  | [], _ => 0
  | a::w, s => a*ternarySign s.1 + sampleTotal w s.2

theorem card_choices (w : List ℤ) : Fintype.card (Choices w) = 3^w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change Fintype.card (Fin 3 × Choices w) = _
    rw [Fintype.card_prod,Fintype.card_fin,ih,List.length_cons,pow_succ']

def sampleCount (w : List ℤ) (m : ℤ) : ℕ :=
  ∑ x : Choices w, if sampleTotal w x=m then 1 else 0

theorem sampleCount_cons (a : ℤ) (w : List ℤ) (m : ℤ) :
    sampleCount (a::w) m = sampleCount w (m-a)+sampleCount w m+sampleCount w (m+a) := by
  change (∑ s : Fin 3 × Choices w, if a*ternarySign s.1+sampleTotal w s.2=m then 1 else 0)=_
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  simp only [show ternarySign 0= -1 by decide,show ternarySign 1=0 by decide,
    show ternarySign 2=1 by decide,mul_neg_one,mul_zero,zero_add,mul_one]
  unfold sampleCount
  have h₁ (c : Choices w) : -a+sampleTotal w c=m ↔ sampleTotal w c=m+a := by omega
  have h₂ (c : Choices w) : a+sampleTotal w c=m ↔ sampleTotal w c=m-a := by omega
  simp only [h₁,h₂]
  omega

/-- The analytic mass is the exact point probability in the independent product experiment. -/
theorem latticeMass_eq_uniform (w : List ℤ) (m : ℤ) :
    latticeMass w m = (sampleCount w m : ℝ)/Fintype.card (Choices w) := by
  rw [card_choices]
  induction w generalizing m with
  | nil =>
    by_cases h : m=0 <;> simp [sampleCount,latticeMass,sampleTotal,h,eq_comm,card_choices]
  | cons a w ih =>
    rw [latticeMass,ih,ih,ih,sampleCount_cons,List.length_cons,pow_succ]
    push_cast
    ring

end MO8573
end
end

section
open Finset Real Filter
open scoped Topology
noncomputable section
namespace MO8573

/-- Sample a single ternary digit and reuse it in every coordinate. -/
def commonChoices : (w : List ℤ) → Fin 3 → Choices w
  | [], _ => PUnit.unit
  | _::w, d => (d,commonChoices w d)

def choiceAt : (w : List ℤ) → Fin w.length → Choices w → Fin 3
  | [], j, _ => Fin.elim0 j
  | _::w, j, c => Fin.cases c.1 (fun i => choiceAt w i c.2) j

theorem choiceAt_common (w : List ℤ) (j : Fin w.length) (d : Fin 3) :
    choiceAt w j (commonChoices w d)=d := by
  induction w with
  | nil => exact Fin.elim0 j
  | cons a w ih => exact Fin.cases rfl (fun i => ih i) j

/-- Each coordinate still has each ternary digit with probability 1/3. -/
theorem common_marginal (w : List ℤ) (j : Fin w.length) (v : Fin 3) :
    (∑ d : Fin 3, if choiceAt w j (commonChoices w d)=v then (1:ℝ) else 0)/3=1/3 := by
  simp [choiceAt_common]

theorem common_total (w : List ℤ) (d : Fin 3) :
    sampleTotal w (commonChoices w d)=w.sum*ternarySign d := by
  induction w with
  | nil => simp [sampleTotal]
  | cons a w ih => change a*ternarySign d+sampleTotal w (commonChoices w d)=_;rw [ih,List.sum_cons,add_mul]

private theorem sum_blocks (n : ℕ) (c : ℕ → ℕ) (w : ℕ → ℤ) :
    ((List.range n).flatMap fun j => List.replicate (c j) (w j)).sum =
      ∑ j ∈ range n, (c j:ℤ)*w j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,List.flatMap_append,ih,sum_range_succ,List.sum_replicate]

private theorem shifted_first (n : ℕ) (x : ℝ) : shiftMoment n 1 x = (2:ℝ)^n*x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [shiftMoment_succ,ih,ih,pow_succ]; ring

private theorem unweighted_first (n : ℕ) (x : ℝ) :
    ∑ j ∈ range (n+1), (x+(j:ℝ)-(n:ℝ)/2) = ((n:ℝ)+1)*x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h (j : ℕ) : x+(j:ℝ)-((n+1:ℕ):ℝ)/2 = (x-1/2)+(j:ℝ)-(n:ℝ)/2 := by push_cast;ring
    simp_rw [h]
    rw [ih]
    push_cast
    ring

theorem binomial_weight_sum (k : ℕ) : (binomialWeights k).sum=0 := by
  rw [binomialWeights,sum_blocks]
  have h := shifted_first (2*k) 0
  have hk : ((2*k:ℕ):ℝ)/2=k := by push_cast;ring
  simp only [shiftMoment,hk,zero_add,pow_one,mul_zero] at h
  exact_mod_cast h

theorem literal_weight_sum (k : ℕ) : (literalWeights k).sum=(2*k:ℕ) := by
  have h := binomial_weight_sum k
  rw [binomialWeights,sum_blocks,sum_range_succ'] at h
  simp only [Nat.choose_zero_right,Nat.cast_one,Nat.cast_zero,zero_sub,one_mul] at h
  have hu := unweighted_first (2*k) 0
  have hk : ((2*k:ℕ):ℝ)/2=k := by push_cast;ring
  rw [sum_range_succ'] at hu
  simp only [hk,zero_add,Nat.cast_zero,zero_sub,mul_zero] at hu
  have hu' : (∑ j ∈ range (2*k), (((j+1:ℕ):ℤ)-(k:ℤ)))+(-(k:ℤ))=0 := by
    apply (Int.cast_inj (α:=ℝ)).mp
    push_cast
    push_cast at hu
    exact hu
  rw [literalWeights,sum_blocks]
  push_cast at h hu' ⊢
  simp only [add_mul,one_mul,sum_add_distrib]
  omega

def commonMass (w : List ℤ) (m : ℤ) : ℝ :=
  (∑ d : Fin 3, if sampleTotal w (commonChoices w d)=m then (1:ℝ) else 0)/3

theorem binomial_common_mass (k : ℕ) (m : ℤ) :
    commonMass (binomialWeights k) m = if m=0 then 1 else 0 := by
  by_cases hm : m=0 <;> simp [commonMass,common_total,binomial_weight_sum,hm,eq_comm]

theorem literal_common_mass (k : ℕ) (m : ℤ) :
    commonMass (literalWeights k) m =
      ((if m= -(2*k:ℕ) then (1:ℝ) else 0)+(if m=0 then 1 else 0)+(if m=(2*k:ℕ) then 1 else 0))/3 := by
  rw [commonMass,Fin.sum_univ_three]
  simp only [common_total,literal_weight_sum,show ternarySign 0= -1 by decide,
    show ternarySign 1=0 by decide,show ternarySign 2=1 by decide,mul_neg_one,mul_zero,mul_one]
  simp only [eq_comm (a:=m),add_assoc]

theorem common_mean (w : List ℤ) : (∑ d : Fin 3, (sampleTotal w (commonChoices w d):ℝ))/3=0 := by
  rw [Fin.sum_univ_three]
  simp only [common_total,show ternarySign 0= -1 by decide,show ternarySign 1=0 by decide,
    show ternarySign 2=1 by decide,mul_neg_one,mul_zero,mul_one,Int.cast_neg,Int.cast_zero]
  ring

theorem common_second (w : List ℤ) :
    (∑ d : Fin 3, (sampleTotal w (commonChoices w d):ℝ)^2)/3 = 2/3*(w.sum:ℝ)^2 := by
  rw [Fin.sum_univ_three]
  simp only [common_total,show ternarySign 0= -1 by decide,show ternarySign 1=0 by decide,
    show ternarySign 2=1 by decide,mul_neg_one,mul_zero,mul_one,Int.cast_neg,Int.cast_zero]
  ring

def commonStd (w : List ℤ) := Real.sqrt ((∑ d : Fin 3, (sampleTotal w (commonChoices w d):ℝ)^2)/3)

theorem literal_common_std (k : ℕ) :
    commonStd (literalWeights k) = Real.sqrt (2/3)*(2*k) := by
  rw [commonStd,common_second,literal_weight_sum,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by positivity)]
  push_cast
  rfl

/-- Even at the origin, the local Gaussian error escapes every fixed bound after normalization
by the genuine positive standard deviation of the printed array. -/
theorem common_local_failure :
    Tendsto (fun k : ℕ => commonStd (literalWeights k)*commonMass (literalWeights k) 0-normalDensity 0)
      atTop atTop := by
  have hpos : 0<Real.sqrt (2/3)*(2/3) := by positivity
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hpos
  apply (tendsto_atTop_add_const_right _ (-normalDensity 0) ht).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [literal_common_std,literal_common_mass]
  have hn : (0:ℤ) ≠ (2*k:ℕ) := by exact_mod_cast (show 0 ≠ 2*k by omega)
  have hn' : (2*k:ℤ) ≠ 0 := by omega
  simp only [zero_eq_neg,hn,if_false,if_true,add_zero]
  push_cast
  simp only [hn',if_false,zero_add]
  ring

end MO8573
end
end

theorem OMA.solution : type_of% @OMA.S_mo_8573.main :=
  fun l => ⟨MO8573.uniform_first l, MO8573.uniform_second l, MO8573.sharp_limit l⟩

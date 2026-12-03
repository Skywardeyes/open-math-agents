import OMAStatements.S_mo_229290
import Mathlib

/-!
# Abel limits and resonances of ordered Fresnel integrals

Source: Andrea Becker, MathOverflow question 229290.
https://mathoverflow.net/questions/229290
Credit: @Skywardeyes with OpenAI Codex.
The pure-quadratic third-order resonance has a precedent in Hu and Sun,
Physical Review A 110, 052219 (2024), Appendices A and B. The independent
Gaussian regulators and the linear coefficients enter the classification below.
-/

section
open MeasureTheory Filter Set
open scoped Topology

namespace MO229290
noncomputable section

def q (η : ℝ) : ℂ := (η:ℂ)-Complex.I
def chirp (η b x : ℝ) : ℂ := Complex.exp (-q η*(x:ℂ)^2 + Complex.I*(b:ℂ)*(x:ℂ))
def den (η b x : ℝ) : ℂ := 2*q η*(x:ℂ)-Complex.I*(b:ℂ)
def tail (η b x : ℝ) : ℂ := ∫ u in Ioi x, chirp η b u

theorem norm_chirp (η b x : ℝ) : ‖chirp η b x‖ = Real.exp (-η*x^2) := by
  rw [chirp, Complex.norm_exp]
  congr 1
  simp [q, Complex.mul_re, Complex.mul_im, pow_two]

theorem chirp_continuous (η b : ℝ) : Continuous (chirp η b) := by
  unfold chirp
  fun_prop

theorem chirp_integrable {η : ℝ} (hη : 0 < η) (b : ℝ) : Integrable (chirp η b) := by
  exact (integrable_exp_neg_mul_sq hη).mono' (chirp_continuous η b).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (norm_chirp η b x).le)

end
end MO229290
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace MO229290

def mass (η b : ℝ) : ℂ := ∫ x : ℝ, chirp η b x

/-- The analytic expression at η=0 denotes the Abel boundary value. -/
def gaussValue (η b : ℝ) : ℂ :=
  ((Real.pi:ℂ) / q η)^(1/2:ℂ) * Complex.exp (-(b:ℂ)^2 / (4*q η))

theorem q_ne_zero (η : ℝ) : q η ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [q] at this

theorem mass_formula {η : ℝ} (hη : 0<η) (b : ℝ) : mass η b = gaussValue η b := by
  have hq : (-q η).re < 0 := by simpa [q] using hη
  have h := integral_cexp_quadratic hq (Complex.I*(b:ℂ)) 0
  simp only [add_zero,neg_neg,zero_sub] at h
  unfold mass chirp gaussValue
  rw [h]
  congr 2
  rw [mul_pow,Complex.I_sq]
  ring

theorem gaussValue_nonzero (η b : ℝ) : gaussValue η b ≠ 0 := by
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (q_ne_zero η)))

private theorem pi_div_slit (η : ℝ) : (Real.pi:ℂ)/q η ∈ Complex.slitPlane := by
  right
  have h : 0 < ((Real.pi:ℂ)/q η).im := by
    have hh : ((Real.pi:ℂ)/q η).im = Real.pi/(q η).normSq := by simp [Complex.div_im,q]; ring
    rw [hh]
    exact div_pos Real.pi_pos (Complex.normSq_pos.mpr (q_ne_zero η))
  exact h.ne'

theorem gaussValue_continuous (b : ℝ) : Continuous (fun η => gaussValue η b) := by
  rw [continuous_iff_continuousAt]
  intro η
  have hqc : Continuous q := by unfold q; fun_prop
  have hπ : ContinuousAt (fun t : ℝ => (Real.pi:ℂ)/q t) η := continuousAt_const.div hqc.continuousAt (q_ne_zero η)
  have hA : ContinuousAt (fun t : ℝ => ((Real.pi:ℂ)/q t) ^ (1/2:ℂ)) η :=
    (continuousAt_cpow_const (b:=(1/2:ℂ)) (pi_div_slit η)).tendsto.comp hπ.tendsto
  have he : ContinuousAt (fun t : ℝ => -(b:ℂ)^2 / (4*q t)) η :=
    continuousAt_const.div (continuousAt_const.mul hqc.continuousAt) (mul_ne_zero (by norm_num) (q_ne_zero η))
  exact hA.mul (Complex.continuous_exp.continuousAt.tendsto.comp he.tendsto)

theorem gaussValue_uniform_bound (b : ℝ) : ∃ B : ℝ, 0≤B ∧ ∀ η∈Icc (0:ℝ) 1, ‖gaussValue η b‖≤B := by
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).image (gaussValue_continuous b).norm).bddAbove
  exact ⟨max B 0,le_max_right _ _,fun η hη => (hB (mem_image_of_mem _ hη)).trans (le_max_left _ _)⟩

end MO229290
end
end

section
open MeasureTheory Set Function
noncomputable section
namespace MO229290

def leftPrimitive (f : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y in Iio x, f y
def rightPrimitive (f : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y in Ioi x, f y

/-- Three factors integrated in the question's order z<y<x. -/
def orderedTriple (f g h : ℝ → ℂ) : ℂ :=
  ∫ x, f x * (∫ y in Iio x, g y * (∫ z in Iio y, h z))



theorem orderedProduct_eq (f g h : ℝ → ℂ) : orderedProduct f g h = orderedTriple f g h := by
  unfold orderedProduct orderedTriple
  simp_rw [integral_Iic_eq_integral_Iio,integral_const_mul,mul_assoc]
  simp_rw [integral_const_mul]

private def cutPair (f g : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  {z : ℝ × ℝ | z.2 < z.1}.indicator (fun z => f z.1 * g z.2) p

private theorem cut_integrable {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (cutPair f g) (volume.prod volume) :=
  (hf.mul_prod hg).indicator (measurableSet_lt measurable_snd measurable_fst)

private theorem cut_left (f g : ℝ → ℂ) (x : ℝ) :
    (∫ y, cutPair f g (x,y)) = f x * leftPrimitive g x := by
  rw [leftPrimitive,← integral_const_mul,← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards with y
  simp [cutPair,Set.indicator,mem_Iio]

private theorem cut_right (f g : ℝ → ℂ) (y : ℝ) :
    (∫ x, cutPair f g (x,y)) = rightPrimitive f y * g y := by
  rw [rightPrimitive,← integral_mul_const,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  simp [cutPair,Set.indicator,mem_Ioi]

private theorem integrable_left_product {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => f x * leftPrimitive g x) := by
  simpa only [cut_left] using (cut_integrable hf hg).integral_prod_left

private theorem integrable_right_product {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => rightPrimitive f x * g x) := by
  simpa only [cut_right] using (cut_integrable hf hg).integral_prod_right

theorem orderedTriple_reorder {f g h : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    orderedTriple f g h = ∫ x, g x * leftPrimitive h x * rightPrimitive f x := by
  let gh (y : ℝ) := g y * leftPrimitive h y
  have H : Integrable (uncurry (fun (x y : ℝ) => cutPair f gh (x,y))) (volume.prod volume) :=
    cut_integrable hf (integrable_left_product hg hh)
  have e := integral_integral_swap H
  simp only [cut_left,cut_right] at e
  simpa only [orderedTriple,leftPrimitive,gh,mul_comm (rightPrimitive f _) _] using e

theorem reordered_integrable {f g h : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    Integrable (fun x => g x * leftPrimitive h x * rightPrimitive f x) := by
  simpa only [mul_comm (rightPrimitive f _) _] using
    integrable_right_product hf (integrable_left_product hg hh)

theorem leftPrimitive_eq_total_sub {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    leftPrimitive f x = (∫ y, f y) - rightPrimitive f x := by
  apply eq_sub_iff_add_eq.mpr
  simpa only [leftPrimitive,rightPrimitive,integral_Iic_eq_integral_Iio] using
    intervalIntegral.integral_Iic_add_Ioi (b:=x) hf.integrableOn hf.integrableOn

theorem leftPrimitive_neg (f : ℝ → ℂ) (x : ℝ) :
    leftPrimitive f (-x) = rightPrimitive (fun y => f (-y)) x := by
  simp [leftPrimitive,rightPrimitive,integral_Iic_eq_integral_Iio]

theorem split_reflected (F : ℝ → ℂ) (hF : Integrable F) (R : ℝ) :
    (∫ x, F x) = (∫ x in -R..R, F x) + (∫ x in Ioi R,F x) + (∫ x in Ioi R,F (-x)) := by
  have h1 := intervalIntegral.integral_Iio_sub_Iio' (a:= -R) (b:=R)
    (μ:=volume) (f:=F) hF.integrableOn hF.integrableOn
  have h2 := intervalIntegral.integral_Iic_add_Ioi (b:=R) hF.integrableOn hF.integrableOn
  rw [integral_comp_neg_Ioi,integral_Iic_eq_integral_Iio,← h1]
  rw [integral_Iic_eq_integral_Iio] at h2
  rw [← h2]
  abel

end MO229290
end
end

section
open MeasureTheory Set
noncomputable section
namespace MO229290

def orderedChirp (η b : ℝ) : ℂ :=
  orderedProduct (chirp η b) (fun y => star (chirp η b y)) (chirp η b)

def orderedKernel (η b x : ℝ) : ℂ :=
  star (chirp η b x) * (mass η b - tail η b x) * tail η b x

def mixedOrder (η c b d : ℝ) : ℂ :=
  orderedProduct (chirp η b) (fun x => star (chirp η c x)) (chirp η d)

def mixedKernel (η c b d x : ℝ) : ℂ :=
  star (chirp η c x) * (mass η d - tail η d x) * tail η b x

theorem chirp_neg_argument (η b x : ℝ) : chirp η b (-x) = chirp η (-b) x := by
  unfold chirp
  congr 1
  push_cast
  ring

theorem mass_neg_linear (η b : ℝ) : mass η (-b) = mass η b := by
  simpa only [mass,chirp_neg_argument] using integral_neg_eq_self (chirp η b) volume

theorem anti_chirp_integrable {η : ℝ} (hη : 0 < η) (b : ℝ) :
    Integrable (fun x => star (chirp η b x)) := by
  exact (chirp_integrable hη b).norm.mono' (chirp_continuous η b).star.aestronglyMeasurable
    (by filter_upwards with x; simp)

theorem left_chirp {η : ℝ} (hη : 0 < η) (b x : ℝ) :
    leftPrimitive (chirp η b) x = mass η b - tail η b x :=
  leftPrimitive_eq_total_sub (chirp_integrable hη b) x

theorem tail_neg_argument {η : ℝ} (hη : 0 < η) (b x : ℝ) :
    tail η b (-x) = mass η (-b) - tail η (-b) x := by
  rw [← left_chirp hη]
  have hh := leftPrimitive_neg (chirp η (-b)) (-x)
  simpa only [neg_neg,chirp_neg_argument,rightPrimitive,tail] using hh.symm

theorem orderedKernel_neg {η : ℝ} (hη : 0 < η) (b x : ℝ) :
    orderedKernel η b (-x) = orderedKernel η (-b) x := by
  rw [orderedKernel,orderedKernel,chirp_neg_argument,tail_neg_argument hη,mass_neg_linear]
  ring

theorem orderedChirp_integral {η : ℝ} (hη : 0 < η) (b : ℝ) :
    orderedChirp η b = ∫ x, orderedKernel η b x := by
  simpa only [orderedChirp,orderedProduct_eq,orderedKernel,left_chirp hη,rightPrimitive,tail] using
    orderedTriple_reorder (chirp_integrable hη b) (anti_chirp_integrable hη b) (chirp_integrable hη b)

theorem orderedKernel_integrable {η : ℝ} (hη : 0 < η) (b : ℝ) :
    Integrable (orderedKernel η b) := by
  change Integrable (fun x => star (chirp η b x) * (mass η b - tail η b x) * tail η b x)
  simpa only [orderedKernel,left_chirp hη,rightPrimitive,tail] using
    reordered_integrable (chirp_integrable hη b) (anti_chirp_integrable hη b) (chirp_integrable hη b)

theorem orderedChirp_split {η : ℝ} (hη : 0 < η) (b R : ℝ) :
    orderedChirp η b = (∫ x in -R..R, orderedKernel η b x) +
      (∫ x in Ioi R, orderedKernel η b x) + (∫ x in Ioi R, orderedKernel η (-b) x) := by
  rw [orderedChirp_integral hη,split_reflected _ (orderedKernel_integrable hη b) R]
  simp only [orderedKernel_neg hη]

theorem mixedKernel_neg {η : ℝ} (hη : 0 < η) (c b d x : ℝ) :
    mixedKernel η c b d (-x) = mixedKernel η (-c) (-d) (-b) x := by
  simp only [mixedKernel,chirp_neg_argument,tail_neg_argument hη,mass_neg_linear]
  ring

theorem mixedOrder_integral {η : ℝ} (hη : 0 < η) (c b d : ℝ) :
    mixedOrder η c b d = ∫ x, mixedKernel η c b d x := by
  simpa only [mixedOrder,orderedProduct_eq,mixedKernel,left_chirp hη,rightPrimitive,tail] using
    orderedTriple_reorder (chirp_integrable hη b) (anti_chirp_integrable hη c) (chirp_integrable hη d)

theorem mixedKernel_integrable {η : ℝ} (hη : 0 < η) (c b d : ℝ) :
    Integrable (mixedKernel η c b d) := by
  change Integrable (fun x => star (chirp η c x) * (mass η d - tail η d x) * tail η b x)
  simpa only [left_chirp hη,rightPrimitive,tail] using
    reordered_integrable (chirp_integrable hη b) (anti_chirp_integrable hη c) (chirp_integrable hη d)

theorem mixedOrder_split {η : ℝ} (hη : 0 < η) (c b d R : ℝ) :
    mixedOrder η c b d = (∫ x in -R..R, mixedKernel η c b d x) +
      (∫ x in Ioi R, mixedKernel η c b d x) + (∫ x in Ioi R, mixedKernel η (-c) (-d) (-b) x) := by
  rw [mixedOrder_integral hη,split_reflected _ (mixedKernel_integrable hη c b d) R]
  simp only [mixedKernel_neg hη]

end MO229290
end
end

section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace MO229290





theorem dampedPhase_integrable {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    Integrable (dampedPhase η a b) := by
  have hc : Continuous (dampedPhase η a b) := by unfold dampedPhase; fun_prop
  refine (integrable_exp_neg_mul_sq hη).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  rw [dampedPhase,Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp [Complex.mul_re,Complex.mul_im,pow_two]

theorem fullOrdered_integral (η a b : Fin 3 → ℝ) (hη : ∀ i, 0 < η i) :
    fullOrdered η a b = ∫ x, dampedPhase (η 1) (a 1) (b 1) x *
      leftPrimitive (dampedPhase (η 2) (a 2) (b 2)) x *
      rightPrimitive (dampedPhase (η 0) (a 0) (b 0)) x := by
  rw [fullOrdered,orderedProduct_eq]
  exact orderedTriple_reorder (dampedPhase_integrable (hη 0) _ _)
    (dampedPhase_integrable (hη 1) _ _) (dampedPhase_integrable (hη 2) _ _)



theorem alternating_ne_zero {b : ℝ} (hb : b ≠ 0) (i : Fin 3) : alternating b i ≠ 0 := by
  fin_cases i <;> simp [alternating,hb]

theorem dampedPhase_one (η b : ℝ) : dampedPhase η 1 b = chirp η b := by
  funext x
  unfold dampedPhase chirp q
  congr 1
  push_cast
  ring

theorem dampedPhase_neg_one (η b : ℝ) :
    dampedPhase η (-1) (-b) = fun x => star (chirp η b x) := by
  funext x
  change Complex.exp _ = conj (Complex.exp _)
  rw [← Complex.exp_conj]
  unfold q
  congr 1
  push_cast
  simp only [map_add,map_sub,map_mul,map_neg,map_pow,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem fullOrdered_mixed (η c b d : ℝ) :
    fullOrdered (fun _ => η) (alternating 1) ![b,-c,d] = mixedOrder η c b d := by
  simp [fullOrdered,alternating,mixedOrder,dampedPhase_one,dampedPhase_neg_one]

theorem fullOrdered_resonant (η b : ℝ) :
    fullOrdered (fun _ => η) (alternating 1) (alternating b) = orderedChirp η b := by
  exact fullOrdered_mixed η b b b

theorem fullOrdered_single_resonance (η : ℝ) :
    fullOrdered (fun _ => η) (alternating 1) ![1,-1,-1] = mixedOrder η 1 1 (-1) :=
  fullOrdered_mixed η 1 1 (-1)

theorem single_resonance_nonzero (i : Fin 3) : (![1,-1,-1] : Fin 3 → ℝ) i ≠ 0 := by
  fin_cases i <;> norm_num

/-- The first adjacent pair has zero combined phase, the second keeps its linear phase, and
there is no common stationary point of the three quadratics. -/
theorem single_resonance_geometry :
    let a := alternating 1
    let b : Fin 3 → ℝ := ![1,-1,-1]
    (a 0 + a 1 = 0 ∧ b 0 + b 1 = 0) ∧ (a 1 + a 2 = 0 ∧ b 1 + b 2 ≠ 0) ∧
      ¬ ∃ x : ℝ, ∀ i : Fin 3, 2*a i*x+b i = 0 := by
  dsimp
  refine ⟨by norm_num [alternating],?_,?_⟩
  · change (-1:ℝ)+1=0 ∧ (-1:ℝ)+(-1)≠0
    norm_num
  rintro ⟨x,hx⟩
  have h0 := hx 0
  have h2 := hx 2
  change 2*(1:ℝ)*x+1=0 at h0
  change 2*(1:ℝ)*x+(-1)=0 at h2
  linarith



theorem diagonal_damping_tendsto {A : Type*} {l : Filter A} {r : A → ℝ}
    (hr : Tendsto r l (𝓝[>] (0:ℝ))) :
    Tendsto (fun x (_ : Fin 3) => r x) l (𝓝[positiveDamping] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr (fun _ => hr.mono_right inf_le_left),?_⟩
  filter_upwards [eventually_mem_of_tendsto_nhdsWithin hr] with x hx
  exact fun _ => hx

theorem inverse_square_path : Tendsto (fun R : ℝ => 1/R^2) atTop (𝓝[>] (0:ℝ)) := by
  simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ)).comp
    (tendsto_pow_atTop (α:=ℝ) (show 2 ≠ 0 by decide))

private theorem bad_ray {A : Type*} {l : Filter A} {r : A → ℝ} (F : (Fin 3 → ℝ) → ℂ)
    (hr : Tendsto r l (𝓝[>] (0:ℝ)))
    (bad : ¬ ∃ z : ℂ, Tendsto (fun x => F (fun _ => r x)) l (𝓝 z)) :
    ¬ ∃ z : ℂ, Tendsto F (𝓝[positiveDamping] 0) (𝓝 z) := by
  rintro ⟨z,hz⟩
  apply bad
  refine ⟨z,?_⟩
  simpa only [Function.comp_def] using hz.comp (diagonal_damping_tendsto (r:=r) (l:=l) hr)

theorem not_joint_of_ray {A : Type*} {l : Filter A} {r : A → ℝ}
    (hr : Tendsto r l (𝓝[>] (0:ℝ))) {a b : Fin 3 → ℝ}
    (bad : ¬ ∃ z : ℂ, Tendsto (fun x => fullOrdered (fun _ => r x) a b) l (𝓝 z)) :
    ¬ ∃ z : ℂ, Tendsto (fun v => fullOrdered v a b) (𝓝[positiveDamping] 0) (𝓝 z) :=
  bad_ray (fun v => fullOrdered v a b) hr bad

theorem not_joint_of_resonant_ray {A : Type*} {l : Filter A} {r : A → ℝ}
    (hr : Tendsto r l (𝓝[>] (0:ℝ))) (b : ℝ)
    (bad : ¬ ∃ z : ℂ, Tendsto (fun x => orderedChirp (r x) b) l (𝓝 z)) :
    ¬ ∃ z : ℂ, Tendsto (fun v => fullOrdered v (alternating 1) (alternating b))
      (𝓝[positiveDamping] 0) (𝓝 z) := by
  apply not_joint_of_ray hr
  simpa only [fullOrdered_resonant] using bad

theorem not_joint_of_single_resonant_ray {A : Type*} {l : Filter A} {r : A → ℝ}
    (hr : Tendsto r l (𝓝[>] (0:ℝ)))
    (bad : ¬ ∃ z : ℂ, Tendsto (fun x => mixedOrder (r x) 1 1 (-1)) l (𝓝 z)) :
    ¬ ∃ z : ℂ, Tendsto (fun v => fullOrdered v (alternating 1) ![1,-1,-1])
      (𝓝[positiveDamping] 0) (𝓝 z) := by
  apply not_joint_of_ray hr
  simpa only [fullOrdered_single_resonance] using bad

end MO229290
end
end

section
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace MO229290

def kernel (η x : ℝ) := Real.exp (-2*η*x^2) / x

def weight (η : ℝ) := ∫ x in Ioi (2:ℝ), kernel η x

theorem inv_square_integrable {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun x : ℝ => 1/x^2) (Ioi a) := by
  convert integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) ha using 1
  ext x
  rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num,Real.rpow_intCast]
  simp

theorem inv_square_integral {a : ℝ} (ha : 0<a) :
    (∫ x : ℝ in Ioi a, 1/x^2) = 1/a := by
  have h := integral_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) ha
  convert h using 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 1/x^2 = x^(-2:ℝ)
    rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num,Real.rpow_intCast]
    simp
  · norm_num [Real.rpow_neg_one]

theorem kernel_le {R x : ℝ} (hR : 0<R) (hx : 0<x) :
    kernel (1/R^2) x ≤ R*(1/x^2) := by
  have he := Real.add_one_le_exp (2*(x/R)^2)
  have hy : x/R ≤ Real.exp (2*(x/R)^2) := by nlinarith [sq_nonneg (x/R-1/2)]
  rw [kernel,show -2*(1/R^2)*x^2 = -(2*(x/R)^2) by ring,Real.exp_neg]
  rw [div_le_iff₀ hx]
  have ht : 0<Real.exp (2*(x/R)^2) := Real.exp_pos _
  calc
    (Real.exp (2*(x/R)^2))⁻¹ ≤ (x/R)⁻¹ := inv_anti₀ (div_pos hx hR) hy
    _ = R*(1/x^2)*x := by field_simp

theorem kernel_integrable {R a : ℝ} (hR : 0<R) (ha : 0<a) :
    IntegrableOn (kernel (1/R^2)) (Ioi a) := by
  refine ((inv_square_integrable ha).const_mul R).mono' ?_ ?_
  · exact (by unfold kernel; fun_prop : Measurable (kernel (1/R^2))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hx' := ha.trans hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold kernel; positivity)]
    exact kernel_le hR hx'

theorem kernel_interval_error {R x : ℝ} (hR : 0<R) (hx : 0<x) (hxR : x≤R) :
    0 ≤ 1/x-kernel (1/R^2) x ∧ 1/x-kernel (1/R^2) x ≤ 2/R := by
  have h := Real.add_one_le_exp (-2*(1/R^2)*x^2)
  have ht : Real.exp (-2*(1/R^2)*x^2) ≤ 1 := Real.exp_le_one_iff.mpr (by have h := mul_nonneg (show 0 ≤ 2*(1/R^2) by positivity) (sq_nonneg x); linarith)
  unfold kernel
  rw [← sub_div]
  constructor
  · exact div_nonneg (by linarith) hx.le
  · rw [div_le_iff₀ hx]
    have he : 2*(1/R^2)*x^2 ≤ (2/R)*x := by
      field_simp
      nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hxR)]
    linarith

/-- A uniform logarithmic asymptotic for the resonant Gaussian tail. -/
theorem weight_log {R : ℝ} (hR : 2≤R) : |weight (1/R^2) - Real.log (R/2)| ≤ 3 := by
  have hR' : 0<R := by linarith
  let g := kernel (1/R^2)
  have hg : IntegrableOn g (Ioi (2:ℝ)) := kernel_integrable hR' (by norm_num)
  have hg' : IntegrableOn g (Ioi R) := kernel_integrable hR' hR'
  have hg2 : IntegrableOn g (Ioc 2 R) := hg.mono_set Ioc_subset_Ioi_self
  have htail : (∫ x in Ioi R, g x) ≤ 1 := by
    calc
      _ ≤ ∫ x in Ioi R, R*(1/x^2) := by
        apply setIntegral_mono_on hg' ((inv_square_integrable hR').const_mul R) measurableSet_Ioi
        exact fun x hx => kernel_le hR' (hR'.trans hx)
      _ = 1 := by rw [integral_const_mul,inv_square_integral hR']; field_simp
  have htail0 : 0 ≤ ∫ x in Ioi R, g x := setIntegral_nonneg measurableSet_Ioi
    (fun x hx => by have := hR'.trans hx; dsimp [g,kernel]; positivity)
  have hrec : weight (1/R^2) = (∫ x in Ioc 2 R, g x) + ∫ x in Ioi R, g x := by
    rw [weight,← Ioc_union_Ioi_eq_Ioi hR,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg2 hg']
  have hi : IntegrableOn (fun x : ℝ => 1/x) (Ioc 2 R) := by
    apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
    exact continuousOn_const.div continuousOn_id fun x hx => ne_of_gt (by linarith [hx.1])
  have hlog : (∫ x : ℝ in Ioc 2 R, 1/x) = Real.log (R/2) := by
    rw [← intervalIntegral.integral_of_le hR]
    exact integral_one_div_of_pos (by norm_num) hR'
  have hm := hi.sub hg2
  have hdiff : 0 ≤ ∫ x : ℝ in Ioc 2 R, 1/x - g x := setIntegral_nonneg measurableSet_Ioc
    (fun x hx => (kernel_interval_error hR' (by linarith [hx.1]) hx.2).1)
  have hdiff' : (∫ x : ℝ in Ioc 2 R, 1/x-g x) ≤ 2 := by
    calc
      _ ≤ ∫ _x : ℝ in Ioc 2 R, 2/R := by
        apply setIntegral_mono_on hm (integrableOn_const (by simp)) measurableSet_Ioc
        exact fun x hx => (kernel_interval_error hR' (by linarith [hx.1]) hx.2).2
      _ = (R-2)*(2/R) := by simp [Real.volume_real_Ioc_of_le hR]
      _ ≤ 2 := by field_simp; linarith
  rw [integral_sub hi hg2,hlog] at hdiff hdiff'
  rw [hrec,abs_le]
  constructor <;> linarith

end MO229290
end
end

section
open MeasureTheory Filter Set
open scoped Topology

namespace MO229290
namespace Nonresonance
noncomputable section

def wave (s A B x : ℝ) : ℂ :=
  Complex.exp ((-(s:ℂ)+Complex.I*(A:ℂ))*(x:ℂ)^2 + Complex.I*(B:ℂ)*(x:ℂ))

def phaseSlope (A B x : ℝ) : ℂ := Complex.I*((2*A*x+B:ℝ):ℂ)

def boundary (s A B x : ℝ) : ℂ := wave s A B x / ((x:ℂ) * phaseSlope A B x)

def correction (s A B x : ℝ) : ℂ :=
  (2*(s:ℂ))*wave s A B x/phaseSlope A B x +
    wave s A B x/((x:ℂ)^2*phaseSlope A B x) +
    (2*Complex.I*(A:ℂ))*wave s A B x/((x:ℂ)*(phaseSlope A B x)^2)

theorem norm_wave (s A B x : ℝ) : ‖wave s A B x‖ = Real.exp (-s*x^2) := by
  rw [wave,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im,pow_two]

theorem norm_slope (A B x : ℝ) : ‖phaseSlope A B x‖ = |2*A*x+B| := by
  rw [phaseSlope,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

private theorem wave_deriv (s A B x : ℝ) :
    HasDerivAt (wave s A B) ((-(2*(s:ℂ)*(x:ℂ))+phaseSlope A B x)*wave s A B x) x := by
  have h : HasDerivAt (fun z : ℂ ↦ Complex.exp ((-(s:ℂ)+Complex.I*(A:ℂ))*z^2+
      Complex.I*(B:ℂ)*z)) ((-(2*(s:ℂ)*(x:ℂ))+phaseSlope A B x)*wave s A B x) (x:ℂ) := by
    convert! (((((hasDerivAt_id (x:ℂ)).pow 2).const_mul (-(s:ℂ)+Complex.I*(A:ℂ))).add
      ((hasDerivAt_id (x:ℂ)).const_mul (Complex.I*(B:ℂ)))).cexp) using 1
    simp [phaseSlope,wave]
    ring
  exact h.comp_ofReal

private theorem slope_deriv (A B x : ℝ) :
    HasDerivAt (phaseSlope A B) (2*Complex.I*(A:ℂ)) x := by
  have h : HasDerivAt (fun z : ℂ ↦ Complex.I*(2*(A:ℂ)*z+(B:ℂ)))
      (2*Complex.I*(A:ℂ)) (x:ℂ) := by
    convert! ((((hasDerivAt_id (x:ℂ)).const_mul (2*(A:ℂ))).add_const (B:ℂ)).const_mul Complex.I) using 1
    simp
    ring
  unfold phaseSlope
  simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat] using h.comp_ofReal

private theorem boundary_deriv {s A B x : ℝ} (hx : x ≠ 0) (hL : phaseSlope A B x ≠ 0) :
    HasDerivAt (boundary s A B) (wave s A B x/(x:ℂ)-correction s A B x) x := by
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  have hcoe : HasDerivAt (fun y : ℝ ↦ (y:ℂ)) 1 x := by
    simpa using (hasDerivAt_id (x:ℂ)).comp_ofReal
  convert! (wave_deriv s A B x).div (hcoe.mul (slope_deriv A B x)) (mul_ne_zero hx' hL) using 1
  simp only [correction,Pi.mul_apply]
  field_simp
  ring

private theorem wave_le_one {s : ℝ} (hs : 0 ≤ s) (A B x : ℝ) : ‖wave s A B x‖ ≤ 1 := by
  rw [norm_wave,Real.exp_le_one_iff]
  nlinarith [mul_nonneg hs (sq_nonneg x)]

private theorem damp_bound {s : ℝ} (_hs : 0 ≤ s) (A B : ℝ) {x : ℝ} (hx : 0<x) :
    s*‖wave s A B x‖ ≤ 1/x^2 := by
  rw [norm_wave,neg_mul,Real.exp_neg]
  have he := Real.add_one_le_exp (s*x^2)
  rw [le_div_iff₀ (by positivity)]
  calc
    s*(Real.exp (s*x^2))⁻¹*x^2 = (s*x^2)/Real.exp (s*x^2) := by ring
    _ ≤ 1 := (div_le_one (Real.exp_pos _)).mpr (by linarith)

private theorem corr_bound {s A B x c : ℝ} (hs : 0≤ s) (hx : 0<x) (hc : 0<c)
    (hL : c ≤ |2*A*x+B|) (hA : |A| *x ≤ |2*A*x+B|) :
    ‖correction s A B x‖ ≤ (5/c)*(1/x^2) := by
  let w := wave s A B x
  let D := phaseSlope A B x
  have hDc : c ≤ ‖D‖ := (norm_slope A B x).symm ▸ hL
  have hD : 0 < ‖D‖ := hc.trans_le hDc
  have hAd : |A| *x ≤ ‖D‖ := (norm_slope A B x).symm ▸ hA
  have hw : ‖w‖ ≤ 1 := wave_le_one hs A B x
  have hw' : s*‖w‖ ≤ 1/x^2 := damp_bound hs A B hx
  let a := (2*(s:ℂ))*w/D
  let b := w/((x:ℂ)^2*D)
  let e := (2*Complex.I*(A:ℂ))*w/((x:ℂ)*D^2)
  have ha : ‖a‖ ≤ 2/(c*x^2) := by
    simp only [a,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
    norm_num only [Complex.norm_ofNat]
    calc
      2*s*‖w‖/‖D‖ ≤ (2*(1/x^2))/c := by
        apply div_le_div₀ (by positivity) _ hc hDc
        linarith
      _ = _ := by ring
  have hb : ‖b‖ ≤ 1/(c*x^2) := by
    simp only [b,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
    apply div_le_div₀ zero_le_one hw (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hDc (sq_nonneg x)]
  have he : ‖e‖ ≤ 2/(c*x^2) := by
    simp only [e,norm_div,norm_mul,norm_pow,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hx,mul_one]
    norm_num only [Complex.norm_ofNat]
    calc
      2*|A| *‖w‖/(x*‖D‖^2) ≤ (2*(‖D‖/x))/(x*‖D‖^2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc 2*|A| *‖w‖ ≤ 2*|A| *1 := mul_le_mul_of_nonneg_left hw (by positivity)
             _ ≤ 2*(‖D‖/x) := by nlinarith [(le_div_iff₀ hx).mpr hAd]
      _ = 2/(‖D‖*x^2) := by field_simp
      _ ≤ 2/(c*x^2) := by gcongr
  change ‖a+b+e‖ ≤ _
  calc _ ≤ (‖a‖+‖b‖)+‖e‖ := (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
       _ ≤ 2/(c*x^2)+1/(c*x^2)+2/(c*x^2) := by gcongr
       _ = _ := by ring

def amplitude (s A B x : ℝ) : ℂ := wave s A B x / (x:ℂ)

private theorem amplitude_int {s R : ℝ} (hs : 0<s) (hR : 0<R) (A B : ℝ) :
    IntegrableOn (amplitude s A B) (Ioi R) := by
  refine (((integrable_exp_neg_mul_sq hs).div_const R).integrableOn).mono' ?_ ?_
  · exact (by unfold amplitude wave; fun_prop : Measurable (amplitude s A B)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hRx : R < x := hx
    simp only [amplitude,norm_div,norm_wave,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR.trans hRx)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hR hRx.le

private theorem boundary_bound {s A B x c : ℝ} (hs : 0≤ s) (hx : 0<x) (hc : 0<c)
    (hL : c ≤ |2*A*x+B|) : ‖boundary s A B x‖ ≤ (1/c)/x := by
  rw [boundary,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,norm_slope]
  calc _ ≤ 1/(x*c) := div_le_div₀ zero_le_one (wave_le_one hs ..) (by positivity)
          (mul_le_mul_of_nonneg_left hL hx.le)
       _ = _ := by ring

private theorem tail_identity {s A B R c : ℝ} (hs : 0<s) (hR : 0<R) (hc : 0<c)
    (hsl : ∀ x≥R, c≤|2*A*x+B| ∧ |A| *x≤|2*A*x+B|) :
    (∫ x in Ioi R, amplitude s A B x) =
      -boundary s A B R + ∫ x in Ioi R, correction s A B x := by
  have hmaj : IntegrableOn (fun x : ℝ ↦ (5/c)*(1/x^2)) (Ioi R) :=
    (inv_square_integrable hR).const_mul _
  have hcor : IntegrableOn (correction s A B) (Ioi R) := by
    apply hmaj.mono' (by
      exact (by unfold correction wave phaseSlope; fun_prop :
        Measurable (correction s A B)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hRx : R<x := hx
    exact corr_bound hs.le (hR.trans hRx) hc (hsl x hRx.le).1 (hsl x hRx.le).2
  have hlim : Tendsto (boundary s A B) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    · filter_upwards [eventually_ge_atTop R] with x hx
      exact boundary_bound hs.le (hR.trans_le hx) hc (hsl x hx).1
    · exact tendsto_const_nhds.div_atTop tendsto_id
  have hft := integral_Ioi_of_hasDerivAt_of_tendsto' (f:=boundary s A B)
    (f' := fun x ↦ amplitude s A B x - correction s A B x) (a:=R)
    (fun x hx ↦ boundary_deriv (hR.trans_le hx).ne' (norm_pos_iff.mp
      (by rw [norm_slope]; exact hc.trans_le (hsl x hx).1)))
    ((amplitude_int hs hR A B).sub hcor) hlim
  rw [integral_sub (amplitude_int hs hR A B) hcor,zero_sub] at hft
  exact sub_eq_iff_eq_add.mp hft

/-- On any ray with phase derivative bounded away from zero, the Gaussian
Abel limit is an explicit boundary term plus an absolutely convergent integral. -/
theorem ray_limit {A B R c : ℝ} (hR : 0<R) (hc : 0<c)
    (hsl : ∀ x≥R, c≤|2*A*x+B| ∧ |A| *x≤|2*A*x+B|) :
    Tendsto (fun s : ℝ ↦ ∫ x in Ioi R, amplitude s A B x) (𝓝[>] 0)
      (𝓝 (-boundary 0 A B R + ∫ x in Ioi R, correction 0 A B x)) := by
  have hcont (x : ℝ) : Continuous (fun s ↦ correction s A B x) := by
    unfold correction wave
    fun_prop
  have hcint := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi R)) (F:=fun s x ↦ correction s A B x)
    (f:=correction 0 A B) (l:=𝓝[>] (0:ℝ)) (fun x ↦ (5/c)*(1/x^2))
    (Eventually.of_forall fun s ↦
      (by unfold correction wave phaseSlope; fun_prop : Measurable (correction s A B)).aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with s hs
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
        have hs' : 0<s := hs
        have hx' : R<x := hx
        exact corr_bound hs'.le (hR.trans hx') hc (hsl x hx'.le).1 (hsl x hx'.le).2)
    ((inv_square_integrable hR).const_mul _) (ae_of_all _ fun x ↦
      (hcont x).continuousAt.continuousWithinAt)
  have hb : Continuous (fun s ↦ -boundary s A B R) := by unfold boundary wave; fun_prop
  apply (hb.continuousAt.continuousWithinAt.tendsto.add hcint).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (tail_identity hs hR hc hsl).symm

private theorem exists_ray (A B a : ℝ) (hn : A ≠ 0 ∨ B ≠ 0) :
    ∃ R≥a, ∃ c>0, ∀ x≥R, c≤|2*A*x+B| ∧ |A| *x≤|2*A*x+B| := by
  by_cases hA : A=0
  · subst A
    refine ⟨a,le_rfl,|B|,abs_pos.mpr (hn.resolve_left (not_not.mpr rfl)),?_⟩
    simp
  have ha := abs_pos.mpr hA
  refine ⟨max a ((|B|+1)/|A|), le_max_left .., 1, zero_lt_one, fun x hx ↦ ?_⟩
  have hx' : (|B|+1)/|A| ≤ x := (le_max_right ..).trans hx
  have hax := (div_le_iff₀ ha).mp hx'
  have hx0 : 0 ≤ x := (div_nonneg (by positivity) ha.le).trans hx'
  have hr := abs_add_le (2*A*x+B) (-B)
  rw [add_neg_cancel_right,abs_neg,abs_mul,abs_mul,abs_of_nonneg hx0] at hr
  norm_num at hr
  constructor <;> nlinarith

/-- The actual regularized positive-ray integrals converge as damping vanishes
for every linear or quadratic phase whose coefficients are not both zero. -/
theorem abel_nonresonant (A B : ℝ) (hn : A≠0 ∨ B≠0) {a : ℝ} (ha : 0<a) :
    ∃ L : ℂ, Tendsto (fun s : ℝ ↦ ∫ x in Ioi a, amplitude s A B x) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨R,haR,c,hc,hsl⟩ := exists_ray A B a hn
  have hR := ha.trans_le haR
  have hh := ray_limit hR hc hsl
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioc a R)) (F:=fun s x ↦ amplitude s A B x)
    (f:=amplitude 0 A B) (l:=𝓝[>] (0:ℝ)) (fun _ ↦ 1/a)
    (Eventually.of_forall fun s ↦ (by unfold amplitude wave; fun_prop :
      Measurable (amplitude s A B)).aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with s hs
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
        have hxa : a<x := hx.1
        rw [amplitude,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ha.trans hxa)]
        exact div_le_div₀ zero_le_one (wave_le_one (le_of_lt (show 0<s from hs)) ..) ha hxa.le)
    (integrableOn_const (by simp)) (ae_of_all _ fun x ↦
      (show Continuous (fun s ↦ amplitude s A B x) by unfold amplitude wave; fun_prop).continuousAt.continuousWithinAt)
  refine ⟨_,(hi.add hh).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0<s := hs
  simpa only [intervalIntegral.integral_of_le haR] using
    intervalIntegral.integral_interval_add_Ioi (amplitude_int hs' ha A B) (amplitude_int hs' hR A B)

end
end Nonresonance
end MO229290
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace MO229290.GeneralTail
open Nonresonance
noncomputable section

def coef (s A : ℝ) : ℂ := 2*((s:ℂ)-Complex.I*(A:ℂ))
def D (s A B x : ℝ) : ℂ := coef s A*(x:ℂ)-Complex.I*(B:ℂ)
def F (s A B x : ℝ) : ℂ := ∫ u in Ioi x, wave s A B u
def start (A B : ℝ) : ℝ := max 1 (|B|/|A|)
def scale (A : ℝ) : ℝ := 2*(1+|A|)
def major (A : ℝ) : ℝ := 3*(scale A)^2/|A|^4
def errorBound (A : ℝ) : ℝ := major A/3 + scale A/|A|^3

theorem wave_int {s : ℝ} (hs : 0<s) (A B : ℝ) : Integrable (wave s A B) := by
  apply (integrable_exp_neg_mul_sq hs).mono' (by
    exact (by unfold wave; fun_prop : Measurable (wave s A B)).aestronglyMeasurable)
  exact ae_of_all _ fun x ↦ (norm_wave s A B x).le

theorem den_bound {s A B x : ℝ} (hA : A ≠ 0) (hx : start A B ≤ x) :
    |A| *x ≤ ‖D s A B x‖ := by
  have ha := abs_pos.mpr hA
  have hx1 : 1≤x := (le_max_left ..).trans hx
  have hbx := (div_le_iff₀ ha).mp ((le_max_right ..).trans hx : |B|/|A| ≤ x)
  have him : (D s A B x).im = -(2*A*x+B) := by
    simp [D,coef,Complex.mul_im,Complex.mul_re]
    ring
  have hr := abs_add_le (2*A*x+B) (-B)
  rw [add_neg_cancel_right,abs_neg,abs_mul,abs_mul,abs_of_nonneg (by linarith : 0≤x)] at hr
  norm_num at hr
  have heim := Complex.abs_im_le_norm (D s A B x)
  rw [him,abs_neg] at heim
  nlinarith

private theorem coef_bound {s A : ℝ} (hs : 0 ≤ s) (hs1 : s≤1) : ‖coef s A‖ ≤ scale A := by
  rw [coef,norm_mul]
  calc _ ≤ ‖(2:ℂ)‖*(‖(s:ℂ)‖+‖Complex.I*(A:ℂ)‖) := by gcongr; exact norm_sub_le ..
       _ ≤ _ := by simp [scale,abs_of_nonneg hs]; linarith

private theorem wave_deriv (s A B x : ℝ) :
    HasDerivAt (wave s A B) (-D s A B x * wave s A B x) x := by
  have h : HasDerivAt (fun z : ℂ ↦ Complex.exp ((-(s:ℂ)+Complex.I*(A:ℂ))*z^2+
      Complex.I*(B:ℂ)*z)) (-D s A B x*wave s A B x) (x:ℂ) := by
    convert! (((((hasDerivAt_id (x:ℂ)).pow 2).const_mul (-(s:ℂ)+Complex.I*(A:ℂ))).add
      ((hasDerivAt_id (x:ℂ)).const_mul (Complex.I*(B:ℂ)))).cexp) using 1
    simp [D,coef,wave]
    ring
  exact h.comp_ofReal

private theorem D_deriv (s A B x : ℝ) : HasDerivAt (D s A B) (coef s A) x := by
  have hd : HasDerivAt (fun z : ℂ ↦ coef s A*z-Complex.I*(B:ℂ)) (coef s A) (x:ℂ) := by
    simpa only [id_eq,mul_one] using
      (((hasDerivAt_id (x:ℂ)).const_mul (coef s A)).sub_const (Complex.I*(B:ℂ)))
  exact hd.comp_ofReal

def prim (s A B x : ℝ) : ℂ :=
  -wave s A B x/D s A B x + coef s A*wave s A B x/(D s A B x)^3

def remTerm (s A B x : ℝ) : ℂ :=
  3*(coef s A)^2*wave s A B x/(D s A B x)^4

private theorem prim_deriv {s A B x : ℝ} (hx : D s A B x ≠ 0) :
    HasDerivAt (prim s A B) (wave s A B x - remTerm s A B x) x := by
  let f := wave_deriv s A B x
  let g := D_deriv s A B x
  convert! (f.neg.div g hx).add ((f.const_mul (coef s A)).div (g.pow 3) (pow_ne_zero _ hx)) using 1
  simp only [remTerm,Pi.neg_apply,Pi.pow_apply]
  field_simp
  ring

private theorem term_bound {s A B x C : ℝ} {z : ℂ} (n : ℕ)
    (hs : 0 ≤ s) (hA : A≠0) (hx : start A B ≤ x) (hz : ‖z‖ ≤ C) :
    ‖z*wave s A B x / (D s A B x)^n‖ ≤ (C/|A|^n)/x^n := by
  have hx1 : 1≤x := (le_max_left ..).trans hx
  have ha := abs_pos.mpr hA
  rw [norm_div,norm_mul,norm_pow,norm_wave,div_div]
  rw [← mul_pow]
  apply div_le_div₀ (le_trans (norm_nonneg z) hz)
  · simpa using mul_le_mul hz (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hs (sq_nonneg x)] :
      -s*x^2 ≤ 0)) (Real.exp_pos _).le (le_trans (norm_nonneg z) hz)
  · positivity
  · gcongr
    exact den_bound hA hx

private theorem rem_bound {s A B x : ℝ} (hs : 0 ≤ s) (hs1 : s≤1)
    (hA : A≠0) (hx : start A B ≤ x) : ‖remTerm s A B x‖ ≤ major A/x^4 := by
  apply term_bound 4 hs hA hx
  rw [norm_mul,norm_pow,show ‖(3:ℂ)‖ = 3 by norm_num]
  gcongr
  exact coef_bound hs hs1

private theorem prim_limit {s A B : ℝ} (hs : 0 ≤ s) (hs1 : s≤1) (hA : A≠0) :
    Tendsto (prim s A B) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
  · filter_upwards [eventually_ge_atTop (start A B)] with x hx
    calc
      ‖prim s A B x‖ ≤ ‖-wave s A B x/D s A B x‖ + ‖coef s A*wave s A B x/(D s A B x)^3‖ :=
        norm_add_le ..
      _ ≤ (1/|A|)/x + (scale A/|A|^3)/x^3 := add_le_add (by
        simpa using term_bound (z:=(-1:ℂ)) 1 hs hA hx (by norm_num : ‖(-1:ℂ)‖ ≤ (1:ℝ)))
        (term_bound 3 hs hA hx (coef_bound hs hs1))
  · have h1 : Tendsto (fun x : ℝ ↦ (1/|A|)/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun x : ℝ ↦ (scale A/|A|^3)/x^3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    simpa using h1.add h3

private theorem inv4 (x : ℝ) (hx : 0≤x) : x^(-(4:ℝ)) = 1/x^4 := by
  rw [Real.rpow_neg hx]
  norm_num [one_div]

private theorem major_int {A x : ℝ} (hx : 0<x) :
    IntegrableOn (fun t : ℝ ↦ major A*t^(-(4:ℝ))) (Ioi x) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : -(4:ℝ) < -1) hx).const_mul _

private theorem ae_bound {s A B x : ℝ} (hs : 0≤ s) (hs1 : s≤1) (hA : A≠0)
    (hx : start A B ≤ x) :
    ∀ᵐ t ∂volume.restrict (Ioi x), ‖remTerm s A B t‖ ≤ major A*t^(-(4:ℝ)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htx : x<t := ht
  have hx1 : 1≤x := (le_max_left ..).trans hx
  rw [inv4 _ (by linarith),mul_one_div]
  exact rem_bound hs hs1 hA (hx.trans htx.le)

private theorem measurable_rem (s A B : ℝ) : Measurable (remTerm s A B) := by
  unfold remTerm wave D coef
  fun_prop

theorem tail_identity {s A B x : ℝ} (hs : 0<s) (hs1 : s≤1) (hA : A≠0)
    (hx : start A B ≤ x) :
    F s A B x = -prim s A B x + ∫ t in Ioi x, remTerm s A B t := by
  have hx1 : 1≤x := (le_max_left ..).trans hx
  have hx0 : 0<x := by linarith
  have ha := abs_pos.mpr hA
  have hR := (major_int (A:=A) hx0).mono' (measurable_rem s A B).aestronglyMeasurable
    (ae_bound hs.le hs1 hA hx)
  have hid := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := prim s A B) (f' := fun t ↦ wave s A B t-remTerm s A B t) (a:=x)
    (fun t ht ↦ prim_deriv (norm_pos_iff.mp ((mul_pos ha (hx0.trans_le ht)).trans_le
      (den_bound hA (hx.trans ht)))))
    ((wave_int hs A B).integrableOn.sub hR) (prim_limit hs.le hs1 hA)
  rw [integral_sub (wave_int hs A B).integrableOn hR,zero_sub] at hid
  exact sub_eq_iff_eq_add.mp hid

/-- Valid for every nonzero quadratic coefficient, with arbitrary linear term. -/
theorem uniform_tail {s A B x : ℝ} (hs : 0<s) (hs1 : s≤1) (hA : A≠0) (hx : start A B ≤ x) :
    ‖F s A B x - wave s A B x / D s A B x‖ ≤ errorBound A / x^3 := by
  have hx1 : 1≤x := (le_max_left ..).trans hx
  have hx0 : 0<x := by linarith
  have hmajor := major_int (A:=A) hx0
  have hm := ae_bound hs.le hs1 hA hx
  have hR := hmajor.mono' (measurable_rem s A B).aestronglyMeasurable hm
  have hpow := integral_Ioi_rpow_of_lt (by norm_num : -(4:ℝ) < -1) hx0
  have hint : (∫ t in Ioi x, major A*t^(-(4:ℝ))) = (major A/3)/x^3 := by
    rw [integral_const_mul,hpow]
    norm_num [Real.rpow_neg hx0.le]
    ring
  have he : F s A B x - wave s A B x / D s A B x =
      (∫ t in Ioi x, remTerm s A B t)-coef s A*wave s A B x/(D s A B x)^3 := by
    rw [tail_identity hs hs1 hA hx,prim]; ring
  rw [he]
  calc _ ≤ ‖∫ t in Ioi x, remTerm s A B t‖ + ‖coef s A*wave s A B x/(D s A B x)^3‖ := norm_sub_le ..
       _ ≤ (∫ t in Ioi x, major A*t^(-(4:ℝ))) + (scale A/|A|^3)/x^3 :=
         add_le_add ((norm_integral_le_integral_norm _).trans (integral_mono_ae hR.norm hmajor hm))
           (term_bound 3 hs.le hA hx (coef_bound hs.le hs1))
       _ = _ := by rw [hint,errorBound]; ring

private theorem denominator_ne {s A B x : ℝ} (hA : A≠0) (hx : start A B≤x) :
    D s A B x ≠ 0 := by
  have hx1 : 1≤x := (le_max_left ..).trans hx
  exact norm_pos_iff.mp ((mul_pos (abs_pos.mpr hA) (by linarith)).trans_le (den_bound hA hx))

private theorem prim_cont {A B x : ℝ} (hA : A≠0) (hx : start A B≤x) :
    Continuous (fun s ↦ prim s A B x) := by
  have hn (s : ℝ) : D s A B x ≠ 0 := denominator_ne hA hx
  unfold prim
  have hc : Continuous (fun s ↦ wave s A B x) := by unfold wave; fun_prop
  have hd : Continuous (fun s ↦ D s A B x) := by unfold D coef; fun_prop
  have hk : Continuous (fun s ↦ coef s A) := by unfold coef; fun_prop
  exact (hc.neg.div hd hn).add ((hk.mul hc).div (hd.pow 3) (fun s ↦ pow_ne_zero _ (hn s)))

private theorem rem_cont {A B x : ℝ} (hA : A≠0) (hx : start A B≤x) :
    Continuous (fun s ↦ remTerm s A B x) := by
  have hn (s : ℝ) : D s A B x ≠ 0 := denominator_ne hA hx
  unfold remTerm
  have hc : Continuous (fun s ↦ wave s A B x) := by unfold wave; fun_prop
  have hd : Continuous (fun s ↦ D s A B x) := by unfold D coef; fun_prop
  have hk : Continuous (fun s ↦ coef s A) := by unfold coef; fun_prop
  exact ((continuous_const.mul (hk.pow 2)).mul hc).div (hd.pow 4) (fun s ↦ pow_ne_zero _ (hn s))

def Fzero (A B x : ℝ) : ℂ :=
  let R := max x (start A B)
  (∫ t in Ioc x R, wave 0 A B t) +
    (-prim 0 A B R + ∫ t in Ioi R, remTerm 0 A B t)

theorem pointwise_limit (A B x : ℝ) (hA : A≠0) :
    Tendsto (fun s ↦ F s A B x) (𝓝[>] 0) (𝓝 (Fzero A B x)) := by
  let R := max x (start A B)
  have hR : start A B ≤ R := le_max_right .. 
  have hxR : x ≤ R := le_max_left ..
  have hR1 : 1 ≤ R := (le_max_left ..).trans hR
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, 0<s ∧ s≤1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with s hs hs'
    exact ⟨hs,le_of_lt hs'⟩
  have hcompact := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioc x R)) (F:=fun s t ↦ wave s A B t) (f:=wave 0 A B)
    (l:=𝓝[>] (0:ℝ)) (fun _ ↦ (1:ℝ))
    (Eventually.of_forall fun s ↦ (by unfold wave; fun_prop : Measurable (wave s A B)).aestronglyMeasurable)
    (by filter_upwards [hsmall] with s hs
        exact ae_of_all _ fun t ↦ by
          rw [norm_wave,Real.exp_le_one_iff]
          nlinarith [mul_nonneg hs.1.le (sq_nonneg t)])
    (integrableOn_const (by simp)) (ae_of_all _ fun t ↦
      (by unfold wave; fun_prop : Continuous (fun s ↦ wave s A B t)).continuousAt.continuousWithinAt)
  have hrem := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi R)) (F:=fun s t ↦ remTerm s A B t) (f:=remTerm 0 A B)
    (l:=𝓝[>] (0:ℝ)) (fun t ↦ major A*t^(-(4:ℝ)))
    (Eventually.of_forall fun s ↦ (measurable_rem s A B).aestronglyMeasurable)
    (hsmall.mono fun s hs ↦ ae_bound hs.1.le hs.2 hA hR)
    (major_int (by linarith))
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
        exact (rem_cont hA (hR.trans (le_of_lt ht))).continuousAt.continuousWithinAt)
  have hp := (prim_cont hA hR).neg.continuousAt (x:=0)
  apply (hcompact.add (hp.continuousWithinAt.tendsto.add hrem)).congr'
  filter_upwards [hsmall] with s hs
  simp only [Pi.neg_apply]
  rw [← tail_identity hs.1 hs.2 hA hR]
  simpa only [intervalIntegral.integral_of_le hxR,F] using
    intervalIntegral.integral_interval_add_Ioi ((wave_int hs.1 A B).integrableOn (s:=Ioi x))
      ((wave_int hs.1 A B).integrableOn (s:=Ioi R))

end
end MO229290.GeneralTail
end

section
open Filter Set MeasureTheory
open scoped Topology
namespace MO229290.GeneralTail
open Nonresonance
noncomputable section

def size (A B : ℝ) := errorBound A + 1/|A| + |B|/|A|^2

private theorem size_nonneg (A B : ℝ) : 0≤ size A B := by
  unfold size errorBound major scale
  positivity

theorem coef_pos {s A : ℝ} (_hA : A≠0) : |A| ≤ ‖coef s A‖ := by
  have h := Complex.abs_im_le_norm (coef s A)
  have he : (coef s A).im = -(2*A) := by simp [coef,Complex.mul_im]
  rw [he,abs_neg,abs_mul] at h
  norm_num at h
  linarith [abs_nonneg A]

private theorem coeff_ne (s A : ℝ) (hA : A≠0) : coef s A ≠ 0 :=
  norm_pos_iff.mp ((abs_pos.mpr hA).trans_le (coef_pos hA))

private theorem wave_bound {s : ℝ} (hs : 0≤ s) (A B x : ℝ) : ‖wave s A B x‖ ≤ 1 := by
  rw [norm_wave,Real.exp_le_one_iff]
  nlinarith [mul_nonneg hs (sq_nonneg x)]

theorem simple_tail {s A B x : ℝ} (hs : 0<s) (hs1 : s≤1) (hA : A≠0) (hx : start A B≤x) :
    ‖F s A B x‖ ≤ size A B/x ∧
    ‖F s A B x-wave s A B x/(coef s A*(x:ℂ))‖ ≤ size A B/x^2 := by
  let f := wave s A B x
  let z := D s A B x
  let u := coef s A*(x:ℂ)
  have hx1 : 1≤x := (le_max_left ..).trans hx
  have hx0 : 0<x := by linarith
  have ha := abs_pos.mpr hA
  have hd : |A| *x≤‖z‖ := den_bound hA hx
  have hu : |A| *x≤‖u‖ := by
    rw [show ‖u‖=‖coef s A‖*x by simp [u,abs_of_pos hx0]]
    exact mul_le_mul_of_nonneg_right (coef_pos hA) hx0.le
  have hz0 := norm_pos_iff.mp ((mul_pos ha hx0).trans_le hd)
  have hu0 := norm_pos_iff.mp ((mul_pos ha hx0).trans_le hu)
  have hf : ‖f‖≤1 := wave_bound hs.le .. 
  have hE : 0 ≤ errorBound A := by unfold errorBound major scale; positivity
  have hdiff : f/z-f/u = f*(Complex.I*(B:ℂ))/(z*u) := by
    field_simp [hz0,hu0]
    dsimp [z,u,D]
    ring
  have hdiff' : ‖f/z - f/u‖ ≤ (|B|/|A|^2)/x^2 := by
    rw [hdiff,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      div_div,← mul_pow,pow_two]
    apply div_le_div₀ (abs_nonneg B) _ (mul_pos (mul_pos ha hx0) (mul_pos ha hx0))
      (mul_le_mul hd hu (mul_nonneg ha.le hx0.le) (norm_nonneg _))
    simpa using mul_le_mul_of_nonneg_right hf (abs_nonneg B)
  have hfrac : ‖f/z‖ ≤ (1/|A|)/x := by
    rw [norm_div,div_div]
    exact div_le_div₀ zero_le_one hf (mul_pos ha hx0) hd
  have h3 := uniform_tail hs hs1 hA hx
  have h21 : x≤x^3 := by nlinarith [mul_nonneg hx0.le (show 0≤x^2-1 by nlinarith)]
  have h32 : x^2≤x^3 := by nlinarith [mul_nonneg (sq_nonneg x) (show 0≤x-1 by linarith)]
  have hS1 : errorBound A+1/|A| ≤ size A B := by unfold size; linarith [show 0≤|B|/|A|^2 by positivity]
  have hS2 : errorBound A+|B|/|A|^2 ≤ size A B := by unfold size; linarith [show 0≤1/|A| by positivity]
  constructor
  · have ht := norm_add_le (F s A B x - f/z) (f/z)
    rw [sub_add_cancel] at ht
    calc _ ≤ errorBound A/x^3 + (1/|A|)/x := ht.trans (add_le_add h3 hfrac)
         _ ≤ errorBound A/x + (1/|A|)/x :=
           add_le_add (div_le_div_of_nonneg_left hE hx0 h21) le_rfl
         _ ≤ _ := by rw [← add_div]; gcongr
  · have ht := dist_triangle (F s A B x) (f/z) (f/u)
    simp only [dist_eq_norm] at ht
    calc _ ≤ errorBound A/x^3 + (|B|/|A|^2)/x^2 := ht.trans (add_le_add h3 hdiff')
         _ ≤ errorBound A/x^2 + (|B|/|A|^2)/x^2 :=
           add_le_add (div_le_div_of_nonneg_left hE (sq_pos_of_pos hx0) h32) le_rfl
         _ ≤ _ := by rw [← add_div]; gcongr

theorem wave_mul (s v A B C D x : ℝ) :
    wave s A B x * wave v C D x = wave (s+v) (A+C) (B+D) x := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def rayRemainder (s₁ s₂ s₃ A B C D E G : ℝ) (J : ℂ) (x : ℝ) : ℂ :=
  wave s₂ C D x*(J-F s₃ E G x)*F s₁ A B x -
    (J/coef s₁ A)*Nonresonance.amplitude (s₁+s₂) (A+C) (B+D) x

theorem rayRemainder_bound {s₁ s₂ s₃ A B C D E G x : ℝ} (J : ℂ)
    (h1 : 0<s₁) (h11 : s₁≤1) (h2 : 0≤ s₂) (h3 : 0<s₃) (h31 : s₃≤1)
    (ha : A≠0) (he : E≠0) (hxA : start A B ≤ x) (hxE : start E G ≤ x) :
    ‖rayRemainder s₁ s₂ s₃ A B C D E G J x‖ ≤
      (‖J‖*size A B+size E G*size A B)*(1/x^2) := by
  have x1 : 1≤x := (le_max_left ..).trans hxA
  have xp : 0<x := by linarith
  obtain ⟨ht,hu⟩ := simple_tail h1 h11 ha hxA
  have ht3 := (simple_tail h3 h31 he hxE).1
  let t := F s₁ A B x
  let f := wave s₁ A B x/(coef s₁ A*(x:ℂ))
  let v := wave s₂ C D x
  let r := F s₃ E G x
  have hident : rayRemainder s₁ s₂ s₃ A B C D E G J x =
      v*(J*(t-f) - r*t) := by
    unfold rayRemainder Nonresonance.amplitude
    rw [← wave_mul]
    dsimp [t,f,v,r]
    ring
  rw [hident,norm_mul]
  calc
    _ ≤ ‖J*(t-f) - r*t‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (wave_bound h2 ..)
    _ ≤ ‖J‖*‖t-f‖ + ‖r‖*‖t‖ := by simpa only [norm_mul] using norm_sub_le (J*(t-f)) (r*t)
    _ ≤ ‖J‖*(size A B/x^2) + (size E G/x)*(size A B/x) :=
      add_le_add (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
        (mul_le_mul ht3 ht (norm_nonneg _) (div_nonneg (size_nonneg E G) xp.le))
    _ = _ := by ring

theorem continuous_F {s : ℝ} (hs : 0<s) (A B : ℝ) : Continuous (F s A B) := by
  have hw : Continuous (wave s A B) := by unfold wave; fun_prop
  have he : F s A B = fun x ↦ F s A B 0 - ∫ t in (0:ℝ)..x, wave s A B t := by
    funext x
    exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi
      ((wave_int hs A B).integrableOn (s:=Ioi 0)) ((wave_int hs A B).integrableOn (s:=Ioi x)))
  rw [he]
  exact continuous_const.sub (intervalIntegral.continuous_primitive (fun _ _ ↦ hw.intervalIntegrable ..) 0)

def remZero (A B C D E G : ℝ) (j : ℂ) (x : ℝ) : ℂ :=
  wave 0 C D x*(j-Fzero E G x)*Fzero A B x -
    (j/coef 0 A)*Nonresonance.amplitude 0 (A+C) (B+D) x

/-- The absolutely integrable half-line remainder has a joint boundary value
for three independently varying positive damping parameters. -/
theorem joint_ray_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (s₁ s₂ s₃ : ι → ℝ) (J : ι → ℂ) (j : ℂ)
    (h1 : Tendsto s₁ l (𝓝[>] 0)) (h2 : Tendsto s₂ l (𝓝[>] 0))
    (h3 : Tendsto s₃ l (𝓝[>] 0)) (hJ : Tendsto J l (𝓝 j))
    (A B C D E G R : ℝ) (ha : A≠0) (he : E≠0)
    (hRA : start A B≤R) (hRE : start E G≤R) :
    Tendsto (fun i ↦ ∫ x in Ioi R, rayRemainder (s₁ i) (s₂ i) (s₃ i) A B C D E G (J i) x)
      l (𝓝 (∫ x in Ioi R, remZero A B C D E G j x)) := by
  have hsmall {u : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0)) : ∀ᶠ i in l, 0<u i ∧ u i≤1 := by
    have hpos := hu.eventually (p := fun t : ℝ ↦ 0<t) self_mem_nhdsWithin
    have hlt := (tendsto_nhds_of_tendsto_nhdsWithin hu).eventually
      (p := fun t : ℝ ↦ t<1) (Iio_mem_nhds (by norm_num))
    filter_upwards [hpos,hlt] with i hi hj using ⟨hi,hj.le⟩
  have hJbound : ∀ᶠ i in l, ‖J i‖ ≤ ‖j‖+1 :=
    (hJ.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ le_of_lt h
  have hR1 : 1≤R := (le_max_left ..).trans hRA
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ((‖j‖+1)*size A B+size E G*size A B)*(1/x^2))
  · filter_upwards [hsmall h1,hsmall h3] with i hp hq
    have hf := (continuous_F hp.1 A B).measurable
    have hg := (continuous_F hq.1 E G).measurable
    refine Measurable.aestronglyMeasurable ?_
    unfold rayRemainder Nonresonance.amplitude wave
    fun_prop
  · filter_upwards [hsmall h1,hsmall h2,hsmall h3,hJbound] with i hi hj hk hnorm
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hRx : R<x := hx
    refine (rayRemainder_bound (J i) hi.1 hi.2 hj.1.le hk.1 hk.2 ha he (hRA.trans hRx.le)
      (hRE.trans hRx.le)).trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hnorm (size_nonneg A B))
      le_rfl) (by positivity)
  · exact (inv_square_integrable (by linarith : 0<R)).const_mul _
  · apply ae_of_all
    intro x
    have h₁ := tendsto_nhds_of_tendsto_nhdsWithin h1
    have h₂ := tendsto_nhds_of_tendsto_nhdsWithin h2
    have hw := (show Continuous (fun s ↦ wave s C D x) by unfold wave; fun_prop).continuousAt.tendsto.comp h₂
    have hfr := (pointwise_limit A B x ha).comp h1
    have hfl := (pointwise_limit E G x he).comp h3
    have hcx := (show Continuous (fun s ↦ coef s A) by unfold coef; fun_prop).continuousAt.tendsto.comp h₁
    have h12 : Tendsto (fun i ↦ s₁ i+s₂ i) l (𝓝 0) := by simpa using h₁.add h₂
    have hm := (show Continuous (fun s ↦ Nonresonance.amplitude s (A+C) (B+D) x) by
      unfold Nonresonance.amplitude wave; fun_prop).continuousAt.tendsto.comp h12
    exact ((hw.mul (hJ.sub hfl)).mul hfr).sub ((hJ.div hcx (coeff_ne 0 A ha)).mul hm)

end
end MO229290.GeneralTail
end

section
open Filter Set MeasureTheory
open scoped Topology
namespace MO229290.GeneralTail
open Nonresonance
noncomputable section

def raw (s₁ s₂ s₃ A B C D E G : ℝ) (J : ℂ) (x : ℝ) : ℂ :=
  wave s₂ C D x*(J-F s₃ E G x)*F s₁ A B x

private theorem model_int {s R : ℝ} (hs : 0<s) (hR : 0<R) (A B : ℝ) :
    IntegrableOn (amplitude s A B) (Ioi R) := by
  refine (((integrable_exp_neg_mul_sq hs).div_const R).integrableOn).mono' ?_ ?_
  · exact (by unfold amplitude wave; fun_prop : Measurable (amplitude s A B)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hRx : R<x := hx
    simp only [amplitude,norm_div,norm_wave,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR.trans hRx)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hR hRx.le

theorem ray_split {s₁ s₂ s₃ A B C D E G R : ℝ} (J : ℂ)
    (h1 : 0<s₁) (h11 : s₁≤1) (h2 : 0<s₂) (h3 : 0<s₃) (h31 : s₃≤1)
    (ha : A≠0) (he : E≠0) (hRA : start A B≤R) (hRE : start E G≤R) :
    (∫ x in Ioi R, raw s₁ s₂ s₃ A B C D E G J x) =
      (∫ x in Ioi R, rayRemainder s₁ s₂ s₃ A B C D E G J x) +
      (J/coef s₁ A)*(∫ x in Ioi R, amplitude (s₁+s₂) (A+C) (B+D) x) := by
  have hR1 : 1≤R := (le_max_left ..).trans hRA
  have hR : 0<R := by linarith
  have hr : IntegrableOn (rayRemainder s₁ s₂ s₃ A B C D E G J) (Ioi R) := by
    apply ((inv_square_integrable hR).const_mul (‖J‖*size A B+size E G*size A B)).mono'
    · have hF := (continuous_F h1 A B).measurable
      have hG := (continuous_F h3 E G).measurable
      refine Measurable.aestronglyMeasurable ?_
      unfold rayRemainder amplitude wave
      fun_prop
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      have hRx : R<x := hx
      exact rayRemainder_bound J h1 h11 h2.le h3 h31 ha he (hRA.trans hRx.le) (hRE.trans hRx.le)
  have hg := (model_int (add_pos h1 h2) hR (A+C) (B+D)).const_mul (J/coef s₁ A)
  rw [← integral_const_mul,← integral_add hr hg]
  apply integral_congr_ae
  filter_upwards with x
  simp [raw,rayRemainder]

theorem small_eventually {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝[>] 0)) : ∀ᶠ i in l, 0<u i ∧ u i≤1 := by
  have hpos := hu.eventually (p := fun t : ℝ ↦ 0<t) self_mem_nhdsWithin
  have hlt := (tendsto_nhds_of_tendsto_nhdsWithin hu).eventually
    (p := fun t : ℝ ↦ t<1) (Iio_mem_nhds (by norm_num))
  filter_upwards [hpos,hlt] with i hi hj using ⟨hi,hj.le⟩

theorem regular_ray {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (s₁ s₂ s₃ : ι → ℝ) (J : ι → ℂ) (j : ℂ)
    (h1 : Tendsto s₁ l (𝓝[>] 0)) (h2 : Tendsto s₂ l (𝓝[>] 0))
    (h3 : Tendsto s₃ l (𝓝[>] 0)) (hJ : Tendsto J l (𝓝 j))
    (A B C D E G R : ℝ) (ha : A≠0) (he : E≠0)
    (hRA : start A B≤R) (hRE : start E G≤R) (hn : A+C≠0 ∨ B+D≠0) :
    ∃ z : ℂ, Tendsto (fun i ↦ ∫ x in Ioi R, raw (s₁ i) (s₂ i) (s₃ i) A B C D E G (J i) x)
      l (𝓝 z) := by
  have hR1 : 1≤R := (le_max_left ..).trans hRA
  obtain ⟨z,hz⟩ := abel_nonresonant (A+C) (B+D) hn (show 0<R by linarith)
  have h12 : Tendsto (fun i ↦ s₁ i+s₂ i) l (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_nhds_of_tendsto_nhdsWithin h1).add (tendsto_nhds_of_tendsto_nhdsWithin h2)
    · filter_upwards [small_eventually h1,small_eventually h2] with i hi hj using add_pos hi.1 hj.1
  have hcx := (show Continuous (fun s ↦ coef s A) by unfold coef; fun_prop).continuousAt.tendsto.comp
    (tendsto_nhds_of_tendsto_nhdsWithin h1)
  have hcz : coef 0 A≠0 := norm_pos_iff.mp ((abs_pos.mpr ha).trans_le (coef_pos ha))
  have hsum := (joint_ray_limit s₁ s₂ s₃ J j h1 h2 h3 hJ A B C D E G R ha he hRA hRE).add
    ((hJ.div hcx hcz).mul (hz.comp h12))
  refine ⟨_,hsum.congr' ?_⟩
  filter_upwards [small_eventually h1,small_eventually h2,small_eventually h3] with i hi hj hk
  exact (ray_split (J i) hi.1 hi.2 hj.1 hk.1 hk.2 ha he hRA hRE).symm

end
end MO229290.GeneralTail
end

section
open Filter Set MeasureTheory
open scoped Topology
namespace MO229290.GeneralTail
open Nonresonance
noncomputable section

private theorem wave_norm_le {s : ℝ} (hs : 0≤ s) (A B x : ℝ) : ‖wave s A B x‖≤1 := by
  rw [norm_wave,Real.exp_le_one_iff]
  nlinarith [mul_nonneg hs (sq_nonneg x)]

private theorem central_tail {s A B R x : ℝ} (hs : 0<s) (hs1 : s≤1) (ha : A≠0)
    (hR : start A B≤R) (hx : x∈Icc (-R) R) : ‖F s A B x‖≤2*R+size A B/R := by
  have hi := wave_int hs A B
  have split : (∫ y in x..R, wave s A B y)+F s A B R=F s A B x :=
    intervalIntegral.integral_interval_add_Ioi hi.integrableOn hi.integrableOn
  have part := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=x) (b:=R) (fun y _ ↦ wave_norm_le hs.le A B y)
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2)] at part
  rw [← split]
  apply (norm_add_le _ _).trans
  linarith [(simple_tail hs hs1 ha hR).1,hx.1]

theorem compact_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (s₁ s₂ s₃ : ι → ℝ) (J : ι → ℂ) (j : ℂ)
    (h1 : Tendsto s₁ l (𝓝[>] 0)) (h2 : Tendsto s₂ l (𝓝[>] 0))
    (h3 : Tendsto s₃ l (𝓝[>] 0)) (hJ : Tendsto J l (𝓝 j))
    (A B C D E G R : ℝ) (ha : A≠0) (he : E≠0)
    (hRA : start A B≤R) (hRE : start E G≤R) :
    ∃ z : ℂ, Tendsto (fun i ↦ ∫ x in -R..R, raw (s₁ i) (s₂ i) (s₃ i) A B C D E G (J i) x)
      l (𝓝 z) := by
  have hR1 : 1≤R := (le_max_left ..).trans hRA
  have hR : 0<R := by linarith
  let U := 2*R+size A B/R
  let V := 2*R+size E G/R
  have hV : 0≤V := by dsimp [V,size,errorBound,major,scale]; positivity
  have hJbound : ∀ᶠ i in l, ‖J i‖ ≤ ‖j‖+1 :=
    (hJ.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ le_of_lt h
  simp only [intervalIntegral.integral_of_le (show -R≤R by linarith)]
  refine ⟨∫ x in Ioc (-R) R, wave 0 C D x*(j-Fzero E G x)*Fzero A B x,?_⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (‖j‖+1+V)*U)
  · filter_upwards [small_eventually h1,small_eventually h3] with i hi hk
    have hf := (continuous_F hi.1 A B).measurable
    have hg := (continuous_F hk.1 E G).measurable
    refine Measurable.aestronglyMeasurable ?_
    unfold raw wave
    fun_prop
  · filter_upwards [small_eventually h1,small_eventually h2,small_eventually h3,hJbound] with i hi hj hk hn
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    have hh : x∈Icc (-R) R := ⟨hx.1.le,hx.2⟩
    have h₁ := central_tail hi.1 hi.2 ha hRA hh
    have h₃ := central_tail hk.1 hk.2 he hRE hh
    rw [raw,norm_mul,norm_mul]
    refine mul_le_mul ?_ h₁ (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) (wave_norm_le hj.1.le ..)).trans
      ((norm_sub_le _ _).trans (add_le_add hn h₃))
  · exact integrableOn_const (by simp)
  · apply ae_of_all
    intro x
    have hw := (show Continuous (fun s ↦ wave s C D x) by unfold wave; fun_prop).continuousAt.tendsto.comp
      (tendsto_nhds_of_tendsto_nhdsWithin h2)
    exact (hw.mul (hJ.sub ((pointwise_limit E G x he).comp h3))).mul ((pointwise_limit A B x ha).comp h1)

def quadCoef (s A : ℝ) : ℂ := (s:ℂ)-Complex.I*(A:ℂ)
def Jvalue (s A B : ℝ) : ℂ :=
  ((Real.pi:ℂ)/quadCoef s A)^(1/2:ℂ)*Complex.exp (-(B:ℂ)^2/(4*quadCoef s A))

theorem gaussian_full {s : ℝ} (hs : 0<s) (A B : ℝ) :
    (∫ x, wave s A B x)=Jvalue s A B := by
  have hh : (-quadCoef s A).re<0 := by simpa [quadCoef,Complex.mul_re] using hs
  have h := integral_cexp_quadratic hh (Complex.I*(B:ℂ)) 0
  simp only [add_zero,neg_neg,zero_sub] at h
  calc
    _ = ∫ x : ℝ, Complex.exp (-quadCoef s A*(x:ℂ)^2+(Complex.I*(B:ℂ))*(x:ℂ)) := by
      apply integral_congr_ae
      filter_upwards with x
      unfold wave quadCoef
      congr 1
      ring
    _ = _ := by
      rw [h]
      unfold Jvalue
      rw [mul_pow,Complex.I_sq]
      ring_nf

private theorem quad_ne (s : ℝ) {A : ℝ} (ha : A≠0) : quadCoef s A≠0 := by
  intro hz
  have hi := congrArg Complex.im hz
  simp [quadCoef,Complex.mul_im] at hi
  exact ha hi

theorem Jvalue_ne (s A B : ℝ) (ha : A≠0) : Jvalue s A B≠0 := by
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (quad_ne s ha)))

theorem Jvalue_cont (A B : ℝ) (ha : A≠0) : Continuous (fun s ↦ Jvalue s A B) := by
  rw [continuous_iff_continuousAt]
  intro s
  have hq : Continuous (fun s ↦ quadCoef s A) := by unfold quadCoef; fun_prop
  have hπ : ContinuousAt (fun t : ℝ ↦ (Real.pi:ℂ)/quadCoef t A) s :=
    continuousAt_const.div hq.continuousAt (quad_ne s ha)
  have hslit : (Real.pi:ℂ)/quadCoef s A∈Complex.slitPlane := by
    right
    have h : ((Real.pi:ℂ)/quadCoef s A).im = Real.pi*A/(quadCoef s A).normSq := by
      simp [Complex.div_im,quadCoef,Complex.mul_im]
      ring
    rw [h]
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero ha) (Complex.normSq_pos.mpr (quad_ne s ha)).ne'
  have hcp : ContinuousAt (fun t : ℝ ↦ ((Real.pi:ℂ)/quadCoef t A)^(1/2:ℂ)) s :=
    (continuousAt_cpow_const (b:=(1/2:ℂ)) hslit).tendsto.comp hπ.tendsto
  have he : ContinuousAt (fun t : ℝ ↦ -(B:ℂ)^2/(4*quadCoef t A)) s :=
    continuousAt_const.div (continuousAt_const.mul hq.continuousAt) (mul_ne_zero (by norm_num) (quad_ne s ha))
  exact hcp.mul (Complex.continuous_exp.continuousAt.tendsto.comp he.tendsto)

end
end MO229290.GeneralTail
end

section
open MeasureTheory Filter Set Topology
open MO229290.Nonresonance MO229290.GeneralTail
noncomputable section
namespace MO229290

theorem dampedPhase_eq_wave (s a b : ℝ) : dampedPhase s a b = wave s a b := by
  funext x
  unfold dampedPhase wave
  congr 1
  ring

theorem wave_neg_x (s a b x : ℝ) : wave s a b (-x) = wave s a (-b) x := by
  unfold wave
  congr 1
  push_cast
  ring

theorem Jvalue_neg_linear (s a b : ℝ) : Jvalue s a (-b) = Jvalue s a b := by
  simp [Jvalue]

theorem wave_left {s : ℝ} (hs : 0<s) (a b x : ℝ) :
    leftPrimitive (wave s a b) x = Jvalue s a b - F s a b x := by
  rw [leftPrimitive_eq_total_sub (wave_int hs ..),gaussian_full hs]
  rfl

theorem F_reflect {s : ℝ} (hs : 0<s) (a b x : ℝ) :
    F s a b (-x) = Jvalue s a (-b) - F s a (-b) x := by
  rw [← wave_left hs]
  simpa only [neg_neg,wave_neg_x,rightPrimitive,F] using
    (leftPrimitive_neg (wave s a (-b)) (-x)).symm

def posIntegrand (η a b : Fin 3 → ℝ) (x : ℝ) : ℂ :=
  raw (η 0) (η 1) (η 2) (a 0) (b 0) (a 1) (b 1) (a 2) (b 2)
    (Jvalue (η 2) (a 2) (b 2)) x

def negIntegrand (η a b : Fin 3 → ℝ) (x : ℝ) : ℂ :=
  raw (η 2) (η 1) (η 0) (a 2) (-b 2) (a 1) (-b 1) (a 0) (-b 0)
    (Jvalue (η 0) (a 0) (-b 0)) x

theorem posIntegrand_reflect (η a b : Fin 3 → ℝ) (hs : ∀ i,0<η i) (x : ℝ) :
    posIntegrand η a b (-x) = negIntegrand η a b x := by
  simp only [posIntegrand,negIntegrand,raw,wave_neg_x,F_reflect (hs 0),F_reflect (hs 2),
    Jvalue_neg_linear]
  ring

theorem fullOrdered_split (η a b : Fin 3 → ℝ) (hs : ∀ i, 0<η i) (R : ℝ) :
    fullOrdered η a b = (∫ x in -R..R,posIntegrand η a b x) +
      (∫ x in Ioi R,posIntegrand η a b x) + (∫ x in Ioi R,negIntegrand η a b x) := by
  have hi := reordered_integrable (wave_int (hs 0) (a 0) (b 0))
    (wave_int (hs 1) (a 1) (b 1)) (wave_int (hs 2) (a 2) (b 2))
  have hk : Integrable (posIntegrand η a b) := by
    change Integrable (fun x => wave (η 1) (a 1) (b 1) x *
      (Jvalue (η 2) (a 2) (b 2)-F (η 2) (a 2) (b 2) x)*F (η 0) (a 0) (b 0) x)
    simpa only [wave_left (hs 2),F,rightPrimitive] using hi
  have H : fullOrdered η a b = ∫ x,posIntegrand η a b x := by
    simpa only [dampedPhase_eq_wave,posIntegrand,raw,wave_left (hs 2),rightPrimitive,F] using
      fullOrdered_integral η a b hs
  rw [H,split_reflected _ hk R]
  simp only [posIntegrand_reflect η a b hs]

def jointDamping : Filter (Fin 3 → ℝ) := 𝓝[positiveDamping] 0

instance jointDamping_countablyGenerated : jointDamping.IsCountablyGenerated :=
  inferInstanceAs ((𝓝[positiveDamping] (0 : Fin 3 → ℝ)).IsCountablyGenerated)

theorem joint_coord (i : Fin 3) : Tendsto (fun η : Fin 3 → ℝ => η i) jointDamping (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(continuous_apply i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [show ∀ᶠ η in jointDamping, η ∈ positiveDamping from self_mem_nhdsWithin]
    with η hη using hη i

def radialCut (a b : Fin 3 → ℝ) : ℝ := max (start (a 0) (b 0)) (start (a 2) (b 2))

theorem start_neg_linear (a b : ℝ) : start a (-b) = start a b := by simp [start]



theorem fullOrdered_sufficient (a b : Fin 3 → ℝ) (ha : a 0 ≠ 0) (he : a 2 ≠ 0)
    (hreg : adjacentRegular a b) :
    ∃ z : ℂ, Tendsto (fun η => fullOrdered η a b) jointDamping (𝓝 z) := by
  let R := radialCut a b
  have hA : start (a 0) (b 0) ≤ R := le_max_left .. 
  have hE : start (a 2) (b 2) ≤ R := le_max_right ..
  have hAn : start (a 0) (-b 0) ≤ R := (start_neg_linear ..).le.trans hA
  have hEn : start (a 2) (-b 2) ≤ R := (start_neg_linear ..).le.trans hE
  have hj (i : Fin 3) (v : ℝ) (hi : a i ≠ 0) :
      Tendsto (fun η : Fin 3 → ℝ => Jvalue (η i) (a i) v) jointDamping (𝓝 (Jvalue 0 (a i) v)) :=
    (Jvalue_cont (a i) v hi).continuousAt.tendsto.comp ((joint_coord i).mono_right nhdsWithin_le_nhds)
  have hback : a 2 + a 1 ≠ 0 ∨ -b 2 + -b 1 ≠ 0 := by
    rcases hreg.2 with h|h
    · left; rwa [add_comm]
    · right; rw [← neg_add,neg_ne_zero,add_comm]; exact h
  obtain ⟨u,hu⟩ := compact_limit _ _ _ _ _ (joint_coord 0) (joint_coord 1) (joint_coord 2)
    (hj 2 (b 2) he) _ _ (a 1) (b 1) _ _ R ha he hA hE
  obtain ⟨v,hv⟩ := regular_ray _ _ _ _ _ (joint_coord 0) (joint_coord 1) (joint_coord 2)
    (hj 2 (b 2) he) _ _ (a 1) (b 1) _ _ R ha he hA hE hreg.1
  obtain ⟨w,hw⟩ := regular_ray _ _ _ _ _ (joint_coord 2) (joint_coord 1) (joint_coord 0)
    (hj 0 (-b 0) ha) _ _ (a 1) (-b 1) _ _ R he ha hEn hAn hback
  refine ⟨u+v+w,((hu.add hv).add hw).congr' ?_⟩
  filter_upwards [show ∀ᶠ η in jointDamping, η ∈ positiveDamping from self_mem_nhdsWithin] with η hη
  exact (fullOrdered_split η a b hη R).symm

end MO229290
end
end

section
open Filter Set MeasureTheory
open scoped Topology
namespace MO229290.GeneralTail
open Nonresonance
noncomputable section

theorem inv_log_zero :
    Tendsto (fun r : ℝ ↦ ((Real.log r:ℂ))⁻¹) atTop (𝓝 0) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv] using h

private theorem resonant_scalar_slope {T : ℝ} (ht : 1≤T) :
    Tendsto (fun r : ℝ ↦ (∫ x in Ioi T, kernel (1/r^2) x)/Real.log r) atTop (𝓝 1) := by
  let S := fun r : ℝ ↦ ∫ x in Ioi T, kernel (1/r^2) x
  let C := 3+|Real.log 2|+|T-2|
  have hbound : ∀ᶠ r : ℝ in atTop, |S r-Real.log r|≤C := by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
    have hp : 0<r := by linarith
    have hR : (∫x in (2:ℝ)..T,kernel (1/r^2) x) + S r=weight (1/r^2) :=
      intervalIntegral.integral_interval_add_Ioi (kernel_integrable hp (by norm_num)) (kernel_integrable hp (by linarith))
    have hmid : |∫x in (2:ℝ)..T,kernel (1/r^2) x|≤|T-2| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(2:ℝ)) (b:=T) (C:=1)
        (f:=kernel (1/r^2)) (by
          intro x hx
          have hx1 : 1≤x := (le_min (by norm_num) ht).trans hx.1.le
          have hxe : 0<x := by linarith
          have he : Real.exp (-2*(1/r^2)*x^2)≤1 := by
            apply Real.exp_le_one_iff.mpr
            have := mul_nonneg (show 0≤2*(1/r^2) by positivity) (sq_nonneg x)
            linarith
          rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤kernel (1/r^2) x by unfold kernel; positivity)]
          exact (div_le_one hxe).mpr (he.trans hx1))
      simpa [Real.norm_eq_abs] using h
    have hh := weight_log hr
    rw [Real.log_div hp.ne' (by norm_num)] at hh
    rw [abs_le] at hmid hh ⊢
    dsimp [C]
    constructor <;> linarith [neg_abs_le (Real.log 2),le_abs_self (Real.log 2)]
  have err : Tendsto (fun r : ℝ ↦ (S r-Real.log r)/Real.log r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g:=fun r : ℝ ↦ C/Real.log r) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    · filter_upwards [hbound,eventually_gt_atTop (1:ℝ)] with r hr h1
      have hp := Real.log_pos h1
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]
      exact div_le_div_of_nonneg_right hr hp.le
    · simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
        ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C)
  have h := err.add (tendsto_const_nhds (x:= (1:ℝ)))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  change (S r-Real.log r)/Real.log r+1=S r/Real.log r
  field_simp [(Real.log_pos hr).ne']
  ring

private theorem amplitude_zero (η x : ℝ) :
    Nonresonance.amplitude (η+η) 0 0 x = (kernel η x:ℂ) := by
  unfold Nonresonance.amplitude wave kernel
  push_cast
  congr 1
  congr 1
  ring

theorem ray_log_slope (A B C D E G T : ℝ) (ha : A≠0) (he : E≠0)
    (hA : start A B≤T) (hE : start E G≤T) :
    Tendsto (fun r : ℝ ↦ (∫ x in Ioi T,
      raw (1/r^2) (1/r^2) (1/r^2) A B C D E G (Jvalue (1/r^2) E G) x)/(Real.log r:ℂ))
      atTop (𝓝 (if A+C=0 ∧ B+D=0 then Jvalue 0 E G/coef 0 A else 0)) := by
  let u := fun r : ℝ ↦ 1/r^2
  let J := fun r : ℝ ↦ Jvalue (u r) E G
  have hu : Tendsto u atTop (𝓝[>] 0) := inverse_square_path
  have h0 := tendsto_nhds_of_tendsto_nhdsWithin hu
  have hJ : Tendsto J atTop (𝓝 (Jvalue 0 E G)) := (Jvalue_cont E G he).continuousAt.tendsto.comp h0
  have hcz : coef 0 A≠0 := norm_pos_iff.mp ((abs_pos.mpr ha).trans_le (coef_pos ha))
  by_cases hn : A+C=0 ∧ B+D=0
  · rw [if_pos hn]
    have hrem := joint_ray_limit u u u J _ hu hu hu hJ A B C D E G T ha he hA hE
    have hcoef := hJ.div (((show Continuous (fun z ↦ coef z A) by unfold coef; fun_prop).continuousAt.tendsto).comp h0) hcz
    have hmodel := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (resonant_scalar_slope ((le_max_left ..).trans hA))
    have htotal := (hrem.mul inv_log_zero).add (hcoef.mul hmodel)
    simp only [mul_zero,Complex.ofReal_one,mul_one,zero_add] at htotal
    apply htotal.congr'
    filter_upwards [small_eventually hu] with r hr
    change (∫ x in Ioi T, rayRemainder (u r) (u r) (u r) A B C D E G (J r) x)*_+
      (J r/coef (u r) A)*(((∫x in Ioi T,kernel (u r) x)/Real.log r:ℝ):ℂ)=
      (∫x in Ioi T,raw (u r) (u r) (u r) A B C D E G (J r) x)/(Real.log r:ℂ)
    rw [ray_split (J r) hr.1 hr.2 hr.1 hr.1 hr.2 ha he hA hE,hn.1,hn.2]
    simp_rw [amplitude_zero]
    rw [integral_complex_ofReal,Complex.ofReal_div]
    ring
  · rw [if_neg hn]
    have hnon : A+C≠0 ∨ B+D≠0 := not_and_or.mp hn
    obtain ⟨z,hz⟩ := regular_ray u u u J _ hu hu hu hJ A B C D E G T ha he hA hE hnon
    change Tendsto (fun r ↦ (∫x in Ioi T,raw (u r) (u r) (u r) A B C D E G (J r) x)/(Real.log r:ℂ)) atTop (𝓝 0)
    simpa only [div_eq_mul_inv,mul_zero] using hz.mul inv_log_zero

end
end MO229290.GeneralTail
end

section
open MeasureTheory Filter Set Topology
open MO229290.Nonresonance MO229290.GeneralTail
noncomputable section
namespace MO229290

def leadingCoeff (a b : Fin 3 → ℝ) : ℂ :=
  (if a 0 + a 1 = 0 ∧ b 0 + b 1 = 0 then Jvalue 0 (a 2) (b 2)/coef 0 (a 0) else 0) +
  (if a 2 + a 1 = 0 ∧ -b 2 + -b 1 = 0 then Jvalue 0 (a 0) (-b 0)/coef 0 (a 2) else 0)

theorem fullOrdered_ray_slope (a b : Fin 3 → ℝ) (ha : a 0 ≠ 0) (he : a 2 ≠ 0) :
    Tendsto (fun r : ℝ => fullOrdered (fun _ => 1/r^2) a b / (Real.log r : ℂ))
      atTop (𝓝 (leadingCoeff a b)) := by
  let T := radialCut a b
  have hA : start (a 0) (b 0) ≤ T := le_max_left ..
  have hE : start (a 2) (b 2) ≤ T := le_max_right ..
  have hAn : start (a 0) (-b 0) ≤ T := (start_neg_linear ..).le.trans hA
  have hEn : start (a 2) (-b 2) ≤ T := (start_neg_linear ..).le.trans hE
  have hj : Tendsto (fun r : ℝ => Jvalue (1/r^2) (a 2) (b 2)) atTop
      (𝓝 (Jvalue 0 (a 2) (b 2))) :=
    (Jvalue_cont _ _ he).continuousAt.tendsto.comp (inverse_square_path.mono_right nhdsWithin_le_nhds)
  obtain ⟨u,hu⟩ := compact_limit _ _ _ _ _ inverse_square_path inverse_square_path inverse_square_path
    hj _ _ (a 1) (b 1) _ _ T ha he hA hE
  have hp := ray_log_slope _ _ (a 1) (b 1) _ _ T ha he hA hE
  have hn := ray_log_slope _ _ (a 1) (-b 1) _ _ T he ha hEn hAn
  have hc := hu.mul inv_log_zero
  simp only [mul_zero] at hc
  have hh := (hc.add hp).add hn
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [fullOrdered_split _ a b (fun _ => by positivity) T, add_div, add_div]
  simp only [posIntegrand,negIntegrand,div_eq_mul_inv]

theorem leadingCoeff_ne_of_resonance (a b : Fin 3 → ℝ) (ha : a 0 ≠ 0) (he : a 2 ≠ 0)
    (h : ¬adjacentRegular a b) : leadingCoeff a b ≠ 0 := by
  have hz {A : ℝ} (hA : A ≠ 0) : coef 0 A ≠ 0 :=
    norm_pos_iff.mp ((abs_pos.mpr hA).trans_le (coef_pos hA))
  have up := div_ne_zero (Jvalue_ne 0 (a 2) (b 2) he) (hz ha)
  have down := div_ne_zero (Jvalue_ne 0 (a 0) (-b 0) ha) (hz he)
  unfold leadingCoeff
  by_cases hp : a 0 + a 1 = 0 ∧ b 0 + b 1 = 0
  · rw [if_pos hp]
    by_cases hn : a 2 + a 1 = 0 ∧ -b 2 + -b 1 = 0
    · have haa : a 2 = a 0 := by linarith [hp.1,hn.1]
      have hbb : b 2 = b 0 := by linarith [hp.2,hn.2]
      rw [if_pos hn,haa,hbb,Jvalue_neg_linear,← two_mul]
      exact mul_ne_zero (by norm_num) (div_ne_zero (Jvalue_ne _ _ _ ha) (hz ha))
    · simpa only [if_neg hn,add_zero] using up
  · rw [if_neg hp,zero_add]
    by_cases hn : a 2 + a 1 = 0 ∧ -b 2 + -b 1 = 0
    · simpa only [if_pos hn] using down
    · exfalso
      apply h
      constructor
      · by_cases h0 : a 0+a 1=0
        · exact Or.inr (fun e => hp ⟨h0,e⟩)
        · exact Or.inl h0
      · by_cases h0 : a 1+a 2=0
        · right
          intro e
          exact hn ⟨by linarith,by linarith⟩
        · exact Or.inl h0

theorem fullOrdered_classification (a b : Fin 3 → ℝ) (ha : a 0 ≠ 0) (he : a 2 ≠ 0) :
    (∃ z : ℂ, Tendsto (fun η => fullOrdered η a b) jointDamping (𝓝 z)) ↔ adjacentRegular a b := by
  refine ⟨?_,fullOrdered_sufficient a b ha he⟩
  rintro ⟨z,hz⟩
  by_contra hn
  have hfinite := hz.comp (diagonal_damping_tendsto inverse_square_path)
  have hzero := hfinite.mul inv_log_zero
  apply leadingCoeff_ne_of_resonance a b ha he hn
  apply tendsto_nhds_unique (fullOrdered_ray_slope a b ha he)
  simpa only [mul_zero,div_eq_mul_inv,Function.comp_apply] using hzero

end MO229290
end
end

section
open MeasureTheory Filter Set
open scoped Topology

namespace MO229290
noncomputable section

theorem den_lower {η b x : ℝ} (hb : |b| ≤ 1) (hx : 2 ≤ x) : x ≤ ‖den η b x‖ := by
  have h := Complex.abs_im_le_norm (den η b x)
  have he : (den η b x).im = -(2*x+b) := by
    simp [den,q,Complex.mul_re,Complex.mul_im]
    ring
  rw [he, abs_neg] at h
  exact le_trans (by linarith [(abs_le.mp hb).1, le_abs_self (2*x+b)]) h

theorem two_q_bound {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) : ‖2*q η‖ ≤ 4 := by
  calc ‖2*q η‖ = 2*‖(η:ℂ)-Complex.I‖ := by simp [q]
       _ ≤ 2*(‖(η:ℂ)‖+‖Complex.I‖) := by gcongr; exact norm_sub_le .. 
       _ ≤ 4 := by simp [abs_of_nonneg hη]; linarith

theorem chirp_hasDerivAt (η b x : ℝ) :
    HasDerivAt (chirp η b) (-(den η b x)*chirp η b x) x := by
  have hh : HasDerivAt (fun z : ℂ ↦ Complex.exp (-q η*z^2 + Complex.I*(b:ℂ)*z))
      (-(den η b x)*chirp η b x) (x:ℂ) := by
    convert! (((((hasDerivAt_id (x:ℂ)).pow 2).const_mul (-q η)).add
      ((hasDerivAt_id (x:ℂ)).const_mul (Complex.I*(b:ℂ)))).cexp) using 1
    simp [chirp,den]
    ring
  exact hh.comp_ofReal

private theorem den_hasDerivAt (η b x : ℝ) : HasDerivAt (den η b) (2*q η) x := by
  have hd : HasDerivAt (fun z : ℂ ↦ 2*q η*z-Complex.I*(b:ℂ)) (2*q η) (x:ℂ) := by
    simpa only [id_eq,mul_one] using
      (((hasDerivAt_id (x:ℂ)).const_mul (2*q η)).sub_const (Complex.I*(b:ℂ)))
  exact hd.comp_ofReal

private def primitive (η b x : ℝ) : ℂ :=
  -chirp η b x / den η b x + (2*q η)*chirp η b x/(den η b x)^3

private def remainder (η b x : ℝ) : ℂ :=
  3*(2*q η)^2*chirp η b x/(den η b x)^4

private theorem primitive_deriv {η b x : ℝ} (hx : den η b x ≠ 0) :
    HasDerivAt (primitive η b) (chirp η b x - remainder η b x) x := by
  let f := chirp_hasDerivAt η b x
  let g := den_hasDerivAt η b x
  convert! (f.neg.div g hx).add ((f.const_mul (2*q η)).div (g.pow 3) (pow_ne_zero _ hx)) using 1
  simp only [remainder,Pi.neg_apply,Pi.pow_apply]
  field_simp
  ring

private theorem term_bound {η b x C : ℝ} {z : ℂ} (n : ℕ)
    (hη : 0 ≤ η) (hb : |b| ≤ 1) (hx : 2 ≤ x) (hz : ‖z‖ ≤ C) :
    ‖z*chirp η b x / (den η b x)^n‖ ≤ C/x^n := by
  rw [norm_div,norm_mul,norm_pow,norm_chirp]
  apply div_le_div₀ (le_trans (norm_nonneg z) hz)
  · simpa using mul_le_mul hz (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x] :
      -η*x^2 ≤ 0)) (Real.exp_pos _).le (le_trans (norm_nonneg z) hz)
  · positivity
  · gcongr
    exact den_lower hb hx

private theorem remainder_bound {η b x : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hb : |b| ≤ 1) (hx : 2 ≤ x) : ‖remainder η b x‖ ≤ 48/x^4 := by
  apply term_bound 4 hη hb hx
  rw [norm_mul,norm_pow]
  rw [show ‖(3:ℂ)‖ = 3 by norm_num]
  nlinarith [two_q_bound hη hη1, norm_nonneg (2*q η),
    mul_nonneg (sub_nonneg.mpr (two_q_bound hη hη1)) (show 0 ≤ 4+‖2*q η‖ by positivity)]

private theorem primitive_limit {η b : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hb : |b| ≤ 1) :
    Tendsto (primitive η b) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    calc
      ‖primitive η b x‖ ≤ ‖-chirp η b x / den η b x‖+
          ‖2*q η*chirp η b x/(den η b x)^3‖ := norm_add_le .. 
      _ ≤ 1/x + 4/x^3 := add_le_add (by
          simpa using term_bound (z := (-1 : ℂ)) 1 hη hb hx (by norm_num : ‖(-1:ℂ)‖ ≤ (1:ℝ)))
        (term_bound 3 hη hb hx (two_q_bound hη hη1))
  · have h1 : Tendsto (fun t : ℝ ↦ 1/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun t : ℝ ↦ 4/t^3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    simpa using h1.add h3

private theorem inverse4_form (x : ℝ) (hx : 0 ≤ x) : x^(-(4:ℝ)) = 1/x^4 := by
  rw [Real.rpow_neg hx]
  norm_num [one_div]

/-- A uniform two-term integration-by-parts estimate for both linear phases. -/
theorem tail_approx {η b x : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hb : |b| ≤ 1) (hx : 2 ≤ x) :
    ‖tail η b x - chirp η b x / den η b x‖ ≤ 20/x^3 := by
  have hx0 : 0 < x := by linarith
  have hmajor : IntegrableOn (fun t : ℝ ↦ 48*t^(-(4:ℝ))) (Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(4:ℝ) < -1) hx0).const_mul _
  have hm : ∀ᵐ t ∂volume.restrict (Ioi x), ‖remainder η b t‖ ≤ 48*t^(-(4:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htx : x < t := ht
    rw [inverse4_form _ (hx0.trans htx).le, mul_one_div]
    exact remainder_bound hη.le hη1 hb (hx.trans htx.le)
  have hmeas : Measurable (remainder η b) := by
    unfold remainder den
    have hc := (chirp_continuous η b).measurable
    fun_prop
  have hR : IntegrableOn (remainder η b) (Ioi x) := hmajor.mono' hmeas.aestronglyMeasurable hm
  have hid := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := primitive η b) (f' := fun t ↦ chirp η b t - remainder η b t) (a := x)
    (fun t ht ↦ primitive_deriv (norm_pos_iff.mp (lt_of_lt_of_le (hx0.trans_le ht)
      (den_lower hb (hx.trans ht)))))
    ((chirp_integrable hη b).integrableOn.sub hR) (primitive_limit hη.le hη1 hb)
  rw [integral_sub (chirp_integrable hη b).integrableOn hR, zero_sub] at hid
  have hmain : tail η b x - chirp η b x/den η b x =
      (∫ t in Ioi x, remainder η b t) - 2*q η*chirp η b x/(den η b x)^3 := by
    unfold tail
    unfold primitive at hid
    linear_combination hid
  have hpow := integral_Ioi_rpow_of_lt (by norm_num : -(4:ℝ) < -1) hx0
  have hint : (∫ t in Ioi x, 48*t^(-(4:ℝ))) = 16/x^3 := by
    rw [integral_const_mul,hpow]
    norm_num [Real.rpow_neg hx0.le]
    ring
  rw [hmain]
  calc
    _ ≤ ‖∫ t in Ioi x, remainder η b t‖ + ‖2*q η*chirp η b x/(den η b x)^3‖ := norm_sub_le .. 
    _ ≤ (∫ t in Ioi x, 48*t^(-(4:ℝ))) + 4/x^3 :=
      add_le_add ((norm_integral_le_integral_norm _).trans (integral_mono_ae hR.norm hmajor hm))
        (term_bound 3 hη.le hb hx (two_q_bound hη.le hη1))
    _ = _ := by rw [hint]; ring

end
end MO229290
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace MO229290

theorem chirp_le_one {η : ℝ} (hη : 0≤η) (b x : ℝ) : ‖chirp η b x‖ ≤ 1 := by
  rw [norm_chirp,Real.exp_le_one_iff]
  have := mul_nonneg hη (sq_nonneg x)
  linarith

theorem norm_two_q_lower (η : ℝ) : 1 ≤ ‖2*q η‖ := by
  have h := Complex.abs_im_le_norm (2*q η)
  norm_num [q] at h ⊢
  linarith

theorem tail_simple {η b x : ℝ} (hη : 0<η) (hη1 : η≤1) (hb : |b|≤1) (hx : 2≤x) :
    ‖tail η b x‖ ≤ 21/x ∧ ‖tail η b x - chirp η b x/(2*q η*(x:ℂ))‖ ≤ 21/x^2 := by
  have hx0 : 0<x := by linarith
  let f := chirp η b x
  let D := den η b x
  let A := 2*q η*(x:ℂ)
  have hD : x≤‖D‖ := den_lower hb hx
  have hA : x≤‖A‖ := by
    dsimp [A]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
    nlinarith [norm_two_q_lower η,mul_le_mul_of_nonneg_right (norm_two_q_lower η) hx0.le]
  have hDA : D ≠ 0 := norm_pos_iff.mp (hx0.trans_le hD)
  have hAA : A ≠ 0 := norm_pos_iff.mp (hx0.trans_le hA)
  have hf : ‖f‖≤1 := chirp_le_one hη.le _ _
  have hs : ‖f/D‖ ≤ 1/x := by
    rw [norm_div]
    exact div_le_div₀ (by norm_num) hf hx0 hD
  have hid : f/D - f/A = f*(Complex.I*(b:ℂ))/(D*A) := by
    field_simp [hDA,hAA]
    dsimp [D,A,den]
    ring
  have hdif : ‖f/D-f/A‖ ≤ 1/x^2 := by
    rw [hid,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact div_le_div₀ (by norm_num) (by nlinarith [mul_le_mul hf hb (abs_nonneg _) (by norm_num : (0:ℝ)≤1)]) (sq_pos_of_pos hx0)
      (by simpa [pow_two] using mul_le_mul hD hA hx0.le (norm_nonneg D))
  have ht := tail_approx hη hη1 hb hx
  have hp2 : 20/x^3 ≤ 20/x^2 := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg x) (show 0≤x-1 by linarith)]
  have hp1 : 20/x^3 ≤ 20/x := by
    field_simp
    nlinarith [mul_nonneg hx0.le (show 0≤x^2-1 by nlinarith)]
  constructor
  · have htri := norm_add_le (tail η b x-f/D) (f/D)
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add (ht.trans hp1) hs).trans (by ring_nf; rfl))
  · have htri := dist_triangle (tail η b x) (f/D) (f/A)
    simp only [dist_eq_norm] at htri
    exact htri.trans ((add_le_add (ht.trans hp2) hdif).trans (by ring_nf; rfl))

theorem kernel_point_error {η b x : ℝ} (hη : 0<η) (hη1 : η≤1) (hb : |b|≤1) (hx : 2≤x) (m : ℂ) :
    ‖star (chirp η b x)*(m-tail η b x)*tail η b x - (m/(2*q η))*(kernel η x:ℂ)‖ ≤
      (21*‖m‖+441)*(1/x^2) := by
  let t := tail η b x
  let f := chirp η b x
  let u := f/(2*q η*(x:ℂ))
  have hx0 : 0<x := by linarith
  have hf : ‖f‖≤1 := chirp_le_one hη.le _ _
  have ⟨ht,htu⟩ := tail_simple hη hη1 hb hx
  have hn : star f * f = (Real.exp (-2*η*x^2):ℂ) := by
    change (starRingEnd ℂ) f*f = _
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chirp]
    congr 1
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hid : star f*(m-t)*t - (m/(2*q η))*(kernel η x:ℂ) =
      star f*(m*(t-u)-t*t) := by
    dsimp [u,kernel]
    rw [Complex.ofReal_div,← hn]
    simp only [div_eq_mul_inv,mul_inv,starRingEnd_apply]
    ring
  rw [show (star (chirp η b x)*(m-tail η b x)*tail η b x - m/(2*q η)*(kernel η x:ℂ)) =
    star f*(m-t)*t - (m/(2*q η))*(kernel η x:ℂ) from rfl,hid,norm_mul,norm_star]
  calc
    _ ≤ ‖m*(t-u)-t*t‖ := mul_le_of_le_one_left (norm_nonneg _) hf
    _ ≤ ‖m‖ * ‖t-u‖ + ‖t‖*‖t‖ := by simpa [norm_mul] using norm_sub_le (m*(t-u)) (t*t)
    _ ≤ ‖m‖*(21/x^2)+(21/x)*(21/x) := add_le_add (mul_le_mul_of_nonneg_left htu (norm_nonneg _))
      (mul_le_mul ht ht (norm_nonneg _) (by positivity))
    _ = _ := by ring

end MO229290
end
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace MO229290

def mixedWeight (η c b x : ℝ) : ℂ := (kernel η x:ℂ) * Complex.exp (Complex.I*((b-c:ℝ):ℂ)*(x:ℂ))

theorem chirp_cross (η c b x : ℝ) :
    star (chirp η c x) * chirp η b x = (Real.exp (-2*η*x^2):ℂ) * Complex.exp (Complex.I*((b-c:ℝ):ℂ)*(x:ℂ)) := by
  have h : chirp η b x = chirp η c x * Complex.exp (Complex.I*((b-c:ℝ):ℂ)*(x:ℂ)) := by
    rw [chirp,chirp,← Complex.exp_add]
    push_cast
    congr 1
    ring
  conv_lhs => rw [h,← mul_assoc]
  change (starRingEnd ℂ) _ * _ * _ = _
  rw [mul_comm ((starRingEnd ℂ) (chirp η c x)),Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chirp]
  congr 2
  rw [sq,← Real.exp_add]
  congr 1
  ring

theorem mixed_point_error {η c b d x : ℝ} (hη : 0<η) (hη1 : η≤1) (hb : |b|≤1) (hd : |d|≤1)
    (hx : 2≤x) (m : ℂ) :
    ‖star (chirp η c x)*(m-tail η d x)*tail η b x - (m/(2*q η))*mixedWeight η c b x‖ ≤
      (21*‖m‖+441)*(1/x^2) := by
  let s := tail η d x
  let t := tail η b x
  let f := chirp η c x
  let u := chirp η b x/(2*q η*(x:ℂ))
  have hx0 : 0<x := by linarith
  have hf : ‖f‖≤1 := chirp_le_one hη.le _ _
  have ⟨ht,htu⟩ := tail_simple hη hη1 hb hx
  have hs := (tail_simple hη hη1 hd hx).1
  have heq : (m/(2*q η))*mixedWeight η c b x = star f * m * u := by
    dsimp [u,f,mixedWeight,kernel]
    rw [Complex.ofReal_div]
    have hz := chirp_cross η c b x
    calc
      _ = m / (2*q η) * (((Real.exp (-2*η*x^2):ℂ) * Complex.exp (Complex.I*((b-c:ℝ):ℂ)*(x:ℂ))) / (x:ℂ)) := by ring
      _ = _ := by rw [← hz]; simp only [div_eq_mul_inv,mul_inv,starRingEnd_apply]; ring
  have hid : star f*(m-s)*t - star f*m*u = star f*(m*(t-u)-s*t) := by ring
  rw [heq,show star (chirp η c x)*(m-tail η d x)*tail η b x = star f*(m-s)*t from rfl,hid,norm_mul,norm_star]
  calc
    _ ≤ ‖m*(t-u)-s*t‖ := mul_le_of_le_one_left (norm_nonneg _) hf
    _ ≤ ‖m‖*‖t-u‖+‖s‖*‖t‖ := by simpa [norm_mul] using norm_sub_le (m*(t-u)) (s*t)
    _ ≤ ‖m‖*(21/x^2)+(21/x)*(21/x) := add_le_add (mul_le_mul_of_nonneg_left htu (norm_nonneg _))
      (mul_le_mul hs ht (norm_nonneg _) (by positivity))
    _ = _ := by ring

end MO229290
end
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace MO229290

def mixedTailWeight (η c b : ℝ) : ℂ := ∫ x in Ioi (2:ℝ), mixedWeight η c b x

def amplitude (η b : ℝ) : ℂ := mass η b/(2*q η)

theorem mixedWeight_norm {η c b x : ℝ} (hx : 0<x) : ‖mixedWeight η c b x‖ = kernel η x := by
  rw [mixedWeight,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Real.norm_eq_abs,abs_of_pos (show 0<kernel η x by unfold kernel; positivity)]

theorem weight_integrable {η : ℝ} (hη : 0<η) : IntegrableOn (kernel η) (Ioi (2:ℝ)) := by
  let R := (Real.sqrt η)⁻¹
  have hr : 0<R := inv_pos.mpr (Real.sqrt_pos.mpr hη)
  have he : 1/R^2=η := by simp [R,Real.sq_sqrt hη.le]
  exact he ▸ kernel_integrable (a:=2) hr (by norm_num)

theorem mixedWeight_integrable {η : ℝ} (hη : 0<η) (b c : ℝ) :
    IntegrableOn (mixedWeight η c b) (Ioi (2:ℝ)) := by
  apply (weight_integrable hη).mono'
  · have hh : Measurable (mixedWeight η c b) := by unfold mixedWeight kernel; fun_prop
    exact hh.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact (mixedWeight_norm (by linarith [show (2:ℝ)<x from hx])).le

theorem tail_integral_error {η c b d : ℝ} (hη : 0<η) (hη1 : η≤1) (hb : |b|≤1) (hd : |d|≤1) :
    ‖(∫ x in Ioi (2:ℝ), mixedKernel η c b d x) - amplitude η d * mixedTailWeight η c b‖ ≤
      (21*‖mass η d‖+441)/2 := by
  let Y := Ioi (2:ℝ)
  let A := amplitude η d
  let w := mixedWeight η c b
  let k := mixedKernel η c b d
  have hw : IntegrableOn (fun x => A*w x) Y := (mixedWeight_integrable hη b c).const_mul A
  have hk : IntegrableOn k Y := (mixedKernel_integrable hη c b d).integrableOn
  have hC : IntegrableOn (fun x : ℝ => (21*‖mass η d‖+441)*(1/x^2)) Y :=
    (inv_square_integrable (a:=(2:ℝ)) (by norm_num)).const_mul _
  have hbound : ∀ᵐ x ∂volume.restrict Y, ‖k x-A*w x‖ ≤ (21*‖mass η d‖+441)*(1/x^2) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Y) measurableSet_Ioi] with x hx
    exact mixed_point_error hη hη1 hb hd (le_of_lt hx) _
  change ‖(∫x in Y,k x) - A * (∫x in Y,w x)‖ ≤ _
  rw [← integral_const_mul,← integral_sub hk hw]
  calc
    _ ≤ ∫ x in Y, ‖k x - A*w x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Y, (21*‖mass η d‖+441)*(1/x^2) := integral_mono_ae (hk.sub hw).norm hC hbound
    _ = _ := by rw [integral_const_mul,inv_square_integral (by norm_num : (0:ℝ)<2)]; ring

theorem same_weight (η b : ℝ) : mixedTailWeight η b b = (weight η:ℂ) := by
  simp [mixedTailWeight,mixedWeight,weight,integral_complex_ofReal]

theorem amplitude_cont (b : ℝ) : Continuous (fun η : ℝ => gaussValue η b/(2*q η)) := by
  have hq : Continuous q := by unfold q; fun_prop
  exact (gaussValue_continuous b).div (continuous_const.mul hq) (fun η => mul_ne_zero (by norm_num) (q_ne_zero η))

theorem amplitude_ne_zero (b : ℝ) : gaussValue 0 b/(2*q 0) ≠ 0 :=
  div_ne_zero (gaussValue_nonzero _ _) (mul_ne_zero (by norm_num) (q_ne_zero 0))

end MO229290
end
end

section
open MeasureTheory Set

namespace MO229290

theorem tail_center_bound {η b x : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hb : |b| ≤ 1) (hx : x ∈ Icc (-2:ℝ) 2) : ‖tail η b x‖ ≤ 15 := by
  have hi := chirp_integrable hη b
  have split : (∫ y in x..2, chirp η b y) + tail η b 2 = tail η b x :=
    intervalIntegral.integral_interval_add_Ioi hi.integrableOn hi.integrableOn
  have part := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=x) (b:=(2:ℝ)) (fun y _ => chirp_le_one hη.le b y)
  rw [← split]
  apply (norm_add_le _ _).trans
  have ht := (tail_simple (x:=2) hη hη1 hb (by norm_num)).1
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2)] at part
  linarith [hx.1]

theorem middle_bound_fixed {b d : ℝ} (hb : |b| ≤ 1) (hd : |d| ≤ 1) (c : ℝ)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ‖∫ x in (-2:ℝ)..2, mixedKernel η c b d x‖ ≤ 900 := by
  have hpoint (x : ℝ) (hx : x ∈ Set.uIoc (-2:ℝ) 2) : ‖mixedKernel η c b d x‖ ≤ 225 := by
    have hx' : x ∈ Icc (-2:ℝ) 2 := by
      rw [Set.uIoc_of_le (by norm_num : (-2:ℝ) ≤ 2)] at hx
      exact ⟨hx.1.le,hx.2⟩
    have hnx : -x ∈ Icc (-2:ℝ) 2 := by constructor <;> linarith [hx'.1,hx'.2]
    have hold : mass η d - tail η d x = tail η (-d) (-x) := by
      simpa only [neg_neg] using (tail_neg_argument hη (-d) x).symm
    rw [mixedKernel,hold,norm_mul,norm_mul,norm_star]
    have hd' := tail_center_bound hη hη1 (show |-d| ≤ 1 by simpa using hd) hnx
    have hb' := tail_center_bound hη hη1 hb hx'
    have hf := chirp_le_one hη.le c x
    exact (mul_le_mul (mul_le_mul hf hd' (norm_nonneg _) zero_le_one) hb'
      (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have H := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  norm_num at H
  exact H

theorem middle_bound {b d : ℝ} (hb : |b| ≤ 1) (hd : |d| ≤ 1) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η, 0 < η → η ≤ 1 →
      ‖∫ x in (-2:ℝ)..2, mixedKernel η c b d x‖ ≤ C :=
  ⟨900,by norm_num,fun _ hη hη1 => middle_bound_fixed hb hd c hη hη1⟩

end MO229290
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace MO229290

theorem mixedWeight_eq_amplitude (η c b x : ℝ) :
    mixedWeight η c b x = Nonresonance.amplitude (2*η) 0 (b-c) x := by
  unfold mixedWeight kernel Nonresonance.amplitude Nonresonance.wave
  rw [Complex.exp_add]
  push_cast
  simp only [mul_zero,add_zero,neg_mul]
  ring

/-- Independent of the damping parameter, a nonzero difference of stationary
linear coefficients gives a finite Abel limit for the actual mixed frequency. -/
theorem mixed_linear_limit {c b a : ℝ} (hbc : b ≠ c) (ha : 0<a) :
    ∃ L : ℂ, Tendsto (fun η : ℝ ↦ ∫ x in Ioi a, mixedWeight η c b x) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨L,hL⟩ := Nonresonance.abel_nonresonant 0 (b-c) (Or.inr (sub_ne_zero.mpr hbc)) ha
  have ht : Tendsto (fun η : ℝ ↦ 2*η) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : ContinuousAt (fun η : ℝ ↦ (2:ℝ)*η) 0 := by fun_prop
      have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
      simpa only [mul_zero] using ht
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact mul_pos (by norm_num) (show 0<η from hη)
  exact ⟨L,by simpa only [mixedWeight_eq_amplitude,Function.comp_def] using hL.comp ht⟩

end MO229290
end

section
open Filter Set Topology MeasureTheory
noncomputable section
namespace MO229290

def ray (R : ℝ) := 1/R^2
def logScale (R : ℝ) : ℂ := (Real.log R : ℂ)

theorem inv_scale_limit : Tendsto (fun R : ℝ => (logScale R)⁻¹) atTop (𝓝 0) := by
  simpa [logScale,Function.comp_def] using
    (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.comp
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)

theorem bounded_over_scale {f : ℝ → ℂ} {C : ℝ} (hf : ∀ᶠ R in atTop, ‖f R‖ ≤ C) :
    Tendsto (fun R => f R / logScale R) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun R => C*‖(logScale R)⁻¹‖)
  · filter_upwards [hf] with R hR
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  · simpa using tendsto_const_nhds.mul inv_scale_limit.norm

theorem weight_scale : Tendsto (fun R => (weight (ray R):ℂ)/logScale R) atTop (𝓝 1) := by
  have he : ∀ᶠ R in atTop, ‖(weight (ray R):ℂ)-logScale R‖ ≤ 3+|Real.log 2| := by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
    have hw := weight_log hR
    rw [Real.log_div (by linarith : R≠0) (by norm_num)] at hw
    rw [logScale,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    dsimp [ray]
    have hpos := Real.log_pos (by norm_num : (1:ℝ)<2)
    rw [abs_of_pos hpos]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hw).1],by linarith [(abs_le.mp hw).2]⟩
  have h := (bounded_over_scale he).add (tendsto_const_nhds (x:=(1:ℂ)) (f:=atTop))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
  have hl : logScale R ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith)).ne'
  change ((weight (ray R):ℂ)-logScale R)/logScale R + 1 = _
  field_simp
  ring

theorem amplitude_ray (b : ℝ) : Tendsto (fun R => amplitude (ray R) b) atTop
    (𝓝 (gaussValue 0 b/(2*q 0))) := by
  have h := (amplitude_cont b).continuousAt.tendsto.comp
    (tendsto_nhdsWithin_iff.mp inverse_square_path).1
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
  change _ = mass (1/R^2) b/(2*q (1/R^2))
  rw [mass_formula (by positivity : 0<1/R^2)]
  rfl

def modelError (η c b d : ℝ) : ℂ :=
  mixedOrder η c b d - (amplitude η d * mixedTailWeight η c b +
    amplitude η (-b)*mixedTailWeight η (-c) (-d))

theorem modelError_bounded (c : ℝ) {b d : ℝ} (hb : |b|≤1) (hd : |d|≤1) :
    ∃ C : ℝ, ∀ᶠ R in atTop, ‖modelError (ray R) c b d‖ ≤ C := by
  obtain ⟨B,_,hB⟩ := gaussValue_uniform_bound d
  obtain ⟨D,_,hD⟩ := gaussValue_uniform_bound (-b)
  refine ⟨900+(21*B+441)/2+(21*D+441)/2,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
  let η := ray R
  have hR0 : 0<R := by linarith
  have hη : 0<η := by dsimp [η,ray]; positivity
  have hη1 : η≤1 := by dsimp [η,ray]; rw [div_le_one (by positivity)]; nlinarith
  let M := ∫ x in (-2:ℝ)..2,mixedKernel η c b d x
  let P := ∫ x in Ioi (2:ℝ), mixedKernel η c b d x
  let Q := ∫ x in Ioi (2:ℝ), mixedKernel η (-c) (-d) (-b) x
  let U := amplitude η d * mixedTailWeight η c b
  let V := amplitude η (-b) * mixedTailWeight η (-c) (-d)
  have hE : modelError η c b d = M+(P-U)+(Q-V) := by
    rw [modelError,mixedOrder_split hη c b d 2]
    dsimp only [M,P,Q,U,V]
    ring
  have hp := tail_integral_error (c:=c) hη hη1 hb hd
  have hq := tail_integral_error (c:=-c) hη hη1 (b:=-d) (d:=-b)
    (by simpa only [abs_neg] using hd) (by simpa only [abs_neg] using hb)
  rw [← show η = ray R from rfl,hE]
  calc
    _ ≤ ‖M‖ + ‖P-U‖ + ‖Q-V‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      have hm := middle_bound_fixed hb hd c hη hη1
      have hb' := hB η ⟨hη.le,hη1⟩
      have hd' := hD η ⟨hη.le,hη1⟩
      rw [mass_formula hη d] at hp
      rw [mass_formula hη (-b)] at hq
      change ‖M‖≤900 at hm
      change ‖P-U‖≤_ at hp
      change ‖Q-V‖≤_ at hq
      linarith

theorem single_leading : Tendsto (fun R => mixedOrder (ray R) 1 1 (-1)/logScale R) atTop
    (𝓝 (gaussValue 0 (-1)/(2*q 0))) := by
  obtain ⟨C,hC⟩ := modelError_bounded 1 (b:=1) (d:=(-1)) (by norm_num) (by norm_num)
  have hE := bounded_over_scale hC
  obtain ⟨L,hL⟩ := mixed_linear_limit (c:=(-1)) (b:=1) (a:=2) (by norm_num) (by norm_num)
  have hW : Tendsto (fun R => mixedTailWeight (ray R) (-1) 1) atTop (𝓝 L) := hL.comp inverse_square_path
  have h2 := ((amplitude_ray (-1)).mul hW).mul inv_scale_limit
  have h1 := (amplitude_ray (-1)).mul weight_scale
  have hh := (hE.add h1).add h2
  simp only [zero_add,mul_one,mul_zero,add_zero] at hh
  apply hh.congr
  intro R
  unfold modelError
  rw [same_weight]
  norm_num only [neg_neg]
  ring

theorem symmetric_leading : Tendsto (fun R => orderedChirp (ray R) 1/logScale R) atTop
    (𝓝 (2*(gaussValue 0 1/(2*q 0)))) := by
  obtain ⟨C,hC⟩ := modelError_bounded 1 (b:=1) (d:=1) (by norm_num) (by norm_num)
  have hE := bounded_over_scale hC
  have h1 := (amplitude_ray 1).mul weight_scale
  have hh := (hE.add h1).add h1
  simp only [zero_add,mul_one,← two_mul] at hh
  apply hh.congr
  intro R
  unfold modelError
  rw [same_weight,same_weight]
  have he : amplitude (ray R) (-1)=amplitude (ray R) 1 := by unfold amplitude; rw [mass_neg_linear]
  rw [he]
  change (_-(_+_))/_+_+_ = mixedOrder (ray R) 1 1 1 / logScale R
  ring

theorem single_no_joint :
    ¬ ∃ z : ℂ, Tendsto (fun v => fullOrdered v (alternating 1) ![1,-1,-1])
      (𝓝[positiveDamping] 0) (𝓝 z) := by
  apply not_joint_of_single_resonant_ray inverse_square_path
  rintro ⟨z,hz⟩
  have he := hz.mul inv_scale_limit
  simp only [mul_zero] at he
  apply amplitude_ne_zero (-1)
  apply tendsto_nhds_unique single_leading
  simpa [div_eq_mul_inv,ray] using he

end MO229290
end
end

section
open Set Filter Topology
noncomputable section
namespace MO229290

private theorem logarithm_transfer {F : ℝ → ℂ} {z : ℂ}
    (hF : Tendsto (fun R => F (ray R)/logScale R) atTop (𝓝 z)) :
    Tendsto (fun η : ℝ => F η/(Real.log (1/η):ℂ)) (𝓝[>] 0) (𝓝 (z/2)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
    · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with η hη
      exact Real.sqrt_pos.mpr hη
  have hR : Tendsto (fun η : ℝ => (Real.sqrt η)⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.comp hs
  apply ((hF.comp hR).div_const 2).congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with η hη
  have hp : 0<η := hη
  have he : ray (Real.sqrt η)⁻¹ = η := by simp [ray, Real.sq_sqrt hp.le]
  have hl : Real.log (1/η) = 2*Real.log (Real.sqrt η)⁻¹ := by
    rw [one_div,Real.log_inv,Real.log_inv,Real.log_sqrt hp.le]
    ring
  change F (ray (Real.sqrt η)⁻¹)/logScale (Real.sqrt η)⁻¹/2 = _
  rw [he,hl,logScale,Complex.ofReal_mul]
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  ring



theorem gaussValue_boundary (b : ℝ) (hb : b^2=1) : gaussValue 0 b = fresnelConstant := by
  have hsq : (b:ℂ)^2=1 := by exact_mod_cast hb
  have hq : q 0 = -Complex.I := by simp [q]
  have hp : ((Real.pi:ℂ)/(-Complex.I)) = (Real.pi:ℂ)*Complex.I := by
    simp [div_eq_mul_inv]
  rw [gaussValue,hq,hp,Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero),
    Complex.log_ofReal_mul Real.pi_pos Complex.I_ne_zero,Complex.log_I,hsq]
  have hr : Complex.exp ((Real.log Real.pi:ℂ)/2) = (Real.sqrt Real.pi:ℂ) := by
    rw [← Complex.ofReal_ofNat 2,← Complex.ofReal_div,← Complex.ofReal_exp]
    congr 1
    rw [← Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos),Real.log_sqrt Real.pi_pos.le]
  rw [fresnelConstant,← hr,← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [div_eq_mul_inv,mul_inv,inv_neg,Complex.inv_I]
  ring

theorem single_exact_abel : Tendsto
    (fun η : ℝ => fullOrdered (fun _ => η) (alternating 1) ![1,-1,-1] / (Real.log (1/η):ℂ))
    (𝓝[>] 0) (𝓝 (Complex.I * fresnelConstant / 4)) := by
  simp only [fullOrdered_single_resonance]
  have h := logarithm_transfer (F:=fun η => mixedOrder η 1 1 (-1)) single_leading
  have he : gaussValue 0 (-1)/(2*q 0)/2 = Complex.I*fresnelConstant/4 := by
    rw [gaussValue_boundary (-1) (by norm_num)]
    simp [q,div_eq_mul_inv]
    ring
  rwa [he] at h

theorem symmetric_exact_abel : Tendsto
    (fun η : ℝ => fullOrdered (fun _ => η) (alternating 1) (alternating 1) / (Real.log (1/η):ℂ))
    (𝓝[>] 0) (𝓝 (Complex.I * fresnelConstant / 2)) := by
  simp only [fullOrdered_resonant]
  have h := logarithm_transfer (F:=fun η => orderedChirp η 1) symmetric_leading
  have he : 2*(gaussValue 0 1/(2*q 0))/2 = Complex.I*fresnelConstant/2 := by
    rw [gaussValue_boundary 1 (by norm_num)]
    simp [q,div_eq_mul_inv]
    ring
  rwa [he] at h

end MO229290
end
end

section
open MeasureTheory Filter Set
open scoped Topology FourierTransform SchwartzMap NNReal

namespace MO229290
noncomputable section





theorem abelChamber_closed (n : ℕ) : IsClosed (abelChamber n) := by
  exact isClosed_antitone.preimage (PiLp.continuous_ofLp 2 _)





theorem abelDamping_le_one {n : ℕ} (η : Fin n → ℝ≥0) (x : AbelSpace n) :
    abelDamping η x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (Finset.sum_nonneg (fun i _ ↦ mul_nonneg (η i).property (sq_nonneg _)))

theorem abelDamping_continuous {n : ℕ} (η : Fin n → ℝ≥0) :
    Continuous (abelDamping η) := by
  unfold abelDamping
  fun_prop

theorem abelPhase_continuous {n : ℕ} (a b : Fin n → ℝ) : Continuous (abelPhase a b) := by
  unfold abelPhase
  fun_prop

theorem abelDamping_tendsto {n : ℕ} (x : AbelSpace n) :
    Tendsto (fun η : Fin n → ℝ≥0 ↦ abelDamping η x) (𝓝 0) (𝓝 1) := by
  have hc : Continuous (fun η : Fin n → ℝ≥0 ↦ abelDamping η x) := by
    unfold abelDamping
    fun_prop
  simpa [abelDamping] using (hc.continuousAt (x := 0)).tendsto

/-- Weak Abel convergence tested against any integrable weight. Each damping coordinate
can approach zero independently. The indicator is absorbed into the restricted measure. -/
theorem abel_chamber_test_tendsto {n : ℕ} (a b : Fin n → ℝ)
    {ψ : AbelSpace n → ℂ} (hψ : Integrable ψ) :
    Tendsto (fun η : Fin n → ℝ≥0 ↦ ∫ x in abelChamber n,
      (abelDamping η x : ℂ) * (abelPhase a b x * ψ x))
      (𝓝 0) (𝓝 (∫ x in abelChamber n, abelPhase a b x * ψ x)) := by
  have hi : IntegrableOn ψ (abelChamber n) := hψ.integrableOn
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖ψ x‖)
  · exact Eventually.of_forall fun η ↦
      ((Complex.continuous_ofReal.comp (abelDamping_continuous η)).aestronglyMeasurable.mul
        ((abelPhase_continuous a b).aestronglyMeasurable.mul hi.aestronglyMeasurable))
  · refine Eventually.of_forall (fun η ↦ ae_of_all _ fun x ↦ ?_)
    have hp : ‖abelPhase a b x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hn : 0 ≤ abelDamping η x := (Real.exp_pos _).le
    rw [norm_mul, norm_mul, hp, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    exact mul_le_of_le_one_left (norm_nonneg _) (abelDamping_le_one η x)
  · exact hi.norm
  · refine ae_of_all _ fun x ↦ ?_
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (abelDamping_tendsto x)).mul_const (abelPhase a b x * ψ x)

/-- The Fourier transform of the ordered oscillatory kernel converges distributionally
against every Schwartz test, in mathlib's Fourier normalization. -/
theorem abel_chamber_fourier_schwartz {n : ℕ} (a b : Fin n → ℝ)
    (φ : 𝓢(AbelSpace n, ℂ)) :
    Tendsto (fun η : Fin n → ℝ≥0 ↦ ∫ x in abelChamber n,
      (abelDamping η x : ℂ) * (abelPhase a b x * (𝓕 φ) x))
      (𝓝 0) (𝓝 (∫ x in abelChamber n, abelPhase a b x * (𝓕 φ) x)) :=
  abel_chamber_test_tendsto a b (𝓕 φ).integrable

/-- A kernel bounded by one on the entire ambient space, including the chamber wall. -/
def abelKernel {n : ℕ} (a b : Fin n → ℝ) (η : Fin n → ℝ≥0) : AbelSpace n → ℂ :=
  (abelChamber n).indicator (fun x ↦ (abelDamping η x : ℂ) * abelPhase a b x)

theorem abelKernel_memLp {n : ℕ} (a b : Fin n → ℝ) (η : Fin n → ℝ≥0) :
    MemLp (abelKernel a b η) ⊤ volume := by
  apply memLp_top_of_bound _ 1
  · refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ abelChamber n
    · rw [abelKernel, indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < abelDamping η x from Real.exp_pos _),
        (show ‖abelPhase a b x‖ = 1 from Complex.norm_exp_ofReal_mul_I _), mul_one]
      exact abelDamping_le_one η x
    · simp [abelKernel, hx]
  · exact (((Complex.continuous_ofReal.comp (abelDamping_continuous η)).mul
      (abelPhase_continuous a b)).aestronglyMeasurable.indicator (abelChamber_closed n).measurableSet)

def abelDistribution {n : ℕ} (a b : Fin n → ℝ) (η : Fin n → ℝ≥0) : 𝓢'(AbelSpace n, ℂ) :=
  Lp.toTemperedDistribution ((abelKernel_memLp a b η).toLp (abelKernel a b η))

theorem abelDistribution_apply {n : ℕ} (a b : Fin n → ℝ) (η : Fin n → ℝ≥0)
    (φ : 𝓢(AbelSpace n, ℂ)) :
    abelDistribution a b η φ = ∫ x in abelChamber n,
      (abelDamping η x : ℂ) * (abelPhase a b x * φ x) := by
  rw [abelDistribution, Lp.toTemperedDistribution_apply,
    ← integral_indicator (abelChamber_closed n).measurableSet]
  apply integral_congr_ae
  filter_upwards [(abelKernel_memLp a b η).coeFn_toLp] with x h
  rw [h]
  by_cases hx : x ∈ abelChamber n
  · simp only [abelKernel, indicator_of_mem hx, smul_eq_mul]
    ac_rfl
  · simp [abelKernel, hx]

/-- Actual Fourier transforms of tempered distributions converge in the weak distribution
topology for the full product filter of independent nonnegative damping coordinates. -/
theorem abel_tempered_fourier_tendsto {n : ℕ} (a b : Fin n → ℝ) :
    Tendsto (fun η : Fin n → ℝ≥0 ↦ 𝓕 (abelDistribution a b η)) (𝓝 0)
      (𝓝 (𝓕 (abelDistribution a b 0))) := by
  apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
  intro φ
  simp only [TemperedDistribution.fourier_apply, abelDistribution_apply]
  simpa [abelDamping] using abel_chamber_fourier_schwartz a b φ

end
end MO229290
end

section
open MeasureTheory Filter Set Real
open scoped Topology FourierTransform SchwartzMap NNReal

namespace MO229290
noncomputable section

theorem abelDamping_integrable {n : ℕ} (η : Fin n → ℝ≥0) (hη : ∀ i, 0 < η i) :
    Integrable (abelDamping η) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have h := Integrable.fintype_prod
    (f := fun i (v : ℝ) ↦ Real.exp (-(η i : ℝ) * v ^ 2))
    (fun i ↦ integrable_exp_neg_mul_sq (show 0 < (η i : ℝ) from hη i))
  rw [volume_pi]
  simpa [abelDamping, Function.comp_def, ← Real.exp_sum, neg_mul, Finset.sum_neg_distrib] using h

theorem abelKernel_integrable {n : ℕ} (a b : Fin n → ℝ) (η : Fin n → ℝ≥0)
    (hη : ∀ i, 0 < η i) : Integrable (abelKernel a b η) := by
  apply (abelDamping_integrable η hη).mono (abelKernel_memLp a b η).1
  refine ae_of_all _ fun x ↦ ?_
  by_cases hx : x ∈ abelChamber n
  · simp [abelKernel, hx, Real.norm_eq_abs,
      (show ‖abelPhase a b x‖ = 1 from Complex.norm_exp_ofReal_mul_I _)]
  · simp [abelKernel, hx]

/-- When each regularizer is positive, the Fourier transform of the bounded kernel as
a tempered distribution is represented by its ordinary absolutely convergent Fourier integral. -/
theorem abel_fourier_classical_pair {n : ℕ} (a b : Fin n → ℝ) (η : Fin n → ℝ≥0)
    (hη : ∀ i, 0 < η i) (φ : 𝓢(AbelSpace n, ℂ)) :
    ∫ w, (𝓕 (abelKernel a b η)) w * φ w = 𝓕 (abelDistribution a b η) φ := by
  have hf := abelKernel_integrable a b η hη
  have hswap : ∫ w, (𝓕 (abelKernel a b η)) w * φ w =
      ∫ x, (abelKernel a b η x) * ((𝓕 φ) x) := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ (AbelSpace n)) continuous_fourierChar
      continuous_inner hf φ.integrable
  rw [hswap, TemperedDistribution.fourier_apply, abelDistribution_apply,
    ← integral_indicator (abelChamber_closed n).measurableSet]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  by_cases hx : x ∈ abelChamber n
  · simp [abelKernel, hx, mul_assoc]
  · simp [abelKernel, hx]

/-- Our Fourier variable is minus the original linear coefficient divided by 2π. -/
theorem abel_fourier_original_phase {n : ℕ} (a : Fin n → ℝ) (η : Fin n → ℝ≥0)
    (w : AbelSpace n) :
    (𝓕 (abelKernel a 0 η)) w = ∫ x in abelChamber n, (abelDamping η x : ℂ) *
      abelPhase a (fun i ↦ -2 * π * w i) x := by
  rw [Real.fourier_eq', ← integral_indicator (abelChamber_closed n).measurableSet]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  by_cases hx : x ∈ abelChamber n
  · have he : -2 * π * inner ℝ x w + (∑ i, a i * (x i)^2) =
        ∑ i, (a i * (x i)^2 + (-2 * π * w i) * x i) := by
      rw [Finset.sum_add_distrib, add_comm, PiLp.inner_apply, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp [RCLike.inner_apply, mul_assoc, mul_comm]
    simp only [abelKernel, indicator_of_mem hx, smul_eq_mul, abelPhase,
      Pi.zero_apply, zero_mul, add_zero]
    rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, he]
  · simp [abelKernel, hx]

/-- In the open positive damping cone the classical Fourier integrals themselves converge
against Schwartz tests as the whole vector of regularizers approaches zero. -/
theorem abel_classical_weak_limit {n : ℕ} (a b : Fin n → ℝ) (φ : 𝓢(AbelSpace n, ℂ)) :
    Tendsto (fun η : Fin n → ℝ≥0 ↦ ∫ w, (𝓕 (abelKernel a b η)) w * φ w)
      (𝓝[{η : Fin n → ℝ≥0 | ∀ i, 0 < η i}] 0) (𝓝 (𝓕 (abelDistribution a b 0) φ)) := by
  have h := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp
    (abel_tempered_fourier_tendsto a b) φ
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (abel_fourier_classical_pair a b η hη φ).symm

end
end MO229290
end

section
open MeasureTheory Set Filter
open scoped Topology FourierTransform NNReal

namespace MO229290
noncomputable section

def tripleCoordinates : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

theorem tripleCoordinates_apply (x : Fin 3 → ℝ) : tripleCoordinates x = (x 0, x 1, x 2) := rfl

theorem tripleCoordinates_preserving : MeasurePreserving tripleCoordinates := by
  exact (MeasurePreserving.prod (MeasurePreserving.id volume) (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)

theorem abelChamber_three (x : AbelSpace 3) :
    x ∈ abelChamber 3 ↔ x 1 ≤ x 0 ∧ x 2 ≤ x 1 := by
  change Antitone (fun i ↦ x i) ↔ _
  rw [Fin.antitone_iff_succ_le]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2

private def cut3 (f g h : ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  {q : ℝ × ℝ × ℝ | q.2.1 ≤ q.1 ∧ q.2.2 ≤ q.2.1}.indicator
    (fun q ↦ f q.1 * (g q.2.1 * h q.2.2)) p

private theorem cut3_integrable {f g h : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) (hh : Integrable h) : Integrable (cut3 f g h) := by
  apply (hf.mul_prod (hg.mul_prod hh)).indicator
  exact (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
    (measurableSet_le (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd))

private theorem cut3_slice_integrable (f g h : ℝ → ℂ) (hg : Integrable g) (hh : Integrable h)
    (x : ℝ) : Integrable (fun p : ℝ × ℝ ↦ cut3 f g h (x,p)) := by
  apply ((hg.mul_prod hh).const_mul (f x)).indicator
  exact (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd measurable_fst)

theorem abelChamber_three_eq_ordered (f g h : ℝ → ℂ) (hf : Integrable f)
    (hg : Integrable g) (hh : Integrable h) :
    (∫ x in abelChamber 3, f (x 0) * (g (x 1) * h (x 2))) = orderedProduct f g h := by
  rw [← integral_indicator (abelChamber_closed 3).measurableSet,
    ← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  calc
    _ = ∫ u : Fin 3 → ℝ, cut3 f g h (tripleCoordinates u) := by
      apply integral_congr_ae
      refine ae_of_all _ fun u ↦ ?_
      change (abelChamber 3).indicator _ (WithLp.toLp 2 u) =
        {q : ℝ × ℝ × ℝ | q.2.1 ≤ q.1 ∧ q.2.2 ≤ q.2.1}.indicator _ (tripleCoordinates u)
      by_cases hs : u 1 ≤ u 0 ∧ u 2 ≤ u 1
      · rw [Set.indicator_of_mem ((abelChamber_three (WithLp.toLp 2 u)).mpr hs),
            Set.indicator_of_mem (s := {q : ℝ × ℝ × ℝ | q.2.1 ≤ q.1 ∧ q.2.2 ≤ q.2.1})
              (a := tripleCoordinates u) hs]
        rfl
      · rw [Set.indicator_of_notMem (fun hx ↦ hs ((abelChamber_three _).mp hx)),
            Set.indicator_of_notMem (s := {q : ℝ × ℝ × ℝ | q.2.1 ≤ q.1 ∧ q.2.2 ≤ q.2.1})
              (a := tripleCoordinates u) hs]
    _ = ∫ p : ℝ × ℝ × ℝ, cut3 f g h p :=
      tripleCoordinates_preserving.integral_comp tripleCoordinates.measurableEmbedding _
    _ = orderedProduct f g h := by
      rw [Measure.volume_eq_prod, integral_prod _ (cut3_integrable hf hg hh), orderedProduct]
      apply integral_congr_ae
      refine ae_of_all _ fun x ↦ ?_
      dsimp only
      rw [Measure.volume_eq_prod, integral_prod _ (cut3_slice_integrable f g h hg hh x), ← integral_indicator measurableSet_Iic]
      apply integral_congr_ae
      refine ae_of_all _ fun y ↦ ?_
      dsimp only
      by_cases hy : y ≤ x
      · rw [Set.indicator_of_mem (show y ∈ Iic x from hy), ← integral_indicator measurableSet_Iic]
        apply integral_congr_ae
        refine ae_of_all _ fun z ↦ ?_
        by_cases hz : z ≤ y <;> simp [cut3, hy, hz, mul_assoc]
      · simp [cut3, hy]

theorem abelChamber_eq_fullOrdered (a b : Fin 3 → ℝ) (η : Fin 3 → ℝ≥0)
    (hη : ∀ i, 0 < η i) :
    (∫ x in abelChamber 3, (abelDamping η x : ℂ) * abelPhase a b x) =
      fullOrdered (fun i ↦ (η i : ℝ)) a b := by
  rw [fullOrdered, ← abelChamber_three_eq_ordered _ _ _
    (dampedPhase_integrable (show 0 < (η 0 : ℝ) from hη 0) _ _)
    (dampedPhase_integrable (show 0 < (η 1 : ℝ) from hη 1) _ _)
    (dampedPhase_integrable (show 0 < (η 2 : ℝ) from hη 2) _ _)]
  apply setIntegral_congr_fun (abelChamber_closed 3).measurableSet
  intro x _
  simp only [abelDamping, abelPhase, dampedPhase, Fin.sum_univ_three, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

end
end MO229290
end

section
open Filter Set Topology
open scoped NNReal
namespace MO229290

theorem positive_damping_tendsto_iff_nnreal {F : (Fin 3 → ℝ) → ℂ} {L : ℂ} :
    Tendsto F (𝓝[positiveDamping] 0) (𝓝 L) ↔
    Tendsto (fun v : Fin 3 → ℝ≥0 ↦ F (fun i ↦ v i))
      (𝓝[{v : Fin 3 → ℝ≥0 | ∀ i, 0 < v i}] 0) (𝓝 L) := by
  let A : Set (Fin 3 → ℝ≥0) := {v | ∀ i, 0 < v i}
  have hinc : Tendsto (fun v : Fin 3 → ℝ≥0 ↦ fun i ↦ (v i : ℝ))
      (𝓝[A] 0) (𝓝[positiveDamping] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply Tendsto.mono_left _ nhdsWithin_le_nhds
      apply tendsto_pi_nhds.mpr
      intro i
      exact (NNReal.continuous_coe.comp (continuous_apply i)).tendsto 0
    · exact self_mem_nhdsWithin
  have hret : Tendsto (fun v : Fin 3 → ℝ ↦ fun i ↦ (v i).toNNReal)
      (𝓝[positiveDamping] 0) (𝓝[A] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply Tendsto.mono_left _ nhdsWithin_le_nhds
      apply tendsto_pi_nhds.mpr
      intro i
      simpa [Function.comp_def] using (continuous_real_toNNReal.comp (continuous_apply i)).continuousAt
        (x := (0 : Fin 3 → ℝ)) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact fun i ↦ Real.toNNReal_pos.mpr (hv i)
  constructor
  · intro h
    exact h.comp hinc
  · intro h
    apply (h.comp hret).congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    apply congrArg F
    exact funext fun i ↦ Real.coe_toNNReal _ (hv i).le
end MO229290
end

section
open MeasureTheory Set
noncomputable section
namespace MO229290

/-- Tail degrees include the Jacobian from each successive integration. -/
def simplexDegree : List ℕ → ℕ
  | [] => 0
  | m::ms => m+simplexDegree ms+1

def simplexDen : List ℕ → ℕ
  | [] => 1
  | m::ms => simplexDegree (m::ms)*simplexDen ms

def orderedMoment : List ℕ → ℝ → ℝ
  | [],_ => 1
  | m::ms,t => ∫ s in 0..t, s^m * orderedMoment ms s

theorem simplexDen_pos (ms : List ℕ) : 0 < simplexDen ms := by
  induction ms with
  | nil => norm_num [simplexDen]
  | cons m ms ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- The exact monomial integral on each ordered simplex in a unit bin, in arbitrary dimension. -/
theorem orderedMoment_formula (ms : List ℕ) (t : ℝ) :
    orderedMoment ms t = t^(simplexDegree ms)/(simplexDen ms:ℝ) := by
  induction ms generalizing t with
  | nil => simp [orderedMoment,simplexDegree,simplexDen]
  | cons m ms ih =>
    simp only [orderedMoment,ih,mul_div_assoc',← pow_add]
    rw [intervalIntegral.integral_div,integral_pow]
    simp [simplexDegree,simplexDen,div_div,mul_comm,add_assoc]

theorem unit_orderedMoment (ms : List ℕ) : orderedMoment ms 1 = 1/(simplexDen ms:ℝ) := by
  simp [orderedMoment_formula]

end MO229290
end
end

section
open MeasureTheory Filter Set Real
open scoped Topology FourierTransform SchwartzMap NNReal
noncomputable section
namespace MO229290



theorem analyticEvaluation_holds : analyticEvaluation := by
  refine ⟨fun a b ha _ ↦ fullOrdered_classification a b (ha 0) (ha 2),
    single_exact_abel, symmetric_exact_abel, ?_⟩
  intro n a φ
  simp_rw [← abel_fourier_original_phase]
  simpa only [TemperedDistribution.fourier_apply, abelDistribution_apply,
    abelDamping, Pi.zero_apply, NNReal.coe_zero, zero_mul, Finset.sum_const_zero,
    neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] using abel_classical_weak_limit a 0 φ

end MO229290
end
end

section
open MeasureTheory Set Filter Topology
namespace MO229290.GeneralTail
open Nonresonance
noncomputable section

def expRay (v : ℝ) := Real.exp (-v^2)/v
def subRay (v : ℝ) := (Real.exp (-v^2)-1)/v
def mellinConstant : ℝ := (∫x in (0:ℝ)..1,subRay x)+(∫x in Ioi (1:ℝ),expRay x)

private theorem subRay_bound (v : ℝ) : |subRay v|≤|v| := by
  by_cases hv : v=0
  · simp [hv,subRay]
  have hle := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg v))
  have hlo := Real.add_one_le_exp (-v^2)
  rw [subRay,abs_div,abs_of_nonpos (sub_nonpos.mpr hle),div_le_iff₀ (abs_pos.mpr hv),
    ← pow_two (|v|),sq_abs]
  linarith

private theorem subRay_cont : Continuous subRay := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x=0
  · subst x
    rw [ContinuousAt,show subRay 0=0 by simp [subRay],tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) subRay_bound (by simpa using (continuous_abs.tendsto (0:ℝ)))
  · unfold subRay
    fun_prop (disch := assumption)

private theorem expRay_int {T : ℝ} (ht : 0<T) : IntegrableOn expRay (Ioi T) := by
  have hg := ((integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)).div_const T).integrableOn (s:=Ioi T)
  apply hg.mono' (by unfold expRay; fun_prop : Measurable expRay).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have hxe : T<x := hx
  rw [expRay,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Real.exp_pos _).le (ht.trans hxe).le)]
  simpa using div_le_div_of_nonneg_left (Real.exp_pos (-(x^2))).le ht hxe.le

private theorem expRay_split {v : ℝ} (hv : 0<v) :
    (∫x in Ioi v,expRay x)+Real.log v =
      (∫x in v..1,subRay x)+(∫x in Ioi (1:ℝ),expRay x) := by
  have he := intervalIntegral.integral_interval_add_Ioi (expRay_int hv) (expRay_int (by norm_num : (0:ℝ)<1))
  have hi : IntervalIntegrable (fun x : ℝ ↦ 1/x) volume v 1 :=
    (continuousOn_const.div continuousOn_id fun x hx ↦ ne_of_gt ((lt_min hv zero_lt_one).trans_le hx.1)).intervalIntegrable
  have hsum : (fun x : ℝ ↦ subRay x+1/x)=expRay := by
    funext x
    unfold subRay expRay
    ring
  rw [← hsum,intervalIntegral.integral_add (subRay_cont.intervalIntegrable ..) hi,
    integral_one_div_of_pos hv zero_lt_one,Real.log_div one_ne_zero hv.ne',Real.log_one] at he
  rw [hsum] at he
  linarith

theorem resonant_finite_part {T : ℝ} (ht : 0<T) :
    Tendsto (fun s : ℝ ↦ (∫x in Ioi T,Real.exp (-s*x^2)/x) + Real.log s/2)
      (𝓝[>] 0) (𝓝 (mellinConstant-Real.log T)) := by
  have hs : Tendsto (fun s : ℝ ↦ Real.sqrt s*T) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto.mul_const T
  have hprim : Continuous (fun b : ℝ ↦ ∫x in (1:ℝ)..b, subRay x) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ subRay_cont.intervalIntegrable ..) 1
  have hp := (hprim.continuousAt.tendsto.comp hs).neg
  have hh := (hp.add_const (∫x in Ioi (1:ℝ),expRay x)).sub_const (Real.log T)
  rw [← intervalIntegral.integral_symm] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have hpos : 0<s := hs'
  have hv := Real.sqrt_pos.mpr hpos
  have hscaled : (∫x in Ioi T,Real.exp (-s*x^2)/x) = ∫x in Ioi (Real.sqrt s*T),expRay x := by
    rw [← integral_comp_mul_left_Ioi' expRay T hv,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold expRay
    rw [mul_pow,Real.sq_sqrt hpos.le]
    rw [show -s*x^2 = -(s*x^2) by ring]
    field_simp [hv.ne']
  have hlocal := expRay_split (mul_pos hv ht)
  rw [Real.log_mul hv.ne' ht.ne',Real.log_sqrt hpos.le] at hlocal
  change -(∫ x in (1:ℝ)..Real.sqrt s*T,subRay x)+_ -_ = _
  rw [← intervalIntegral.integral_symm,hscaled]
  linarith

theorem amplitude_finite_part {T : ℝ} (ht : 0<T) :
    Tendsto (fun s : ℝ ↦ (∫x in Ioi T, Nonresonance.amplitude s 0 0 x)+(Real.log s/2:ℝ))
      (𝓝[>] 0) (𝓝 ((mellinConstant-Real.log T:ℝ):ℂ)) := by
  have he (s x : ℝ) : Nonresonance.amplitude s 0 0 x = ((Real.exp (-s*x^2)/x : ℝ):ℂ) := by
    simp [Nonresonance.amplitude,wave]
  simp_rw [he]
  simpa only [Function.comp_def,integral_complex_ofReal,Complex.ofReal_add] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp (resonant_finite_part ht)

end
end MO229290.GeneralTail
end

section
open Set Filter MeasureTheory Topology
namespace MO229290.GeneralTail
open Nonresonance
noncomputable section

/-- The logarithmic counterterm subtracted from the damped integral. -/
def counterTerm (s₁ s₂ A B C D : ℝ) (J : ℂ) : ℂ :=
  if A+C=0 ∧ B+D=0 then (J/coef s₁ A)*(-(Real.log (s₁+s₂))/2:ℝ) else 0

theorem ray_finite_part {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (s₁ s₂ s₃ : ι → ℝ) (J : ι → ℂ) (j : ℂ)
    (h1 : Tendsto s₁ l (𝓝[>] 0)) (h2 : Tendsto s₂ l (𝓝[>] 0))
    (h3 : Tendsto s₃ l (𝓝[>] 0)) (hJ : Tendsto J l (𝓝 j))
    (A B C D E G T : ℝ) (ha : A≠0) (he : E≠0)
    (hA : start A B≤T) (hE : start E G≤T) :
    ∃ z : ℂ, Tendsto (fun i ↦ (∫ x in Ioi T,raw (s₁ i) (s₂ i) (s₃ i) A B C D E G (J i) x) -
      counterTerm (s₁ i) (s₂ i) A B C D (J i)) l (𝓝 z) := by
  by_cases hn : A+C=0 ∧ B+D=0
  · have hT : 1≤T := (le_max_left ..).trans hA
    have hrem := joint_ray_limit s₁ s₂ s₃ J j h1 h2 h3 hJ A B C D E G T ha he hA hE
    have hh₁ := tendsto_nhds_of_tendsto_nhdsWithin h1
    have hh₂ := tendsto_nhds_of_tendsto_nhdsWithin h2
    have hsum : Tendsto (fun i ↦ s₁ i+s₂ i) l (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using hh₁.add hh₂,?_⟩
      filter_upwards [small_eventually h1,small_eventually h2] with i hi hj using add_pos hi.1 hj.1
    have hcoef := hJ.div (((show Continuous (fun s ↦ coef s A) by unfold coef; fun_prop).continuousAt.tendsto).comp
      hh₁) (norm_pos_iff.mp ((abs_pos.mpr ha).trans_le (coef_pos ha)))
    have hfinite := hrem.add (hcoef.mul ((amplitude_finite_part (T:=T) (by linarith)).comp hsum))
    refine ⟨_,hfinite.congr' ?_⟩
    filter_upwards [small_eventually h1,small_eventually h2,small_eventually h3] with i hi hj hk
    change _+(J i/coef (s₁ i) A)*((∫x in Ioi T,Nonresonance.amplitude (s₁ i+s₂ i) 0 0 x)+_) = _
    rw [counterTerm,if_pos hn,ray_split (J i) hi.1 hi.2 hj.1 hk.1 hk.2 ha he hA hE,hn.1,hn.2]
    push_cast
    ring
  · obtain ⟨z,hz⟩ := regular_ray s₁ s₂ s₃ J j h1 h2 h3 hJ A B C D E G T ha he hA hE (not_and_or.mp hn)
    exact ⟨z,by simpa only [counterTerm,if_neg hn,sub_zero] using hz⟩

end
end MO229290.GeneralTail
end

section
open Filter MeasureTheory Set Topology
open MO229290.GeneralTail
noncomputable section
namespace MO229290

def logarithmicCounterterm (η a b : Fin 3 → ℝ) : ℂ :=
  counterTerm (η 0) (η 1) (a 0) (b 0) (a 1) (b 1) (Jvalue (η 2) (a 2) (b 2)) +
  counterTerm (η 2) (η 1) (a 2) (-b 2) (a 1) (-b 1) (Jvalue (η 0) (a 0) (-b 0))

/-- The renormalized original three-dimensional integral has a joint finite Abel limit,
including single and double resonance and unrestricted relative damping speeds. -/
theorem fullOrdered_joint_finite_part (a b : Fin 3 → ℝ) (ha : a 0≠0) (he : a 2≠0) :
    ∃ z : ℂ, Tendsto (fun η ↦ fullOrdered η a b-logarithmicCounterterm η a b)
      jointDamping (𝓝 z) := by
  let R := radialCut a b
  have hA : start (a 0) (b 0)≤R := le_max_left ..
  have hE : start (a 2) (b 2)≤R := le_max_right ..
  have hAn := (start_neg_linear (a 0) (b 0)).le.trans hA
  have hEn := (start_neg_linear (a 2) (b 2)).le.trans hE
  have hj (i : Fin 3) (v : ℝ) (hi : a i≠0) :
      Tendsto (fun η : Fin 3 → ℝ ↦ Jvalue (η i) (a i) v) jointDamping (𝓝 (Jvalue 0 (a i) v)) :=
    (Jvalue_cont _ _ hi).continuousAt.tendsto.comp ((joint_coord i).mono_right nhdsWithin_le_nhds)
  obtain ⟨u,hu⟩ := compact_limit _ _ _ _ _ (joint_coord 0) (joint_coord 1) (joint_coord 2)
    (hj 2 (b 2) he) _ _ (a 1) (b 1) _ _ R ha he hA hE
  obtain ⟨v,hv⟩ := ray_finite_part _ _ _ _ _ (joint_coord 0) (joint_coord 1) (joint_coord 2)
    (hj 2 (b 2) he) _ _ (a 1) (b 1) _ _ R ha he hA hE
  obtain ⟨w,hw⟩ := ray_finite_part _ _ _ _ _ (joint_coord 2) (joint_coord 1) (joint_coord 0)
    (hj 0 (-b 0) ha) _ _ (a 1) (-b 1) _ _ R he ha hEn hAn
  refine ⟨_,((hu.add hv).add hw).congr' ?_⟩
  filter_upwards [show ∀ᶠ η in jointDamping, η∈positiveDamping from self_mem_nhdsWithin] with η hη
  rw [fullOrdered_split η a b hη R]
  simp only [posIntegrand,negIntegrand,logarithmicCounterterm]
  ring

end MO229290
end
end

section
open MeasureTheory Set Filter Topology
namespace MO229290.GeneralTail
noncomputable section

private def logDens (x : ℝ) := Real.log x*Real.exp (-x)
private def eKernel (x : ℝ) := Real.exp (-x)/x

private theorem gamma_log_value :
    (∫x in Ioi (0:ℝ),logDens x) = -Real.eulerMascheroniConstant := by
  have he : Complex.Gamma =ᶠ[𝓝 (1:ℂ)] Complex.GammaIntegral := by
    have hopen : IsOpen {s : ℂ | 0<s.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
    filter_upwards [hopen.mem_nhds (by norm_num : (1:ℂ)∈{s : ℂ | 0<s.re})] with s hs
    exact Complex.Gamma_eq_integral hs
  have hh := (Complex.hasDerivAt_GammaIntegral (s:=1) (by norm_num)).congr_of_eventuallyEq he
  have hd := hh.unique Complex.hasDerivAt_Gamma_one
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [logDens] using hd

private theorem gamma_log_int : IntegrableOn logDens (Ioi (0:ℝ)) := by
  apply Integrable.of_integral_ne_zero
  rw [gamma_log_value]
  linarith [Real.one_half_lt_eulerMascheroniConstant]

private theorem eKernel_int {s : ℝ} (hs : 0<s) : IntegrableOn eKernel (Ioi s) := by
  apply ((integrableOn_exp_neg_Ioi s).div_const s).mono' (by unfold eKernel; fun_prop : Measurable eKernel).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have hxe : s<x := hx
  rw [eKernel,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Real.exp_pos _).le (hs.trans hxe).le)]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hs hxe.le

private theorem logDens_atTop : Tendsto logDens atTop (𝓝 0) := by
  apply squeeze_zero' (g:=fun x : ℝ ↦ x*Real.exp (-x))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact mul_nonneg (Real.log_nonneg hx) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (show 0<x by linarith)] :
      Real.log x≤x) (Real.exp_pos _).le
  · simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1

private theorem kernel_ibp {s : ℝ} (hs : 0<s) :
    (∫x in Ioi s,eKernel x) + Real.log s =
      (∫x in Ioi s,logDens x) + (1-Real.exp (-s))*Real.log s := by
  have hd (x : ℝ) (hx : x∈Ici s) : HasDerivAt logDens (eKernel x-logDens x) x := by
    have hxe := hs.trans_le (show s≤x from hx)
    have h := (Real.hasDerivAt_log hxe.ne').mul ((hasDerivAt_id x).neg.exp)
    rw [show eKernel x-logDens x =
        x⁻¹*Real.exp ((-id) x)+Real.log x*(Real.exp ((-id) x)*(-1)) by
      unfold eKernel logDens
      dsimp
      ring]
    exact h
  have hi := eKernel_int hs
  have hg := gamma_log_int.mono_set (Ioi_subset_Ioi hs.le)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hi.sub hg) logDens_atTop
  rw [integral_sub hi hg,zero_sub] at h
  unfold logDens at h ⊢
  linarith only [h]

private theorem logDens_tail_limit :
    Tendsto (fun s ↦ ∫x in Ioi s,logDens x) (𝓝[>] (0:ℝ)) (𝓝 (-Real.eulerMascheroniConstant)) := by
  let H := (Ioi (0:ℝ)).indicator logDens
  have hi : Integrable H := gamma_log_int.integrable_indicator measurableSet_Ioi
  have hp : Continuous (fun s : ℝ ↦ ∫x in (0:ℝ)..s,H x) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hi.intervalIntegrable) 0
  have ht := (hp.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto
  simp only [intervalIntegral.integral_same] at ht
  have hz := ht.const_sub (-Real.eulerMascheroniConstant)
  rw [sub_zero] at hz
  apply hz.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have hs : 0<s := hs'
  have he := intervalIntegral.integral_interval_add_Ioi (f:=H)
    (a:=(0:ℝ)) (b:=s) hi.integrableOn hi.integrableOn
  have hsimp {r : ℝ} (hr : 0≤r) : (∫x in Ioi r,H x)=∫x in Ioi r,logDens x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp [H,hr.trans_lt (show r<x from hx)]
  rw [hsimp hs.le,hsimp le_rfl,gamma_log_value] at he
  linarith

private theorem small_log_error :
    Tendsto (fun s : ℝ ↦ (1-Real.exp (-s))*Real.log s) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_mul_log.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto.norm
  simp only [zero_mul,norm_zero] at h
  apply squeeze_zero_norm' (a:=fun s : ℝ ↦ ‖s*Real.log s‖) _ h
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have hs : 0<s := hs'
  have he : Real.exp (-s)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr he),abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-s)]) (abs_nonneg _)

private theorem integral_sq_subst {s : ℝ} (hs : 0<s) :
    2*(∫x in Ioi (1:ℝ), Real.exp (-s*x^2)/x) = ∫x in Ioi s,eKernel x := by
  let H := fun y : ℝ ↦ Real.exp (-s*y)/y
  have hp := integral_comp_rpow_Ioi_of_pos' (g:=H) (p:=2) (c:=1) (by norm_num) (by norm_num)
  norm_num only [Real.one_rpow,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,Real.rpow_two,smul_eq_mul] at hp
  calc
    _ = ∫x in Ioi (1:ℝ), (2*x)*H (x^2) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxp : x≠0 := ne_of_gt (by linarith [show (1:ℝ)<x from hx])
      dsimp [H]
      field_simp [hxp]
    _ = ∫y in Ioi (1:ℝ), H y := hp
    _ = ∫x in Ioi s,eKernel x := by
      have h := integral_comp_mul_left_Ioi' eKernel (1:ℝ) hs
      rw [mul_one,smul_eq_mul,← integral_const_mul] at h
      rw [← h]
      apply integral_congr_ae
      filter_upwards with x
      unfold H eKernel
      rw [show -s*x= -(s*x) by ring]
      field_simp [hs.ne']

theorem mellinConstant_eq : mellinConstant = -Real.eulerMascheroniConstant/2 := by
  have h1 := (resonant_finite_part (T:=1) zero_lt_one).const_mul 2
  simp only [Real.log_one,sub_zero] at h1
  have h2 := logDens_tail_limit.add small_log_error
  rw [add_zero] at h2
  have he : 2*mellinConstant = -Real.eulerMascheroniConstant := by
    apply tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs'
    have hs : 0<s := hs'
    change (∫x in Ioi s,logDens x) + (1-Real.exp (-s))*Real.log s=_
    rw [← kernel_ibp hs,← integral_sq_subst hs]
    ring
  linarith

end
end MO229290.GeneralTail
end

theorem OMA.solution : type_of% @OMA.S_mo_229290.main := MO229290.analyticEvaluation_holds

import OMAStatements.S_mo_323797
import Mathlib

/-!
# No uniform Mercer eigenfunction bound for two analytic kernels

Source: Henry, MathOverflow question 323797
https://mathoverflow.net/questions/323797

Formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- Basis
section
open Set MeasureTheory
noncomputable section
namespace MO323797

def moment (f g : ℝ → ℝ) : ℝ := ∫ x in Icc (-1:ℝ) 1, f x * g x

def coeff (e : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (j : ℕ) := moment f (e j)

def feature (h : ℝ → ℝ) (l : ℕ) (x : ℝ) := h x * x^l

structure Basis (e : ℕ → ℝ → ℝ) (μ w : ℕ → ℝ) (h : ℝ → ℝ) : Prop where
  cont : ∀ j, Continuous (e j)
  orth : ∀ i j, moment (e i) (e j) = if i = j then 1 else 0
  parseval : ∀ f g : ℝ → ℝ, Continuous f → Continuous g →
    HasSum (fun j => coeff e f j * coeff e g j) (moment f g)
  decreasing : Antitone μ
  nonneg : ∀ j, 0 ≤ μ j
  weight : ∀ l, 0 < w l
  summable : Summable w
  hcont : Continuous h
  bounded : ∀ x ∈ Icc (-1:ℝ) 1, |h x| ≤ 1
  energy : ∀ n : ℕ, ∀ c : Fin n → ℝ,
    HasSum (fun l => w l * (∑ j : Fin n, c j * moment (e j.val) (feature h l))^2)
      (∑ j : Fin n, μ j.val * (c j)^2)

end MO323797
end
end

-- Energy
section
open Set MeasureTheory
noncomputable section
namespace MO323797

private theorem feature_bound_energy {h : ℝ → ℝ}
    (hb : ∀ x ∈ Icc (-1:ℝ) 1, |h x| ≤ 1) (l : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |feature h l x| ≤ 1 := by
  rw [feature,abs_mul,abs_pow]
  exact mul_le_one₀ (hb x hx) (by positivity) (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx))

private theorem feature_integrate {h f g : ℝ → ℝ} {b : ℕ → ℝ}
    (hh : Continuous h) (hb : ∀ x ∈ Icc (-1:ℝ) 1, |h x| ≤ 1)
    (hc : Continuous f) (hs : Summable fun l => |b l|)
    (he : ∀ x ∈ Icc (-1:ℝ) 1, HasSum (fun l => b l * feature h l x) (g x)) :
    HasSum (fun l => b l * moment f (feature h l)) (∫ x in Icc (-1:ℝ) 1, g x * f x) := by
  let ν := volume.restrict (Icc (-1:ℝ) 1)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  let F := fun (l : ℕ) (x : ℝ) => b l * (f x * feature h l x)
  have hi (l) : Integrable (F l) ν := by
    have hf : Continuous (F l) := by unfold F feature; fun_prop
    exact hf.continuousOn.integrableOn_Icc
  have hn : Summable (fun l => ∫ x, ‖F l x‖ ∂ν) := by
    apply ((hs.mul_right C).mul_right (ν.real univ)).of_nonneg_of_le
    · intro l
      exact integral_nonneg (fun x => norm_nonneg _)
    · intro l
      apply le_trans (le_abs_self _)
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le_const
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [norm_norm]
      simp only [F,Real.norm_eq_abs,abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (mul_le_of_le_one_right (abs_nonneg _) (feature_bound_energy hb l hx)).trans (hC x hx)
  have eq : (∫ x in Icc (-1:ℝ) 1, g x * f x) = ∫ x, ∑' l, F l x ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simpa only [F,mul_assoc,mul_left_comm,mul_comm] using ((he x hx).mul_right (f x)).tsum_eq.symm
  rw [eq]
  simpa only [F,integral_const_mul,moment,ν] using hasSum_integral_of_summable_integral_norm hi hn

private theorem energy_finite {e : ℕ → ℝ → ℝ} {μ w : ℕ → ℝ} {h : ℝ → ℝ}
    (H : ∀ i j, HasSum (fun l => w l * moment (e i) (feature h l) * moment (e j) (feature h l))
      (if i=j then μ j else 0)) (n : ℕ) (c : Fin n → ℝ) :
    HasSum (fun l => w l * (∑ j : Fin n, c j * moment (e j.val) (feature h l))^2)
      (∑ j : Fin n, μ j.val * (c j)^2) := by
  have hs := hasSum_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    hasSum_sum (s := Finset.univ) (fun (j : Fin n) _ =>
      (H i.val j.val).mul_left (c i * c j)))
  convert hs using 1 <;> try rfl
  · funext l
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [Fin.val_inj,mul_ite,sq,mul_comm]

theorem energy_of_integral {e : ℕ → ℝ → ℝ} {μ w : ℕ → ℝ} {h : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hc : ∀ j, Continuous (e j))
    (ho : ∀ i j, moment (e i) (e j) = if i=j then 1 else 0)
    (hw : ∀ l, 0 < w l) (hs : Summable w) (hh : Continuous h)
    (hb : ∀ x ∈ Icc (-1:ℝ) 1, |h x| ≤ 1)
    (hex : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1,
      HasSum (fun l => w l * feature h l x * feature h l y) (K x y))
    (heig : ∀ j x, x ∈ Icc (-1:ℝ) 1 → (∫ y in Icc (-1:ℝ) 1, K x y * e j y) = μ j * e j x) :
    ∀ n : ℕ, ∀ c : Fin n → ℝ,
      HasSum (fun l => w l * (∑ j : Fin n, c j * moment (e j.val) (feature h l))^2)
        (∑ j : Fin n, μ j.val * (c j)^2) := by
  apply energy_finite
  intro i j
  have inner (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      HasSum (fun l => w l * moment (e j) (feature h l) * feature h l x) (μ j * e j x) := by
    rw [← heig j x hx]
    have hs' : Summable (fun l => |w l * feature h l x|) := by
      apply hs.of_nonneg_of_le (fun l => abs_nonneg _)
      intro l
      rw [abs_mul,abs_of_pos (hw l)]
      exact mul_le_of_le_one_right (hw l).le (feature_bound_energy hb l hx)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using feature_integrate hh hb (hc j) hs' (hex x hx)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn (hc j).continuousOn
  have hs' : Summable (fun l => |w l * moment (e j) (feature h l)|) := by
    apply (hs.mul_right (C * (volume.restrict (Icc (-1:ℝ) 1)).real univ)).of_nonneg_of_le (fun l => abs_nonneg _)
    intro l
    rw [abs_mul,abs_of_pos (hw l)]
    apply mul_le_mul_of_nonneg_left _ (hw l).le
    rw [← Real.norm_eq_abs,moment]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (feature_bound_energy hb l hx)).trans (hC x hx)
  have he := feature_integrate hh hb (hc i) hs' inner
  have eq : (∫ x in Icc (-1:ℝ) 1, μ j * e j x * e i x) = if i=j then μ j else 0 := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, ← moment, ho]
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji,Ne.symm hji]
  rw [eq] at he
  simpa only [mul_assoc,mul_left_comm,mul_comm] using he

end MO323797
end
end

-- Peak
section
open MeasureTheory Set Finset
noncomputable section
namespace MO323797

/-- A polynomial expression with a degree budget and a bound on the
sum of absolute coefficients, allowing unreduced expressions. -/
inductive Budget : (ℝ → ℝ) → ℕ → ℝ → Prop
  | one : Budget (fun _ => 1) 0 1
  | var : Budget id 1 1
  | add {p q d a b} : Budget p d a → Budget q d b →
      Budget (fun x => p x + q x) d (a+b)
  | mul {p q d e a b} : Budget p d a → Budget q e b →
      Budget (fun x => p x * q x) (d+e) (a*b)
  | scale {p d a} (c : ℝ) : Budget p d a → Budget (fun x => c * p x) d (|c| * a)
  | weaken {p d e a b} : Budget p d a → d ≤ e → a ≤ b → Budget p e b

theorem Budget.cont {p d a} (hp : Budget p d a) : Continuous p := by
  induction hp with
  | one => exact continuous_const
  | var => exact continuous_id
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | scale _ _ h => exact continuous_const.mul h
  | weaken _ _ _ h => exact h

theorem Budget.nonneg {p d a} (hp : Budget p d a) : 0 ≤ a := by
  induction hp with
  | one | var => norm_num
  | add _ _ h k => exact add_nonneg h k
  | mul _ _ h k => exact mul_nonneg h k
  | scale _ _ h => exact mul_nonneg (abs_nonneg _) h
  | weaken _ _ k h => exact h.trans k

def osc : ℕ → ℝ → ℝ
  | 0 => id
  | k+1 => fun x => 2 * (osc k x * osc k x) + (-1)*1

def peak : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k+1 => fun x => peak k x * ((1/2)*(1+osc k x))

theorem osc_budget (k : ℕ) : Budget (osc k) (2^k) ((4:ℝ)^(2^k)/3) := by
  induction k with
  | zero =>
    simpa [osc] using Budget.var.weaken (le_refl _) (show (1:ℝ) ≤ 4^((2:ℕ)^0)/3 by norm_num)
  | succ k ih =>
    have h := Budget.add ((ih.mul ih).scale 2)
      ((Budget.one.scale (-1)).weaken (Nat.zero_le _) (le_refl _))
    refine h.weaken (by rw [pow_succ]; omega) ?_
    have h4 : (4:ℝ) ≤ 4^((2:ℕ)^k) :=
      le_self_pow₀ (by norm_num) (by positivity)
    rw [pow_succ, pow_mul]
    norm_num
    nlinarith

theorem peak_budget (k : ℕ) : Budget (peak k) (2^k) ((4:ℝ)^(2^k)) := by
  induction k with
  | zero => exact Budget.one.weaken (by norm_num) (by norm_num)
  | succ k ih =>
    have h := ih.mul (((Budget.one.weaken (Nat.zero_le _) (le_refl _)).add
      (osc_budget k)).scale (1/2))
    refine h.weaken (by rw [pow_succ]; omega) ?_
    have h4 : (4:ℝ) ≤ 4^((2:ℕ)^k) :=
      le_self_pow₀ (by norm_num) (by positivity)
    rw [pow_succ, pow_mul]
    norm_num
    nlinarith

theorem peak_one (k : ℕ) : peak k 1 = 1 := by
  have h : ∀ j, osc j 1 = 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => norm_num [osc, ih]
  induction k with
  | zero => rfl
  | succ k ih => norm_num [peak, ih, h]

theorem peak_bounds (k : ℕ) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    osc k x ∈ Icc (-1:ℝ) 1 ∧ peak k x ∈ Icc (0:ℝ) 1 ∧
    (1-x)*peak k x*((2:ℝ)^k)^2 = 1-osc k x := by
  induction k with
  | zero => exact ⟨hx, ⟨by norm_num [peak], le_rfl⟩, by simp [peak, osc]⟩
  | succ k ih =>
    obtain ⟨⟨hl,hu⟩,⟨hp,hq⟩,he⟩ := ih
    simp only [osc, peak, pow_succ]
    refine ⟨⟨by nlinarith [sq_nonneg (osc k x)], by nlinarith⟩, ⟨?_,?_⟩, ?_⟩
    · exact mul_nonneg hp (by linarith)
    · exact mul_le_one₀ hq (by linarith) (by linarith)
    · linear_combination (2*(1+osc k x))*he

end MO323797
end
end

-- PeakEnergy
section
open MeasureTheory Set
noncomputable section
namespace MO323797

theorem peak_energy (h : ℝ → ℝ) (hh : Continuous h)
    (hbound : ∀ x ∈ Icc (-1:ℝ) 1, |h x| ≤ 1)
    (k : ℕ) (m : ℝ) (hm : 1 ≤ m) (hm3 : (2:ℝ)^k = m^3) :
    (∫ x in Icc (-1:ℝ) 1, (h x * peak k x)^2) ≤ 9 / m^4 := by
  have hm0 : 0 < m := by linarith
  let S := Icc (1 - 1/m^4) 1
  have hS : MeasurableSet S := measurableSet_Icc
  have hm4 : (1:ℝ) ≤ m^4 := one_le_pow₀ hm
  have hsub : S ⊆ Icc (-1:ℝ) 1 :=
    Icc_subset_Icc (by linarith [div_le_one_of_le₀ hm4 (by positivity)]) le_rfl
  have hc : IntegrableOn (fun _ : ℝ => 4 / m^4) (Icc (-1:ℝ) 1) :=
    continuous_const.integrableOn_Icc
  have hi : IntegrableOn (S.indicator (fun _ : ℝ => (1:ℝ))) (Icc (-1:ℝ) 1) :=
    (continuous_const.integrableOn_Icc).indicator hS
  have hp := (peak_budget k).cont
  calc
    _ ≤ ∫ x in Icc (-1:ℝ) 1, 4/m^4 + S.indicator (fun _ => (1:ℝ)) x := by
      apply setIntegral_mono_on ((hh.mul hp).pow 2 |>.integrableOn_Icc)
        (hc.add hi) measurableSet_Icc
      intro x hx
      obtain ⟨⟨hl,_⟩,⟨hp0,hp1⟩,hxp⟩ := peak_bounds k x hx
      have hab : |h x * peak k x| ≤ peak k x := by
        rw [abs_mul, abs_of_nonneg hp0]
        exact mul_le_of_le_one_left hp0 (hbound x hx)
      simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
      by_cases hs : x ∈ S
      · rw [indicator_of_mem hs]
        have he := sq_le_sq' (abs_le.mp (hab.trans hp1)).1 (abs_le.mp (hab.trans hp1)).2
        linarith [show 0 ≤ 4/m^4 by positivity]
      · rw [indicator_of_notMem hs, add_zero]
        have hx' : x < 1 - 1/m^4 :=
          lt_of_not_ge (fun h => hs ⟨h,hx.2⟩)
        rw [hm3] at hxp
        have ha : (1/m^4)*peak k x*(m^3)^2 ≤ 2 :=
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (show 1/m^4 ≤ 1-x by linarith) hp0)
            (sq_nonneg _)).trans (by linarith)
        have hb : peak k x ≤ 2/m^2 := by
          field_simp at ha ⊢
          nlinarith
        have he := sq_le_sq' (abs_le.mp (hab.trans hb)).1 (abs_le.mp (hab.trans hb)).2
        exact he.trans_eq (by ring)
    _ = 9 / m^4 := by
      rw [integral_add hc hi, setIntegral_indicator hS, inter_eq_right.mpr hsub,
        setIntegral_const, setIntegral_const, Real.volume_real_Icc, Real.volume_real_Icc]
      rw [max_eq_left (by norm_num), max_eq_left (by linarith [show 0 < 1/m^4 by positivity])]
      simp only [smul_eq_mul]
      ring

end MO323797
end
end

-- MomentBudget
section
open MeasureTheory Set
noncomputable section
namespace MO323797

/-- Polynomial multiplication transfers the bound on the monomial moments.
The induction shifts the reference density instead of expanding convolutions. -/
theorem Budget.moment_bound {p d a} (hp : Budget p d a)
    (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ) (hb : 0 ≤ b)
    (h : ℝ → ℝ) (hh : Continuous h)
    (hmon : ∀ l ≤ d, |moment (feature h l) f| ≤ b) :
    |moment (fun x => h x * p x) f| ≤ a*b := by
  induction hp generalizing h b with
  | one => simpa [moment, feature] using hmon 0 le_rfl
  | var => simpa [moment, feature] using hmon 1 le_rfl
  | weaken _ hd ha ih =>
    exact (ih _ hb h hh (fun l hl => hmon l (hl.trans hd))).trans
      (mul_le_mul_of_nonneg_right ha hb)
  | @scale p d a c _ ih =>
    have e : moment (fun x => h x * (c * p x)) f = c * moment (fun x => h x * p x) f := by
      unfold moment
      rw [← integral_const_mul]
      congr 1
      ext x
      ring
    rw [e, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _ hb h hh hmon) (abs_nonneg _)
  | @add p q d a r hp hq ih ij =>
    have e : moment (fun x => h x * (p x + q x)) f =
        moment (fun x => h x * p x) f + moment (fun x => h x * q x) f := by
      unfold moment
      have ip : IntegrableOn (fun x => (h x*p x)*f x) (Icc (-1:ℝ) 1) :=
        ((hh.mul hp.cont).mul hf).integrableOn_Icc
      have iq : IntegrableOn (fun x => (h x*q x)*f x) (Icc (-1:ℝ) 1) :=
        ((hh.mul hq.cont).mul hf).integrableOn_Icc
      rw [← integral_add ip iq]
      congr 1
      ext x
      ring
    rw [e, add_mul]
    exact (abs_add_le ..).trans (add_le_add (ih _ hb h hh hmon) (ij _ hb h hh hmon))
  | @mul p q d e a r hp hq ih ij =>
    simp only [← mul_assoc]
    rw [mul_comm a r, mul_assoc]
    apply ij _ (mul_nonneg hp.nonneg hb) _ (hh.mul hp.cont)
    intro l hl
    have he := ih _ hb (feature h l) (hh.mul (continuous_id.pow l)) (by
      intro i hi
      simpa [moment, feature, pow_add, mul_assoc] using hmon (l+i) (by omega))
    simpa [moment, feature, mul_assoc, mul_left_comm, mul_comm] using he

end MO323797
end
end

-- Contradiction
section
open MeasureTheory Set Filter Topology Finset
noncomputable section
namespace MO323797

def FastTail (w : ℕ → ℝ) : Prop :=
  ∃ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, C*N ≤ j → ∀ l ≤ N,
    (8:ℝ)^(2*N) * (Real.sqrt 2 ^ (j-C*N))^2 * (2 * ∑' i, w (j+i)) ≤ w l

private theorem mon_small {D v E x : ℝ} (hd : 0 < D) (hv : 0 < v)
    (ht : D^2 * E ≤ v) (hx : v*x^2 ≤ E) : |x| ≤ D⁻¹ := by
  have ha : D^2 * (v*x^2) ≤ v :=
    (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans ht
  have hb : (x*D)^2 ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hv).mp
    nlinarith
  rw [← one_div, le_div_iff₀ hd, ← abs_of_pos hd, ← abs_mul]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem tail_small {e μ w h} (b : Basis e μ w h)
    (hen : ∀ j : ℕ, μ j ≤ 2 * ∑' i, w (j+i))
    (hmo : ∀ l j : ℕ, w l * (coeff e (feature h l) j)^2 ≤ μ j)
    (k N C j : ℕ) (hN : N = 2^k) (_hj : C*N ≤ j)
    (ht : ∀ l ≤ N,
      (8:ℝ)^(2*N) * (Real.sqrt 2 ^ (j-C*N))^2 * (2 * ∑' i, w (j+i)) ≤ w l) :
    |coeff e (fun x => h x * peak k x) j| ≤
      ((2:ℝ)⁻¹)^N * ((Real.sqrt 2)⁻¹)^(j-C*N) := by
  let D := (8:ℝ)^N * Real.sqrt 2 ^ (j-C*N)
  have hD : 0 < D := by unfold D; positivity
  have hmon : ∀ l ≤ 2^k, |moment (feature h l) (e j)| ≤ D⁻¹ := by
    intro l hl
    apply mon_small hD (b.weight l) _ ((hmo l j).trans (hen j))
    simpa [D,mul_pow,pow_mul,mul_comm] using ht l (hN.symm ▸ hl)
  refine ((peak_budget k).moment_bound (e j) (b.cont j) _ (inv_nonneg.mpr hD.le)
    h b.hcont hmon).trans_eq ?_
  rw [← hN]
  simp only [D, mul_inv, ← inv_pow, ← mul_assoc, ← mul_pow]
  norm_num

private theorem partial_tail (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℕ) (v : ℝ) (hv : 0 ≤ v)
    (ht : ∀ j ≥ L, a j ≤ v * ((Real.sqrt 2)⁻¹)^(j-L)) (n : ℕ) :
    ∑ j ∈ range n, a j ≤ (∑ j ∈ range L, a j) + v * (1-(Real.sqrt 2)⁻¹)⁻¹ := by
  have hr : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2])
  have hs := hasSum_geometric_of_lt_one (by positivity : 0 ≤ (Real.sqrt 2)⁻¹) hr
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (show n ≤ L+n by omega))
    (fun j _ _ => ha j)) ?_
  rw [sum_range_add]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.summable.sum_le_tsum (range n) (fun _ _ => by positivity) |>.trans_eq hs.tsum_eq) hv))
  rw [mul_sum]
  exact sum_le_sum fun i _ => by simpa using ht (L+i) (by omega)

theorem no_bounded_basis_of_estimates {e μ w h} (b : Basis e μ w h)
    (hh : 0 < h 1) (ht : FastTail w)
    (hen : ∀ j : ℕ, μ j ≤ 2 * ∑' i, w (j+i))
    (hmo : ∀ l j : ℕ, w l * (coeff e (feature h l) j)^2 ≤ μ j)
    (hf : ∀ f : ℝ → ℝ, Continuous f → ∀ N : ℕ,
      (∑ j ∈ range N, |coeff e f j|)^2 ≤ N * ∫ x in Icc (-1:ℝ) 1, f x ^ 2)
    (M : ℝ) (he : ∀ f : ℝ → ℝ, Continuous f → ∀ a : ℝ,
      (∀ N, ∑ j ∈ range N, |coeff e f j| ≤ a) → |f 1| ≤ M*a) : False := by
  obtain ⟨C, ht⟩ := ht
  have hk : Tendsto (fun k : ℕ => (2:ℕ)^(k*3)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
      (tendsto_atTop_mono (show (fun k : ℕ => k) ≤ fun k => k*3 from fun k => by change k ≤ k*3; omega) tendsto_id)
  have hm : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hv := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).comp hk
  have hs := (((tendsto_const_nhds (x := (C:ℝ)*9)).div_atTop hm).sqrt).add
    (hv.mul_const (1-(Real.sqrt 2)⁻¹)⁻¹)
  have hz := hs.const_mul M
  simp only [Real.sqrt_zero, zero_mul, add_zero, mul_zero] at hz
  apply (not_le.mpr hh)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hz
  filter_upwards [hk.eventually ht] with k ht'
  let N := 2^(k*3)
  let f := fun x => h x * peak (k*3) x
  have hc : Continuous f := b.hcont.mul (peak_budget _).cont
  have hfront : (∑ j ∈ range (C*N), |coeff e f j|) ≤ Real.sqrt ((C:ℝ)*9/2^k) := by
    apply Real.le_sqrt_of_sq_le
    refine (hf f hc _).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (peak_energy h b.hcont b.bounded (k*3) (2^k)
        (one_le_pow₀ (by norm_num)) (pow_mul ..)) (by positivity : (0:ℝ) ≤ ↑(C*N))).trans_eq ?_
    simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
    field_simp
  have hx := he f hc (Real.sqrt ((C:ℝ)*9/2^k) +
    ((2:ℝ)⁻¹)^N * (1-(Real.sqrt 2)⁻¹)⁻¹) (fun n =>
      (partial_tail (fun j => |coeff e f j|) (fun j => abs_nonneg _) (C*N) _
        (by positivity) (fun j hj => tail_small b hen hmo (k*3) N C j rfl hj (ht' j hj)) n).trans
        (add_le_add hfront le_rfl))
  simpa only [f, peak_one, mul_one, abs_of_pos hh, Function.comp_apply] using hx

end MO323797
end
end

-- Bessel
section
open MeasureTheory Set Finset
namespace MO323797

variable {e μ w h} (b : Basis e μ w h)

include b

theorem Basis.bessel (f : ℝ → ℝ) (hf : Continuous f) (N : ℕ) :
    ∑ j ∈ range N, (coeff e f j)^2 ≤ moment f f := by
  have hs := b.parseval f f hf hf
  simp_rw [sq]
  exact (hs.summable.sum_le_tsum _ (fun j _ => mul_self_nonneg _)).trans_eq hs.tsum_eq

theorem Basis.front (f : ℝ → ℝ) (hf : Continuous f) (N : ℕ) :
    (∑ j ∈ range N, |coeff e f j|)^2 ≤ N * ∫ x in Icc (-1:ℝ) 1, f x ^ 2 := by
  have hc := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun j => |coeff e f j|)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, sq_abs] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [moment, sq] using b.bessel f hf N

theorem Basis.moment_le (l j : ℕ) : w l * (coeff e (feature h l) j)^2 ≤ μ j := by
  let t : Fin (j+1) := Fin.last j
  have hs := b.energy (j+1) (fun i => if i = t then 1 else 0)
  have hp := (hs.summable.le_tsum l (fun n _ => mul_nonneg (b.weight n).le
    (sq_nonneg _))).trans_eq hs.tsum_eq
  have he : coeff e (feature h l) j = moment (e j) (feature h l) := by
    unfold coeff moment
    simp only [mul_comm]
  rw [he]
  simpa [ite_mul, mul_ite, ite_pow, t] using hp

end MO323797
end

-- Eigen
section
open Set MeasureTheory Filter
noncomputable section
namespace MO323797
variable {e : ℕ → ℝ → ℝ} {μ w : ℕ → ℝ} {h : ℝ → ℝ}

private theorem feature_sum_bound (b : Basis e μ w h) (n l : ℕ) :
    ∑ i : Fin n, (moment (e i.val) (feature h l))^2 ≤ 2 := by
  have hc : Continuous (feature h l) := b.hcont.mul (continuous_id.pow l)
  have hb := b.bessel (feature h l) hc n
  rw [← Fin.sum_univ_eq_sum_range] at hb
  have ht : moment (feature h l) (feature h l) ≤ 2 := by
    have hi : IntegrableOn (fun x => (1:ℝ)) (Icc (-1:ℝ) 1) volume :=
      continuous_const.integrableOn_Icc
    calc
      _ ≤ ∫ _x in Icc (-1:ℝ) 1, (1:ℝ) := by
        apply integral_mono_ae (hc.mul hc).integrableOn_Icc hi
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
        have hx' : |x| ≤ 1 := abs_le.mpr hx
        have hp : |feature h l x| ≤ 1 := by
          rw [feature, abs_mul, abs_pow]
          exact mul_le_one₀ (b.bounded x hx) (by positivity) (pow_le_one₀ (abs_nonneg _) hx')
        change feature h l x * feature h l x ≤ 1
        nlinarith [abs_le.mp hp |>.1, abs_le.mp hp |>.2]
      _ = 2 := by norm_num [Real.volume_real_Icc]
  simpa only [coeff, moment, mul_comm] using hb.trans ht

private theorem null_vector (j : ℕ) (v : Fin (j+1) → Fin j → ℝ) :
    ∃ c : Fin (j+1) → ℝ, (∀ l, ∑ i, c i * v i l = 0) ∧ 0 < ∑ i, (c i)^2 := by
  have hn : ¬LinearIndependent ℝ v := by
    intro hli
    have hp := hli.fintype_card_le_finrank
    simp at hp
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨c, hc, i, hi⟩ := hn
  refine ⟨c, fun l => ?_, ?_⟩
  · simpa [Finset.sum_apply] using congrFun hc l
  · exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (f := fun k => (c k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem Basis.eigen_le (b : Basis e μ w h) (j : ℕ) : μ j ≤ 2 * ∑' i, w (j+i) := by
  obtain ⟨c,hc,hd⟩ := null_vector j (fun i l => moment (e i.val) (feature h l.val))
  let D := ∑ i, (c i)^2
  let g := fun l => w l * (∑ i, c i * moment (e i.val) (feature h l))^2
  have hs : HasSum g (∑ i, μ i.val * (c i)^2) := b.energy _ c
  have hz : ∑ l ∈ Finset.range j, g l = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have he := hc ⟨l, Finset.mem_range.mp hl⟩
    change (∑ i, c i * moment (e i.val) (feature h l)) = 0 at he
    simp [g, he]
  have hg (l : ℕ) : g l ≤ w l * (D*2) := by
    apply mul_le_mul_of_nonneg_left _ (b.weight l).le
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c
      (fun i => moment (e i.val) (feature h l))).trans
        (mul_le_mul_of_nonneg_left (feature_sum_bound b _ l) hd.le)
  have he := hs.summable.sum_add_tsum_nat_add j
  rw [hz, zero_add, hs.tsum_eq] at he
  have hw := (summable_nat_add_iff j).mpr b.summable
  apply le_of_mul_le_mul_right _ hd
  calc
    _ ≤ ∑ i, μ i.val * (c i)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (b.decreasing (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)
    _ = ∑' i, g (i+j) := he.symm
    _ ≤ ∑' i, w (i+j) * (D*2) :=
      ((summable_nat_add_iff j).mpr hs.summable).tsum_le_tsum
        (fun i => hg (i+j)) (hw.mul_right _)
    _ = _ := by
      rw [tsum_mul_right, show (fun i => w (i+j)) = (fun i => w (j+i)) by
        funext i; rw [Nat.add_comm]]
      change _ = _ * D
      ring

end MO323797
end
end

-- Endpoint
section
open MeasureTheory Set Filter Topology
namespace MO323797

private theorem endpoint_of_tests (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ)
    (ht : ∀ g : ℝ → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      moment f g ≤ C * ∫ x in Icc (-1:ℝ) 1, g x) :
    f 1 ≤ C := by
  by_contra! h
  let g := fun x => max (f x - C) 0
  have hg : Continuous g := (hf.sub continuous_const).max continuous_const
  have hg0 (x) : 0 ≤ g x := le_max_right _ _
  have hdom (x : ℝ) (_hx : x ∈ Ioc (-1:ℝ) 1) : C * g x ≤ f x * g x := by
    by_cases hc : C ≤ f x
    · exact mul_le_mul_of_nonneg_right hc (hg0 x)
    · have he : g x = 0 := max_eq_right (by linarith)
      rw [he,mul_zero,mul_zero]
  have hg1 : 0 < g 1 := lt_of_lt_of_le (by linarith : 0 < f 1-C) (le_max_left _ _)
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (-1:ℝ)<1) (continuous_const.mul hg).continuousOn
    (hf.mul hg).continuousOn hdom ⟨1,by constructor <;> norm_num,mul_lt_mul_of_pos_right h hg1⟩
  have he := ht g hg hg0
  unfold moment at he
  rw [← integral_const_mul,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc] at he
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)] at hi
  exact hi.not_ge he

theorem Basis.endpoint {e μ w h} (b : Basis e μ w h) {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ j, ∀ x ∈ Icc (-1:ℝ) 1, |e j x| ≤ M)
    (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ)
    (ha : ∀ N, ∑ j ∈ Finset.range N, |coeff e f j| ≤ a) : |f 1| ≤ M*a := by
  have test (g : ℝ → ℝ) (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
      |moment f g| ≤ M*a*(∫ x in Icc (-1:ℝ) 1, g x) := by
    let I := ∫ x in Icc (-1:ℝ) 1, g x
    have hI : 0 ≤ I := integral_nonneg hg0
    have hb (j : ℕ) : |coeff e g j| ≤ M*I := by
      unfold coeff moment I
      rw [← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans ?_
      apply setIntegral_mono_on ((hg.mul (b.cont j)).abs.integrableOn_Icc)
        ((continuous_const.mul hg).integrableOn_Icc) measurableSet_Icc
      intro x hx
      change |g x * e j x| ≤ M * g x
      rw [abs_mul,abs_of_nonneg (hg0 x),mul_comm M]
      exact mul_le_mul_of_nonneg_left (he j x hx) (hg0 x)
    apply le_of_tendsto (b.parseval f g hf hg).tendsto_sum_nat.abs
    filter_upwards with N
    calc
      _ ≤ ∑ j ∈ Finset.range N, |coeff e f j * coeff e g j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range N, |coeff e f j| * (M*I) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
      _ ≤ a*(M*I) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (ha N) (mul_nonneg hm hI)
      _ = M*a*I := by ring
  refine abs_le.mpr ⟨neg_le.mp ?_,endpoint_of_tests f hf _ fun g hg hg0 =>
    (le_abs_self _).trans (test g hg hg0)⟩
  apply endpoint_of_tests (fun x => -f x) hf.neg
  intro g hg hg0
  have hb := (neg_le_abs (moment f g)).trans (test g hg hg0)
  simpa only [moment,neg_mul,integral_neg] using hb

end MO323797
end

-- Spectral
section

end

-- KernelSeries
section
open Set Filter Topology
noncomputable section
namespace MO323797

def invW (l : ℕ) : ℝ := ((2:ℝ)⁻¹)^(l+1)
def gaussW (a : ℝ) (l : ℕ) : ℝ := a^l / l.factorial
def gaussH (a x : ℝ) : ℝ := Real.exp (-a*x^2/2)

theorem invW_pos (l : ℕ) : 0 < invW l := by unfold invW; positivity

theorem gaussW_pos {a : ℝ} (ha : 0 < a) (l : ℕ) : 0 < gaussW a l := by
  unfold gaussW
  positivity

private theorem exp_series (a : ℝ) : HasSum (gaussW a) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp a

theorem summable_invW : Summable invW := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).summable
  exact (summable_nat_add_iff 1).mpr h

theorem summable_gaussW (a : ℝ) : Summable (gaussW a) := (exp_series a).summable

theorem continuous_gaussH (a : ℝ) : Continuous (gaussH a) := by unfold gaussH; fun_prop

theorem gaussH_pos (a x : ℝ) : 0 < gaussH a x := Real.exp_pos _

theorem gaussH_bound {a : ℝ} (ha : 0 < a) (x : ℝ) : |gaussH a x| ≤ 1 := by
  rw [abs_of_pos (gaussH_pos a x),gaussH,Real.exp_le_one_iff]
  nlinarith [mul_nonneg ha.le (sq_nonneg x)]

theorem inv_expansion (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
    HasSum (fun l => invW l * feature (fun _ => 1) l x * feature (fun _ => 1) l y) (1/(2-x*y)) := by
  have hxy : |x*y| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_le.mpr hx) (abs_le.mpr hy) (abs_nonneg y) zero_le_one
  have h : ‖x*y/2‖ < 1 := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hg := (hasSum_geometric_of_norm_lt_one h).mul_left ((2:ℝ)⁻¹)
  have he : (2:ℝ)⁻¹ * (1-x*y/2)⁻¹ = 1/(2-x*y) := by
    have : x*y ≤ 1 := (le_abs_self _).trans hxy
    field_simp [show 2-x*y ≠ 0 by linarith,show 1-x*y/2 ≠ 0 by linarith]
  rw [← he]
  refine hg.congr_fun fun l => ?_
  simp only [feature,invW,pow_succ,div_pow,mul_pow,inv_pow]
  ring

theorem gauss_expansion (a x : ℝ) (_hx : x ∈ Icc (-1:ℝ) 1) (y : ℝ) (_hy : y ∈ Icc (-1:ℝ) 1) :
    HasSum (fun l => gaussW a l * feature (gaussH a) l x * feature (gaussH a) l y)
      (Real.exp (-a*(x-y)^2/2)) := by
  have he : Real.exp (-a*(x-y)^2/2) = gaussH a x * gaussH a y * Real.exp (a*x*y) := by
    rw [gaussH,gaussH,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he]
  refine ((exp_series (a*x*y)).mul_left (gaussH a x * gaussH a y)).congr_fun fun l => ?_
  simp only [feature,gaussW,mul_pow]
  ring

end MO323797
end
end

-- KernelTail
section
open Filter Topology
namespace MO323797

private theorem halving {w : ℕ → ℝ} {L : ℕ} (h : ∀ n ≥ L, w (n+1) ≤ w n/2)
    {n : ℕ} (hn : L ≤ n) (j : ℕ) : w (n+j) ≤ w n * ((2:ℝ)⁻¹)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,pow_succ,← mul_assoc]
    exact (h _ (by omega)).trans (by linarith)

private theorem least_eventually {w : ℕ → ℝ} (hp : ∀ l, 0 < w l) (hs : Summable w)
    {L : ℕ} (h : ∀ n ≥ L, w (n+1) ≤ w n/2) :
    ∀ᶠ N in atTop, ∀ l ≤ N, w N ≤ w l := by
  have hb : ∀ᶠ N in atTop, ∀ l ∈ Finset.range L, w N ≤ w l :=
    (eventually_all_finset _).mpr fun l _ => hs.tendsto_atTop_zero.eventually (ge_mem_nhds (hp l))
  filter_upwards [hb] with N hN l hl
  by_cases hL : l < L
  · exact hN l (Finset.mem_range.mpr hL)
  have hd := halving h (le_of_not_gt hL) (N-l)
  rw [Nat.add_sub_of_le hl] at hd
  exact hd.trans (mul_le_of_le_one_right (hp l).le (pow_le_one₀ (by norm_num) (by norm_num)))

private theorem tail_sum {w : ℕ → ℝ} (hs : Summable w) {L : ℕ}
    (h : ∀ n ≥ L, w (n+1) ≤ w n/2) {N j : ℕ} (hN : L ≤ N) (hj : N ≤ j) :
    (∑' i, w (j+i)) ≤ w N * ((2:ℝ)⁻¹)^(j-N) * 2 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    (by norm_num)).mul_left (w N * ((2:ℝ)⁻¹)^(j-N))
  have h₁ : Summable (fun i => w (j+i)) := by
    simpa only [Nat.add_comm j] using (summable_nat_add_iff j).mpr hs
  have h₂ (i : ℕ) : w (j+i) ≤ w N * ((2:ℝ)⁻¹)^(j-N) * ((2:ℝ)⁻¹)^i := by
    rw [mul_assoc,← pow_add]
    simpa only [← Nat.add_assoc,Nat.add_sub_of_le hj] using halving h hN (j-N+i)
  exact (h₁.tsum_le_tsum h₂ hg.summable).trans_eq (hg.tsum_eq.trans (by norm_num))

private theorem factor_le {N j : ℕ} (hN : 1 ≤ N) (hj : 16*N ≤ j) :
    (8:ℝ)^(2*N) * (Real.sqrt 2 ^ (j-16*N))^2 * 4 * ((2:ℝ)⁻¹)^(j-N) ≤ 1 := by
  rw [← pow_mul (Real.sqrt 2),Nat.mul_comm (j-16*N),pow_mul (Real.sqrt 2),Real.sq_sqrt (by norm_num),
    show (8:ℝ)=2^3 by norm_num,show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_add,
    ← pow_add,inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem tail_of_halves {w : ℕ → ℝ} (hp : ∀ l, 0 < w l) (hs : Summable w)
    (hh : ∀ᶠ n in atTop, w (n+1) ≤ w n/2) :
    ∃ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, C*N ≤ j → ∀ l ≤ N,
      (8:ℝ)^(2*N) * (Real.sqrt 2 ^ (j-C*N))^2 * (2 * ∑' i, w (j+i)) ≤ w l := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 hh
  refine ⟨16,?_⟩
  filter_upwards [least_eventually hp hs hL,eventually_ge_atTop L,eventually_ge_atTop 1]
    with N hmin hN hN' j hj l hl
  have ht := tail_sum hs hL hN (show N ≤ j by omega)
  have hb := mul_le_mul_of_nonneg_left (factor_le hN' hj) (hp N).le
  apply le_trans _ (hmin l hl)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ)≤2)) (by positivity))
  linarith only [hb]

end MO323797
end

-- Kernels
section
open Filter
namespace MO323797

theorem inv_tail :
    ∃ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, C*N ≤ j → ∀ l ≤ N,
      (8:ℝ)^(2*N) * (Real.sqrt 2 ^ (j-C*N))^2 * (2 * ∑' i, invW (j+i)) ≤ invW l := by
  apply tail_of_halves invW_pos summable_invW
  exact Eventually.of_forall fun n => by
    unfold invW
    rw [pow_succ _ (n+1),div_eq_mul_inv]

theorem gauss_tail {a : ℝ} (ha : 0 < a) :
    ∃ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, C*N ≤ j → ∀ l ≤ N,
      (8:ℝ)^(2*N) * (Real.sqrt 2 ^ (j-C*N))^2 * (2 * ∑' i, gaussW a (j+i)) ≤ gaussW a l := by
  apply tail_of_halves (gaussW_pos ha) (summable_gaussW a)
  obtain ⟨L,hL⟩ := exists_nat_gt (2*a)
  filter_upwards [eventually_ge_atTop L] with n hn
  have hn' : (L:ℝ) ≤ n := by exact_mod_cast hn
  unfold gaussW
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
  nlinarith

end MO323797
end

-- FinalPeak
section
open Set
namespace MO323797

theorem Basis.no_uniform {e μ w h} (b : Basis e μ w h) (hh : 0 < h 1)
    (ht : FastTail w) (M : ℝ) (hm : 0 ≤ M)
    (he : ∀ j, ∀ x ∈ Icc (-1:ℝ) 1, |e j x| ≤ M) : False :=
  no_bounded_basis_of_estimates b hh ht b.eigen_le b.moment_le b.front M (b.endpoint hm he)

theorem inverse_no_uniform {e μ} (b : Basis e μ invW (fun _ => 1))
    (M : ℝ) (hm : 0 ≤ M) (he : ∀ j, ∀ x ∈ Icc (-1:ℝ) 1, |e j x| ≤ M) : False :=
  b.no_uniform one_pos inv_tail M hm he

theorem gaussian_no_uniform {e μ} {a : ℝ} (ha : 0 < a) (b : Basis e μ (gaussW a) (gaussH a))
    (M : ℝ) (hm : 0 ≤ M) (he : ∀ j, ∀ x ∈ Icc (-1:ℝ) 1, |e j x| ≤ M) : False :=
  b.no_uniform (gaussH_pos a 1) (gauss_tail ha) M hm he

end MO323797
end

-- Homogeneous
section
open MeasureTheory Finset
namespace MO323797

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν]

private theorem compact_int {f : X → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace X] [IsFiniteMeasure ν] in
private theorem isometry_integral {T : X → X} (ht : MeasurePreserving T ν ν)
    (f : X → ℝ) (hf : Continuous f) :
    (∫ z, f (T z) ∂ν) = ∫ z, f z ∂ν := by
  rw [← integral_map ht.measurable.aemeasurable hf.aestronglyMeasurable, ht.map_eq]

private theorem frame_energy {n : ℕ} (u : Fin n → X → ℝ) (hu : ∀ i, Continuous (u i))
    (ho : ∀ i j, (∫ z, u i z * u j z ∂ν) = if i=j then 1 else 0)
    (c : Fin n → ℝ) :
    (∫ z, (∑ i, c i * u i z)^2 ∂ν) = ∑ i, (c i)^2 := by
  let g := fun z => ∑ j, c j * u j z
  have hg : Continuous g := continuous_finsetSum _ fun j _ => continuous_const.mul (hu j)
  have h1 (i : Fin n) : (∫ z, g z * u i z ∂ν) = c i := by
    have he (z : X) : g z * u i z = ∑ j, c j * (u j z * u i z) := by
      simp only [g, sum_mul, mul_assoc]
    simp_rw [he]
    rw [integral_finsetSum (f := fun j z => c j * (u j z * u i z)) univ (fun j _ => compact_int
      (continuous_const.mul ((hu j).mul (hu i))))]
    simp_rw [integral_const_mul, ho]
    simp [mul_ite]
  have he (z : X) : (∑ i, c i * u i z)^2 = ∑ i, c i * (g z * u i z) := by
    rw [sq, mul_sum]
    exact sum_congr rfl fun i _ => by unfold g; ring
  simp_rw [he]
  rw [integral_finsetSum (f := fun i z => c i * (g z * u i z)) univ (fun i _ => compact_int (continuous_const.mul (hg.mul (hu i))))]
  simp_rw [integral_const_mul, h1, sq]

/-- A positive criterion. Transitivity and a uniform bound on eigenspace
dimensions give a uniform bound on normalized continuous eigenfunctions.
The displayed orthonormal family only needs to span the eigenspace. -/
theorem homogeneous_bound (K : X → X → ℝ) (hk : ∀ x, Continuous (K x))
    (transitive : ∀ y x : X, ∃ T : X → X, Continuous T ∧ MeasurePreserving T ν ν ∧
      T y = x ∧ ∀ v w, K (T v) (T w) = K v w)
    (r : ℝ) (n : ℕ) (u : Fin n → X → ℝ) (hu : ∀ i, Continuous (u i))
    (ho : ∀ i j, (∫ z, u i z * u j z ∂ν) = if i=j then 1 else 0)
    (span : ∀ g : X → ℝ, Continuous g →
      (∀ v, (∫ w, K v w * g w ∂ν) = r * g v) →
      ∃ c : Fin n → ℝ, ∀ z, g z = ∑ i, c i * u i z)
    (f : X → ℝ) (hf : Continuous f)
    (eig : ∀ v, (∫ w, K v w * f w ∂ν) = r * f v)
    (norm : (∫ w, (f w)^2 ∂ν) = 1) (x : X) :
    ν.real Set.univ * (f x)^2 ≤ n := by
  have le (y : X) : (f x)^2 ≤ ∑ i, (u i y)^2 := by
    obtain ⟨T,hT,hm,hy,hs⟩ := transitive y x
    obtain ⟨c,hc⟩ := span (f ∘ T) (hf.comp hT) (by
      intro v
      have he := isometry_integral hm (fun w => K (T v) w * f w) ((hk _).mul hf)
      simpa only [hs, Function.comp_apply] using he.trans (eig (T v)))
    have h1 : ∑ i, (c i)^2 = 1 := by
      have he := (isometry_integral hm (fun z => f z ^ 2) (hf.pow 2)).trans norm
      change (∫ z, ((f ∘ T) z)^2 ∂ν) = 1 at he
      simp_rw [hc, frame_energy u hu ho] at he
      exact he
    rw [← hy, ← Function.comp_apply (f := f) (g := T), hc]
    simpa only [h1, one_mul] using sum_mul_sq_le_sq_mul_sq univ c (fun i => u i y)
  have hi (i : Fin n) : Integrable (fun y => (u i y)^2) ν := compact_int ((hu i).pow 2)
  have he := integral_mono (integrable_const ((f x)^2)) (integrable_finsetSum _ (fun i _ => hi i)) le
  rw [integral_const, smul_eq_mul, integral_finsetSum _ (fun i _ => hi i)] at he
  simpa [sq, ho] using he

end MO323797
end

-- Entry
section
open Set
namespace MO323797

theorem unbounded_of_expansion {K : ℝ → ℝ → ℝ} {w : ℕ → ℝ} {h : ℝ → ℝ}
    (hw : ∀ l, 0 < w l) (hs : Summable w) (hh : Continuous h)
    (hb : ∀ x ∈ Icc (-1:ℝ) 1, |h x| ≤ 1) (hp : 0 < h 1) (ht : FastTail w)
    (hex : ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1,
      HasSum (fun l => w l * feature h l x * feature h l y) (K x y)) :
    OMA.S_mo_323797.UnboundedFor K := by
  rintro e μ ⟨hc,ho,hpav,hd,hn,he⟩ M
  have b : Basis e μ w h :=
    ⟨hc,ho,hpav,hd,hn,hw,hs,hh,hb,energy_of_integral hc ho hw hs hh hb hex he⟩
  by_contra! H
  exact b.no_uniform hp ht (max M 0) (le_max_right _ _)
    (fun j x hx => (H j x hx).trans (le_max_left _ _))

end MO323797

open MO323797

theorem OMA.solution : type_of% @OMA.S_mo_323797.main := by
  constructor
  · exact unbounded_of_expansion invW_pos summable_invW continuous_const
      (fun _ _ => by simp) one_pos inv_tail inv_expansion
  · intro a ha
    exact unbounded_of_expansion (gaussW_pos ha) (summable_gaussW a) (continuous_gaussH a)
      (fun x _ => gaussH_bound ha x) (gaussH_pos a 1) (gauss_tail ha) (gauss_expansion a)
end

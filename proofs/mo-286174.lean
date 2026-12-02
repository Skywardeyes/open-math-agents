import OMAStatements.S_mo_286174
import Mathlib

/-!
# A dyadic decomposition and examples for bounded martingales

Source: https://mathoverflow.net/questions/286174
Credit: @Skywardeyes with OpenAI Codex.
-/

section
namespace MO286174

open Filter
open scoped Topology

/-- The rescaled remainder includes the upper endpoint, which gives the all-ones expansion. -/
noncomputable def remainder : ℕ → ℝ → ℝ
  | 0,x => x
  | n+1,x => if 1/2 ≤ remainder n x then 2*remainder n x-1 else 2*remainder n x

noncomputable def bit (k : ℕ) (x : ℝ) : Bool :=
  if 1/2 ≤ remainder k x then true else false

noncomputable def bitWeight (k : ℕ) (x : ℝ) : ℝ :=
  if bit k x then ((2:ℝ)⁻¹)^(k+1) else 0

theorem measurable_remainder (k : ℕ) : Measurable (remainder k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih =>
    exact ((measurable_const.mul ih).sub measurable_const).ite
      (measurableSet_le measurable_const ih) (measurable_const.mul ih)

theorem measurable_bit (k : ℕ) : Measurable (bit k) :=
  measurable_const.ite (measurableSet_le measurable_const (measurable_remainder k)) measurable_const

theorem measurableSet_bit (k : ℕ) : MeasurableSet {x : ℝ | bit k x=true} :=
  (measurable_bit k) (measurableSet_singleton true)

theorem bitWeight_nonneg (k : ℕ) (x : ℝ) : 0≤bitWeight k x := by
  unfold bitWeight
  split <;> positivity

theorem remainder_bounds {x : ℝ} (h₀ : 0≤x) (h₁ : x≤1) (n : ℕ) :
    0≤remainder n x ∧ remainder n x≤1 := by
  induction n with
  | zero => exact ⟨h₀,h₁⟩
  | succ n ih =>
    unfold remainder
    split <;> constructor <;> linarith [ih.1,ih.2]

theorem bitWeight_expansion (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range n, bitWeight k x) + ((2:ℝ)⁻¹)^n*remainder n x = x := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hs : bitWeight n x + ((2:ℝ)⁻¹)^(n+1)*remainder (n+1) x =
        ((2:ℝ)⁻¹)^n*remainder n x := by
      by_cases hb : 1/2≤remainder n x
      · simp only [bitWeight,bit,remainder,if_pos hb,if_true,pow_succ]
        ring
      · simp only [bitWeight,bit,remainder,if_neg hb,Bool.false_eq_true,if_false,pow_succ]
        ring
    rw [add_assoc,hs]
    exact ih

theorem bitWeight_partial_le {x : ℝ} (hx₀ : 0≤x) (hx₁ : x≤1) (n : ℕ) :
    ∑ k ∈ Finset.range n, bitWeight k x ≤ x := by
  have h := bitWeight_expansion n x
  linarith [mul_nonneg (show 0≤((2:ℝ)⁻¹)^n by positivity) (remainder_bounds hx₀ hx₁ n).1]

theorem bitWeight_tail_le {x : ℝ} (hx₀ : 0≤x) (hx₁ : x≤1) (n : ℕ) :
    x-(∑ k ∈ Finset.range n, bitWeight k x) ≤ ((2:ℝ)⁻¹)^n := by
  have h := bitWeight_expansion n x
  linarith [mul_le_mul_of_nonneg_left (remainder_bounds hx₀ hx₁ n).2
    (show 0≤((2:ℝ)⁻¹)^n by positivity)]

theorem bitWeight_hasSum {x : ℝ} (hx₀ : 0≤x) (hx₁ : x≤1) :
    HasSum (fun k => bitWeight k x) x := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => bitWeight_nonneg k x) x).2
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹) (by norm_num)
  have ha : Tendsto (fun n : ℕ => x-((2:ℝ)⁻¹)^n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).sub hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ha tendsto_const_nhds
    (fun n => by linarith [bitWeight_tail_le hx₀ hx₁ n]) (bitWeight_partial_le hx₀ hx₁)

theorem bit_one (k : ℕ) : bit k 1 = true := by
  have h (n : ℕ) : remainder n 1=1 := by
    induction n with
    | zero => rfl
    | succ n ih => norm_num [remainder,ih]
  norm_num [bit,h]

theorem binary_weights_hasSum : HasSum (fun k : ℕ => ((2:ℝ)⁻¹)^(k+1)) 1 := by
  simpa [bitWeight,bit_one] using bitWeight_hasSum (x:=1) (by norm_num) le_rfl

end MO286174
end

section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace MO286174

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m}

def dyadicMass (k : ℕ) : ℝ := (2:ℝ)⁻¹^(k+1)

theorem dyadicMass_nonneg (k : ℕ) : 0≤dyadicMass k := by unfold dyadicMass; positivity

theorem dyadicMass_hasSum : HasSum dyadicMass 1 := by
  exact binary_weights_hasSum

theorem bounded_uniformIntegrable {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ)
    {C : ℝ} (hC : 0≤C) (hb : ∀ n, ∀ᵐ ω ∂μ, |f n ω|≤C) : UniformIntegrable f 1 μ := by
  apply uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hf.integrable n).aestronglyMeasurable)
  intro ε hε
  refine ⟨⟨C+1,by linarith⟩,fun n => ?_⟩
  have he : ({ω | (⟨C+1,by linarith⟩ : ℝ≥0) ≤ ‖f n ω‖₊}.indicator (f n)) =ᵐ[μ] 0 := by
    filter_upwards [hb n] with ω hω
    apply Set.indicator_of_notMem
    change ¬ (⟨C+1,_⟩ : ℝ≥0) ≤ ‖f n ω‖₊
    change ¬ C+1 ≤ |f n ω|
    linarith
  exact ((eLpNorm_congr_ae (p:=1) he).trans (eLpNorm_zero ..)).le.trans (by positivity)

theorem bounded_terminal {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ)
    {C : ℝ} (hC : 0≤C) (hb : ∀ n, ∀ᵐ ω ∂μ, |f n ω|≤C) :
    ∃ X : Ω → ℝ, StronglyMeasurable[⨆ n, ℱ n] X ∧
      (∀ᵐ ω ∂μ, |X ω|≤C) ∧ (∀ n, f n =ᵐ[μ] μ[X | ℱ n]) := by
  have hui := bounded_uniformIntegrable hf hC hb
  refine ⟨ℱ.limitProcess f μ,Filtration.stronglyMeasurable_limitProcess,?_,hf.ae_eq_condExp_limitProcess hui⟩
  filter_upwards [ae_all_iff.mpr hb,hf.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui]
    with ω hω hlim
  exact le_of_tendsto' ((continuous_abs.tendsto _).comp hlim) hω

private theorem condExp_abs_le {Z : Ω → ℝ} {C : ℝ} (hi : Integrable Z μ)
    (hb : ∀ ω, |Z ω|≤C) (n : ℕ) : ∀ᵐ ω ∂μ, |(μ[Z | ℱ n]) ω|≤C := by
  have hu := condExp_mono (m := ℱ n) hi (integrable_const C)
    (Filter.Eventually.of_forall fun ω => le_trans (le_abs_self _) (hb ω))
  have hl := condExp_mono (m := ℱ n) (integrable_const (-C)) hi
    (Filter.Eventually.of_forall fun ω => (abs_le.mp (hb ω)).1)
  rw [condExp_const (ℱ.le n)] at hu hl
  exact hl.and hu |>.mono (fun _ h => abs_le.mpr h)

private theorem dyadic_condExp {X : Ω → ℝ} {Z : ℕ → Ω → ℝ} {C : ℝ}
    (hC : 0≤C) (hm : ∀ k, AEStronglyMeasurable (Z k) μ)
    (hz : ∀ k ω, |Z k ω|=C)
    (hX : ∀ᵐ ω ∂μ, HasSum (fun k => dyadicMass k * Z k ω) (X ω)) (n : ℕ) :
    ∀ᵐ ω ∂μ, HasSum (fun k => dyadicMass k * (μ[Z k | ℱ n]) ω) ((μ[X | ℱ n]) ω) := by
  let A := fun k (ω : Ω) => dyadicMass k * Z k ω
  have hA (k) : AEStronglyMeasurable (A k) μ := aestronglyMeasurable_const.mul (hm k)
  have hs := dyadicMass_hasSum.mul_right C
  have hh : (∑' k, ∫⁻ ω, ‖A k ω‖ₑ ∂μ) ≠ ∞ := by
    have hh' (k) : (∫⁻ ω, ‖A k ω‖ₑ ∂μ)=ENNReal.ofReal (dyadicMass k*C) := by
      simp only [A,Real.enorm_eq_ofReal_abs,abs_mul,abs_of_nonneg (dyadicMass_nonneg k),hz,
        lintegral_const,measure_univ,mul_one]
    simp_rw [hh']
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (dyadicMass_nonneg k) hC) hs.summable]
    exact ENNReal.ofReal_ne_top
  have hx : (fun ω => ∑' k, A k ω) =ᵐ[μ] X := hX.mono (fun _ h => h.tsum_eq)
  have he := (condExp_congr_ae (m := ℱ n) hx).symm.trans (condExp_tsum (m := ℱ n) hA hh)
  have hlin (k) : μ[A k | ℱ n] =ᵐ[μ] fun ω => dyadicMass k * (μ[Z k | ℱ n]) ω :=
    condExp_smul (μ := μ) (dyadicMass k) (Z k) (ℱ n)
  have hzi k : Integrable (Z k) μ :=
    (integrable_const C).mono' (hm k) (Filter.Eventually.of_forall fun ω => le_of_eq (hz k ω))
  have hb (k) : ∀ᵐ ω ∂μ, |(μ[Z k | ℱ n]) ω|≤C :=
    condExp_abs_le (hzi k) (fun ω => (hz k ω).le) n
  filter_upwards [he,ae_all_iff.mpr hlin,ae_all_iff.mpr hb] with ω hw hz' hb'
  have hsum : Summable (fun k => dyadicMass k * (μ[Z k | ℱ n]) ω) :=
    hs.summable.of_norm_bounded fun k => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (dyadicMass_nonneg k)]
      exact mul_le_mul_of_nonneg_left (hb' k) (dyadicMass_nonneg k)
  rw [show (μ[X | ℱ n]) ω = ∑' k, dyadicMass k * (μ[Z k | ℱ n]) ω from
    hw.trans (tsum_congr hz')]
  exact hsum.hasSum

/-- A bounded martingale is the dyadic convex combination of the closed
martingales of terminal random variables taking just the two endpoints. -/
theorem bounded_martingale_split {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {C : ℝ} (hC : 0<C) (hb : ∀ n, ∀ᵐ ω ∂μ, |M n ω|≤C) :
    ∃ Z : ℕ → Ω → ℝ,
      (∀ k, StronglyMeasurable[⨆ n, ℱ n] (Z k)) ∧
      (∀ k ω, Z k ω = -C ∨ Z k ω = C) ∧
      (∀ k, Martingale (fun n => μ[Z k | ℱ n]) ℱ μ) ∧
      (∀ k n, ∀ᵐ ω ∂μ, |(μ[Z k | ℱ n]) ω| ≤ C) ∧
      (∀ k, ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[Z k | ℱ n]) ω) atTop (𝓝 (Z k ω))) ∧
      (∀ᵐ ω ∂μ, ∀ n, HasSum (fun k => dyadicMass k * (μ[Z k | ℱ n]) ω) (M n ω)) := by
  obtain ⟨X,hXm,hXb,hXclose⟩ := bounded_terminal hM hC.le hb
  let u := fun ω => (X ω+C)/(2*C)
  have hu : Measurable[⨆ n, ℱ n] u := (hXm.measurable.add_const C).div_const _
  let Z := fun k ω => if bit k (u ω) then C else -C
  have hm (k) : StronglyMeasurable[⨆ n, ℱ n] (Z k) :=
    (measurable_const.ite (hu (measurableSet_bit k)) measurable_const).stronglyMeasurable
  have hz (k ω) : Z k ω= -C ∨ Z k ω=C := by
    cases h : bit k (u ω) <;> simp [Z,h]
  have hab (k ω) : |Z k ω|=C := by
    rcases hz k ω with hh|hh <;> simp [hh,abs_of_pos hC]
  have hle : ⨆ n, ℱ n ≤ m := iSup_le ℱ.le
  have hma (k) := ((hm k).mono hle).aestronglyMeasurable (μ := μ)
  have hint (k) : Integrable (Z k) μ :=
    (integrable_const C).mono' (hma k) (ae_of_all _ fun ω => (hab k ω).le)
  have hex : ∀ᵐ ω ∂μ, HasSum (fun k => dyadicMass k * Z k ω) (X ω) := by
    filter_upwards [hXb] with ω h
    obtain ⟨hlo,hhi⟩ := abs_le.mp h
    have hu0 : 0≤u ω := div_nonneg (by linarith) (by positivity)
    have hu1 : u ω≤1 := (div_le_one (by positivity)).2 (by linarith)
    have hh := ((bitWeight_hasSum hu0 hu1).mul_left (2*C)).sub (dyadicMass_hasSum.mul_right C)
    have hv : 2*C*u ω-1*C=X ω := by dsimp [u]; field_simp; ring
    rw [hv] at hh
    apply hh.congr_fun
    intro k
    cases hb' : bit k (u ω) <;> simp [bitWeight,Z,dyadicMass,hb']
    ring
  refine ⟨Z,hm,hz,(fun k => martingale_condExp (Z k) ℱ μ),
    (fun k n => condExp_abs_le (hint k) (fun ω => (hab k ω).le) n),
    (fun k => (hint k).tendsto_ae_condExp (hm k)),ae_all_iff.mpr ?_⟩
  intro n
  filter_upwards [dyadic_condExp hC.le hma hab hex (ℱ:=ℱ) n,hXclose n] with ω hω he
  rwa [he]

end MO286174
end
end

section
open MeasureTheory Filter
open scoped Topology

namespace MO286174

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}



/-- Any globally endpoint-valued limit forces endpoint convergence even when
the history records only this component, not the whole original martingale. -/
theorem extreme_of_two_endpoint_limit (history : ℕ → MeasurableSpace Ω)
    (X : ℕ → Ω → ℝ) (z : Ω → ℝ) (A B : ℝ)
    (hbound : ∀ m, ∀ᵐ ω ∂μ, A ≤ X m ω ∧ X m ω ≤ B)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (z ω)))
    (hz : ∀ᵐ ω ∂μ, z ω = A ∨ z ω = B) :
    HasExtremeConvergence (μ := μ) history X := by
  intro a b h
  have hs (n : ℕ) : ∀ᵐ ω ∂μ,
      (A ≤ a n ω ∧ b n ω ≤ B) ∧ (a n ω ≤ X (n+1) ω ∧ X (n+1) ω ≤ b n ω) := by
    have hconst : FutureBand (μ := μ) history X n (fun _ => A) (fun _ => B) :=
      ⟨measurable_const, measurable_const, fun m _ => hbound m⟩
    exact ((h n).2 _ _ hconst).and ((h n).1.2.2 (n+1) (Nat.lt_succ_self n))
  filter_upwards [ae_all_iff.mpr hs, hlim, hz] with ω hω hx hωz
  have hshift : Tendsto (fun n => X (n+1) ω) atTop (𝓝 (z ω)) :=
    hx.comp (tendsto_add_atTop_nat 1)
  rcases hωz with hA | hB
  · left
    rw [hA] at hshift
    have ht : Tendsto (fun n => X (n+1) ω - A) atTop (𝓝 0) := by
      simpa using hshift.sub_const A
    exact squeeze_zero (fun n => sub_nonneg.mpr (hω n).2.1)
      (fun n => sub_le_sub_left (hω n).1.1 _) ht
  · right
    rw [hB] at hshift
    have ht : Tendsto (fun n => B - X (n+1) ω) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B)).sub hshift
    exact squeeze_zero (fun n => sub_nonneg.mpr (hω n).2.2)
      (fun n => sub_le_sub_right (hω n).1.2 _) ht

end MO286174
end

section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace MO286174

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m}

def bandLow (C : ℝ) (x : Ω → ℝ) (ω : Ω) : ℝ := if x ω=C then C else -C
def bandHigh (C : ℝ) (x : Ω → ℝ) (ω : Ω) : ℝ := if x ω= -C then -C else C

private theorem cond_const_on {H : MeasurableSpace Ω} (hH : H ≤ m) {s : Set Ω}
    (hs : MeasurableSet[H] s) {f : Ω → ℝ} (hi : Integrable f μ) {c : ℝ}
    (h : ∀ᵐ ω ∂μ, ω∈s → f ω=c) :
    ∀ᵐ ω ∂μ, ω∈s → (μ[f | H]) ω=c := by
  rw [← ae_restrict_iff' (hH _ hs)] at h ⊢
  have hh : (μ.restrict s)[f | H] =ᵐ[μ.restrict s] (μ.restrict s)[fun _ => c | H] :=
    condExp_congr_ae h
  rw [condExp_const hH] at hh
  exact (condExp_restrict_ae_eq_restrict hH hs hi).symm.trans hh

private theorem terminal_const_on {H : MeasurableSpace Ω} (hH : H ≤ m) {s : Set Ω}
    (hs : MeasurableSet[H] s) {f : Ω → ℝ} (hi : Integrable f μ) {c : ℝ}
    (hside : (∀ᵐ ω ∂μ, f ω≤c) ∨ (∀ᵐ ω ∂μ, c≤f ω))
    (h : ∀ᵐ ω ∂μ, ω∈s → (μ[f | H]) ω=c) :
    ∀ᵐ ω ∂μ, ω∈s → f ω=c := by
  rw [← ae_restrict_iff' (hH _ hs)] at h ⊢
  have he : (∫ ω in s, f ω ∂μ)=∫ _ in s, c ∂μ :=
    (setIntegral_condExp hH hi hs).symm.trans (integral_congr_ae h)
  rcases hside with hl|hr
  · exact (integral_eq_iff_of_ae_le hi.restrict (integrable_const c) (ae_restrict_of_ae hl)).mp he
  · exact ((integral_eq_iff_of_ae_le (integrable_const c) hi.restrict
      (ae_restrict_of_ae hr)).mp he.symm).symm

private theorem absorbed {X : ℕ → Ω → ℝ} (hM : Martingale X ℱ μ) {n j : ℕ}
    (hj : n≤j) {c : ℝ} (hside : (∀ᵐ ω ∂μ, X j ω≤c) ∨ (∀ᵐ ω ∂μ, c≤X j ω)) :
    ∀ᵐ ω ∂μ, X n ω=c → X j ω=c := by
  apply terminal_const_on (s:={ω | X n ω=c}) (ℱ.le n)
    (measurableSet_eq_fun (hM.stronglyMeasurable n).measurable measurable_const) (hM.integrable j) hside
  filter_upwards [hM.condExp_ae_eq hj] with ω hω hx
  exact hω.trans hx

omit [IsProbabilityMeasure μ] in
private theorem band_covers_limit {X : ℕ → Ω → ℝ} {z : Ω → ℝ}
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n=>X n ω) atTop (𝓝 (z ω))) {n}
    {a b : Ω → ℝ} (h : ∀ j : ℕ, n<j → ∀ᵐ ω ∂μ, a ω≤X j ω ∧ X j ω≤b ω) :
    ∀ᵐ ω ∂μ, a ω≤z ω ∧ z ω≤b ω := by
  have hall (j : ℕ) : ∀ᵐ ω ∂μ, n<j → a ω≤X j ω ∧ X j ω≤b ω := by
    by_cases hn : n<j
    · exact (h j hn).mono (fun _ h _ => h)
    · simp [hn]
  filter_upwards [ht,ae_all_iff.mpr hall] with ω hω hh
  have he := (eventually_gt_atTop n).mono (fun j hj => hh j hj)
  exact ⟨ge_of_tendsto hω (he.mono (fun _ hh => hh.1)),le_of_tendsto hω (he.mono (fun _ hh => hh.2))⟩

private theorem least_band_with_history {X : ℕ → Ω → ℝ} (hM : Martingale X ℱ μ)
    {C : ℝ} (hb : ∀ n, ∀ᵐ ω ∂μ, |X n ω|≤C)
    {Z : Ω → ℝ} (hZi : Integrable Z μ) (hz : ∀ᵐ ω ∂μ, Z ω= -C ∨ Z ω=C)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    (hclose : ∀ n, X n =ᵐ[μ] μ[Z | ℱ n])
    (hist : ℕ → MeasurableSpace Ω) (hsub : ∀ n, hist n≤ℱ n)
    (hmeas : ∀ n, Measurable[hist n] (X n)) (n : ℕ) :
    LeastFutureBand (μ:=μ) hist X n (bandLow C (X n)) (bandHigh C (X n)) := by
  constructor
  · refine ⟨measurable_const.ite (measurableSet_eq_fun (hmeas n) measurable_const) measurable_const,
      measurable_const.ite (measurableSet_eq_fun (hmeas n) measurable_const) measurable_const,?_⟩
    intro j hj
    have hu := absorbed hM hj.le (c:=C) (.inl ((hb j).mono (fun _ hh => (abs_le.mp hh).2)))
    have hl := absorbed hM hj.le (c:= -C) (.inr ((hb j).mono (fun _ hh => (abs_le.mp hh).1)))
    filter_upwards [hu,hl,hb j] with ω hu hl hω
    obtain ⟨hx,hy⟩ := abs_le.mp hω
    constructor
    · unfold bandLow
      split_ifs with hh
      · exact (hu hh).ge
      · exact hx
    · unfold bandHigh
      split_ifs with hh
      · exact (hl hh).le
      · exact hy
  · intro a b ha
    have hlim := band_covers_limit ht ha.2.2
    have hs : MeasurableSet[ℱ n] {ω | -C<a ω} :=
      hsub n _ (measurableSet_lt measurable_const ha.1)
    have ht' : MeasurableSet[ℱ n] {ω | b ω<C} :=
      hsub n _ (measurableSet_lt ha.2.1 measurable_const)
    have he : ∀ᵐ ω ∂μ, ω∈{ω | -C<a ω} → Z ω=C := by
      filter_upwards [hlim,hz] with ω hb hz hω
      change -C<a ω at hω
      rcases hz with hz|hz <;> grind
    have he' : ∀ᵐ ω ∂μ, ω∈{ω | b ω<C} → Z ω= -C := by
      filter_upwards [hlim,hz] with ω hb hz hω
      change b ω<C at hω
      rcases hz with hz|hz <;> grind
    filter_upwards [cond_const_on (ℱ.le n) hs hZi he, cond_const_on (ℱ.le n) ht' hZi he',
      hclose n,ha.2.2 (n+1) (by omega),hb (n+1)] with ω h1 h2 h3 h4 h5
    obtain ⟨hx,hy⟩ := abs_le.mp h5
    change (-C<a ω → (μ[Z | ℱ n]) ω=C) at h1
    change (b ω<C → (μ[Z | ℱ n]) ω= -C) at h2
    unfold bandLow bandHigh
    constructor <;> split_ifs <;> grind

theorem least_band_natural {X : ℕ → Ω → ℝ} (hM : Martingale X ℱ μ)
    {C : ℝ} (hC : 0≤C) (hb : ∀ n, ∀ᵐ ω ∂μ, |X n ω|≤C)
    {z : Ω → ℝ} (hz : ∀ᵐ ω ∂μ, z ω= -C ∨ z ω=C)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (z ω))) (n : ℕ) :
    LeastFutureBand (μ:=μ)
      (Filtration.natural X (fun i => (hM.stronglyMeasurable i).mono (ℱ.le i))) X n
      (bandLow C (X n)) (bandHigh C (X n)) := by
  let Z := ℱ.limitProcess X μ
  have hui := bounded_uniformIntegrable hM hC hb
  have hl := hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui
  have he : Z =ᵐ[μ] z := (hl.and ht).mono (fun _ h => tendsto_nhds_unique h.1 h.2)
  have hz' : ∀ᵐ ω ∂μ, Z ω= -C ∨ Z ω=C := (he.and hz).mono (fun _ h => h.1.symm ▸ h.2)
  have hi : Integrable Z μ := (integrable_const C).mono'
    Filtration.stronglyMeasurable_limit_process'.aestronglyMeasurable
      (hz'.mono fun ω h => by rcases h with h|h <;> simp [h,Real.norm_eq_abs,abs_of_nonneg hC])
  apply least_band_with_history hM hb hi hz' hl (hM.ae_eq_condExp_limitProcess hui)
  · intro j
    apply iSup₂_le
    intro k hk
    exact (hM.stronglyMeasurable k).measurable.comap_le.trans (ℱ.mono hk)
  · exact fun j => (Filtration.stronglyAdapted_natural (u:=X) (β:=fun _ => ℝ)
      (fun i => (hM.stronglyMeasurable i).mono (ℱ.le i)) j).measurable

theorem least_band_observed {X : ℕ → Ω → ℝ} (hM : Martingale X ℱ μ)
    {C : ℝ} (hC : 0≤C) (hb : ∀ n, ∀ᵐ ω ∂μ, |X n ω|≤C)
    {z : Ω → ℝ} (hz : ∀ᵐ ω ∂μ, z ω= -C ∨ z ω=C)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (z ω))) (n : ℕ) :
    LeastFutureBand (μ:=μ) (observedHistory X) X n (bandLow C (X n)) (bandHigh C (X n)) :=
  least_band_natural hM hC hb hz ht n

end MO286174
end
end

section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace MO286174

/-- The discrete mixing distribution assigns label k the mass 2^(-k-1). -/
def dyadicLaw : Measure ℕ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (dyadicMass k) • Measure.dirac k

instance dyadicLaw_probability : IsProbabilityMeasure dyadicLaw := by
  constructor
  unfold dyadicLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg dyadicMass_nonneg dyadicMass_hasSum.summable,
    dyadicMass_hasSum.tsum_eq, ENNReal.ofReal_one]

theorem integral_dyadicLaw (f : ℕ → ℝ) :
    ∫ k, f k ∂dyadicLaw = ∑' k, dyadicMass k * f k := by
  unfold dyadicLaw
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal, dyadicMass_nonneg]

theorem joint_of_slices {Ω : Type*} (s : MeasurableSpace Ω) (g : ℕ → Ω → ℝ)
    (hg : ∀ k, Measurable[s] (g k)) : JointStageMeasurable s g := by
  let : MeasurableSpace Ω := s
  exact measurable_from_prod_countable_right hg

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m}

/-- Choose everywhere bounded versions of the martingales. -/
theorem bounded_versions {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ)
    {C : ℝ} (hC : 0 < C) (hb : ∀ n, ∀ᵐ ω ∂μ, |M n ω| ≤ C) :
    ∃ (Z : ℕ → Ω → ℝ) (N : ℕ → ℕ → Ω → ℝ),
      (∀ k ω, Z k ω = -C ∨ Z k ω = C) ∧
      (∀ k, Martingale (N k) ℱ μ) ∧
      (∀ k n ω, |N k n ω| ≤ C) ∧
      (∀ k, ∀ᵐ ω ∂μ, Tendsto (fun n => N k n ω) atTop (𝓝 (Z k ω))) ∧
      (∀ᵐ ω ∂μ, ∀ n, HasSum (fun k => dyadicMass k * N k n ω) (M n ω)) := by
  obtain ⟨Z, _, hZ, hm, hbound, ht, hsum⟩ := bounded_martingale_split hM hC hb
  let N := fun k n ω => max (-C) (min C ((μ[Z k | ℱ n]) ω))
  have heq (k n : ℕ) : μ[Z k | ℱ n] =ᵐ[μ] N k n := by
    filter_upwards [hbound k n] with ω hw
    obtain ⟨hl,hu⟩ := abs_le.mp hw
    simp [N, min_eq_right hu, max_eq_right hl]
  have had (k : ℕ) : StronglyAdapted ℱ (N k) := by
    intro n
    exact (measurable_const.max (measurable_const.min ((hm k).1 n).measurable)).stronglyMeasurable
  refine ⟨Z,N,hZ,fun k => (hm k).congr (had k) (heq k),?_,?_,?_⟩
  · intro k n ω
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  · intro k
    filter_upwards [ae_all_iff.mpr (heq k), ht k] with ω hw hx
    exact hx.congr' (Eventually.of_forall hw)
  · have hevery : ∀ᵐ ω ∂μ, ∀ k n, (μ[Z k | ℱ n]) ω = N k n ω :=
      ae_all_iff.mpr fun k => ae_all_iff.mpr (heq k)
    filter_upwards [hevery, hsum] with ω hw hs n
    exact (hs n).congr_fun (fun k => congrArg (dyadicMass k * ·) (hw k n).symm)

end MO286174
end
end

section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace MO286174

/-- Every bounded real martingale is countably extremely decomposable, on
the original filtration and with the same positive uniform bound. -/
theorem decomposable_of_bounded {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
    (M : ℕ → Ω → ℝ) (C : ℝ) (hC : 0 < C) (hM : Martingale M ℱ μ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, |M n ω| ≤ C) : CountablyExtremeDecomposable μ ℱ M C := by
  obtain ⟨Z, N, hZ, hm, hbound, ht, hsum⟩ := bounded_versions hM hC hb
  have hba k n : ∀ᵐ ω ∂μ, |N k n ω| ≤ C := ae_of_all _ (hbound k n)
  have hend k : ∀ᵐ ω ∂μ, Z k ω = -C ∨ Z k ω = C := ae_of_all _ (hZ k)
  refine ⟨dyadicLaw, N, inferInstance, hbound, ?_, hm, ?_, ?_, ?_⟩
  · exact fun n => joint_of_slices (ℱ n) _ (fun k => ((hm k).1 n).measurable)
  · exact fun k n => ⟨_, _, least_band_observed (hm k) hC.le (hba k) (hend k) (ht k) n⟩
  · intro k
    apply extreme_of_two_endpoint_limit _ _ (Z k) (-C) C
      (fun n => (hba k n).mono (fun _ h => abs_le.mp h)) (ht k) (hend k)
  · filter_upwards [hsum] with ω hw n
    rw [integral_dyadicLaw]
    exact (hw n).tsum_eq.symm

end MO286174
end
end

section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
open Classical
namespace MO286174.Delayed

abbrev Ω := ℕ × Bool

noncomputable def law (p : unitInterval) : Measure Ω :=
  (geometricMeasure p).prod (PMF.uniformOfFintype Bool).toMeasure

instance (p : unitInterval) : IsProbabilityMeasure (law p) := by
  unfold law; infer_instance

def value (n : ℕ) (ω : Ω) : ℝ :=
  if 0 < ω.1 ∧ ω.1 ≤ n then (if ω.2 then 1 else -1) else 0

theorem value_sm (n : ℕ) : StronglyMeasurable (value n) :=
  (measurable_of_countable _).stronglyMeasurable

noncomputable def history := Filtration.natural value value_sm

theorem adapted : StronglyAdapted history value :=
  Filtration.stronglyAdapted_natural value_sm

theorem bounded (n : ℕ) (ω : Ω) : |value n ω|≤1 := by
  rcases ω with ⟨j,b⟩
  unfold value
  split <;> cases b <;> norm_num

theorem atom (p : unitInterval) (hp₀ : p≠0) (j : ℕ) (b : Bool) :
    law p {(j,b)} = ENNReal.ofReal ((1-(p:ℝ))^j*p) * (2:ℝ≥0∞)⁻¹ := by
  rw [law,← singleton_prod_singleton,Measure.prod_prod,geometricMeasure_singleton hp₀,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply]
  norm_num

private theorem pointwise {p : unitInterval} (hp₀ : p≠0) (hp₁ : p≠1)
    {P : Ω → Prop} (h : ∀ᵐ ω ∂law p, P ω) (w : Ω) : P w := by
  by_contra hn
  have hz := measure_mono_null (singleton_subset_iff.mpr (show w ∈ {x | ¬P x} from hn)) (ae_iff.mp h)
  rcases w with ⟨j,b⟩
  rw [atom p hp₀ j b] at hz
  have ha := geometricMeasure_pos hp₀ hp₁ j
  exact (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr ha) (by norm_num)) hz

private theorem same_mem {n : ℕ} {s : Set Ω} (hs : MeasurableSet[history n] s)
    {u v : Ω} (h : ∀ i≤n, value i u = value i v) : u∈s ↔ v∈s := by
  change MeasurableSet[(Filtration.natural value value_sm) n] s at hs
  rw [Filtration.natural_eq_comap] at hs
  obtain ⟨t,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have he : (fun i : Set.Iic n => value i u) = fun i : Set.Iic n => value i v :=
    funext fun i => h i i.property
  exact congrArg (· ∈ t) he |>.to_iff

private theorem same_value {n : ℕ} {f : Ω → ℝ} (hf : Measurable[history n] f)
    {u v : Ω} (h : ∀ i≤n, value i u = value i v) : f u = f v := by
  have h' := (same_mem (hf (measurableSet_singleton (f u))) h).mp
    (show u ∈ f ⁻¹' {f u} from rfl)
  exact h'.symm

private theorem new_same (n : ℕ) (b c : Bool) :
    ∀ i≤n, value i (n+1,b)=value i (n+1,c) := by
  intro i hi; simp [value,not_lt_of_ge hi]

noncomputable def spike (w : Ω) : Ω → ℝ := ({w} : Set Ω).indicator (fun _ => 1)

private theorem one_step (n : ℕ) :
    value (n+1) = fun w => value n w + (spike (n+1,true) w - spike (n+1,false) w) := by
  funext w
  rcases w with ⟨j,b⟩
  by_cases hj : j=n+1
  · subst j; cases b <;> simp [value,spike]
  · have hle : j≤n+1 ↔ j≤n := by omega
    cases b <;> simp [value,spike,hj,hle]

private theorem spike_integral (p : unitInterval) (s : Set Ω) (w : Ω) :
    ∫ x in s, spike w x ∂law p = if w∈s then (law p).real {w} else 0 := by
  classical
  change (∫ x, (({w} : Set Ω).indicator (1 : Ω → ℝ)) x ∂(law p).restrict s) = _
  rw [integral_indicator_one (measurableSet_singleton w),
    measureReal_restrict_apply (measurableSet_singleton w)]
  by_cases h : w∈s <;> simp [h]

theorem martingale (p : unitInterval) (hp₀ : p≠0) : Martingale value history (law p) := by
  classical
  have hint (n) : Integrable (value n) (law p) :=
    (integrable_const (1:ℝ)).mono' (value_sm n).aestronglyMeasurable (ae_of_all _ (bounded n))
  apply martingale_of_setIntegral_eq_succ adapted hint
  intro n s hs
  have hsp (w : Ω) : Integrable (spike w) (law p) :=
    (integrable_const (1:ℝ)).indicator (measurableSet_singleton w)
  have he := same_mem hs (new_same n true false)
  have hm : (law p).real {(n+1,true)} = (law p).real {(n+1,false)} := by
    simp only [measureReal_def,atom p hp₀]
  rw [one_step n]
  change _ = ∫ w in s, value n w + (spike (n+1,true) - spike (n+1,false)) w ∂law p
  rw [integral_add (hint n).integrableOn ((hsp (n+1,true)).sub (hsp (n+1,false))).integrableOn]
  change _ = _ + ∫ w in s, spike (n+1,true) w - spike (n+1,false) w ∂law p
  rw [integral_sub (hsp _).integrableOn (hsp _).integrableOn,spike_integral,spike_integral,he,hm]
  ring

noncomputable def lower (n : ℕ) (w : Ω) : ℝ := if value n w=0 then -1 else value n w
noncomputable def upper (n : ℕ) (w : Ω) : ℝ := if value n w=0 then 1 else value n w

private theorem stays {n m : ℕ} {w : Ω} (h : value n w ≠ 0) (hm : n ≤ m) :
    value m w=value n w := by
  by_cases hr : 0 < w.1 ∧ w.1 ≤ n
  · simp [value,hr,show 0 < w.1 ∧ w.1 ≤ m from ⟨hr.1,hr.2.trans hm⟩]
  · simp [value,hr] at h

private theorem before {n : ℕ} {w : Ω} (h : value n w=0) (b : Bool) :
    ∀ i≤n, value i w=value i (n+1,b) := by
  intro i hi
  have hw : value i w=0 := by by_contra hn; exact hn ((stays hn hi).symm.trans h)
  rw [hw]
  simp [value,not_lt_of_ge hi]

theorem least (p : unitInterval) (hp₀ : p≠0) (hp₁ : p≠1) (n : ℕ) :
    LeastFutureBand (μ:=law p) history value n (lower n) (upper n) := by
  have hx := (adapted n).measurable
  have hs := measurableSet_eq_fun hx (measurable_const (a:=(0:ℝ)))
  constructor
  · refine ⟨measurable_const.ite hs hx,measurable_const.ite hs hx,?_⟩
    intro m hm; apply ae_of_all; intro w
    by_cases h : value n w=0
    · simpa [lower,upper,h] using abs_le.mp (bounded m w)
    · simp [lower,upper,h,stays h hm.le]
  · intro c d hcd; apply ae_of_all; intro w
    have HB := pointwise hp₀ hp₁ (hcd.2.2 (n+1) (Nat.lt_succ_self n))
    by_cases h : value n w=0
    · have hc := same_value hcd.1 (before h false)
      have hd := same_value hcd.2.1 (before h true)
      simp only [lower,upper,h,if_true,hc,hd]
      exact ⟨by simpa [value] using (HB (n+1,false)).1,
        by simpa [value] using (HB (n+1,true)).2⟩
    · simpa [lower,upper,h,stays h (Nat.le_succ n)] using HB w

theorem not_extreme (p : unitInterval) (hp₀ : p≠0) (hp₁ : p≠1) :
    ¬ HasExtremeConvergence (μ:=law p) history value := by
  intro h
  have bad := pointwise hp₀ hp₁ (h lower upper (least p hp₀ hp₁)) (0,false)
  simp [value,lower,upper,tendsto_const_nhds_iff] at bad

/-- Exact failure probability for the displayed endpoints; they are least when 0 < p < 1. -/
theorem failure_measure (p : unitInterval) (hp₀ : p≠0) :
    law p {w | ¬(Tendsto (fun n => value (n+1) w - lower n w) atTop (𝓝 0) ∨
      Tendsto (fun n => upper n w - value (n+1) w) atTop (𝓝 0))} = ENNReal.ofReal p := by
  have hset : {w | ¬(Tendsto (fun n => value (n+1) w-lower n w) atTop (𝓝 0) ∨
      Tendsto (fun n => upper n w-value (n+1) w) atTop (𝓝 0))} =
      (({0} : Set ℕ) ×ˢ (Set.univ : Set Bool)) := by
    ext ⟨j,b⟩
    cases j with
    | zero => simp [value,lower,upper,tendsto_const_nhds_iff]
    | succ j =>
      have h : ∀ᶠ n : ℕ in atTop, (0:ℝ) = value (n+1) (j+1,b)-lower n (j+1,b) := by
        filter_upwards [eventually_ge_atTop (j+1)] with n hn
        have hn' : j+1 ≤ n+1 := by omega
        cases b <;> simp [lower,value,hn,hn']
      have hlim := (tendsto_const_nhds (x:=(0:ℝ))).congr' h
      simp [hlim]
  rw [hset,law,Measure.prod_prod,measure_univ,mul_one,geometricMeasure_singleton hp₀]
  simp

end MO286174.Delayed
end

section
open MeasureTheory
namespace MO286174



theorem bounded_counterexample : HasBoundedCounterexample := by
  let p : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have h₀ : p ≠ 0 := by intro he; have := congrArg Subtype.val he; norm_num [p] at this
  have h₁ : p ≠ 1 := by intro he; have := congrArg Subtype.val he; norm_num [p] at this
  exact ⟨Delayed.law p, Delayed.value, Delayed.value_sm, inferInstance, Delayed.bounded,
    Delayed.martingale p h₀, Delayed.not_extreme p h₀ h₁⟩

end MO286174
end

section
open MeasureTheory
namespace MO286174

/-- The mass of labels k ≥ r is exactly 2⁻ʳ. -/
theorem dyadic_tail_mass (r : ℕ) :
    HasSum (fun k => dyadicMass (k+r)) (((2:ℝ)⁻¹)^r) := by
  have h := dyadicMass_hasSum.mul_right (((2:ℝ)⁻¹)^r)
  rw [one_mul] at h
  apply h.congr_fun
  intro k
  simp only [dyadicMass,show k+r+1=(k+1)+r by omega,pow_add]

theorem truncation_error {f : ℕ → ℝ} {x C : ℝ}
    (hb : ∀ k, |f k|≤C) (hs : HasSum (fun k => dyadicMass k * f k) x) (r : ℕ) :
    |x - ∑ k ∈ Finset.range r, dyadicMass k * f k| ≤ C*((2:ℝ)⁻¹)^r := by
  have hr := (hasSum_nat_add_iff' r).mpr hs
  have hbnd := (dyadic_tail_mass r).mul_right C
  rw [mul_comm C]
  apply abs_le.mpr
  constructor
  · apply hasSum_le _ hbnd.neg hr
    intro k
    simpa [mul_neg] using mul_le_mul_of_nonneg_left (abs_le.mp (hb (k+r))).1
      (dyadicMass_nonneg (k+r))
  · exact hasSum_le (fun k => mul_le_mul_of_nonneg_left (abs_le.mp (hb (k+r))).2
      (dyadicMass_nonneg (k+r))) hr hbnd

/-- A single full-measure set works simultaneously for every time and truncation. -/
theorem uniform_truncation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ → Ω → ℝ} {N : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hb : ∀ k n ω, |N k n ω| ≤ C)
    (hs : ∀ᵐ ω ∂μ, ∀ n, HasSum (fun k => dyadicMass k*N k n ω) (M n ω)) :
    ∀ᵐ ω ∂μ, ∀ n r, |M n ω - ∑ k ∈ Finset.range r, dyadicMass k*N k n ω| ≤
      C*((2:ℝ)⁻¹)^r := by
  filter_upwards [hs] with ω hw n r
  exact truncation_error (fun k => hb k n ω) (hw n) r

/-- The N+1 equally spaced test values on [-C,C]. -/
noncomputable def testValue (C : ℝ) (N : ℕ) (i : Fin (N+1)) : ℝ :=
  -C + 2*(C/N)*i.val

theorem testValue_mem {C : ℝ} (hC : 0≤C) {N : ℕ} (hN : 0<N) (i : Fin (N+1)) :
    testValue C N i ∈ Set.Icc (-C) C := by
  have hi : (i.val:ℝ)≤N := by exact_mod_cast (show i.val ≤ N by omega)
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have h0 : 0≤2*(C/N) := by positivity
  have hx := mul_le_mul_of_nonneg_left hi h0
  have he : (2*(C/N))*(N:ℝ)=2*C := by field_simp
  rw [he] at hx
  exact ⟨by unfold testValue; linarith [mul_nonneg h0 (Nat.cast_nonneg i.val : 0≤(i.val:ℝ))],
    by unfold testValue; linarith⟩

/-- No set with at most N real reconstruction values covers the grid at radius < C/N. -/
theorem finite_grid_lower {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0≤C) {N : ℕ}
    (hc : Fintype.card ι ≤ N) (center : ι → ℝ) :
    ∃ i : Fin (N+1), ∀ j : ι, C/(N:ℝ) ≤ |testValue C N i-center j| := by
  classical
  by_contra! h
  choose next close using h
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt next
    (by simpa using (Nat.lt_succ_of_le hc))
  have sep (a b : Fin (N+1)) (hab : a<b) (heq : next a = next b) : False := by
    have hn : a.val+1 ≤ b.val := hab
    have hr : (a.val:ℝ)+1 ≤ (b.val:ℝ) := by exact_mod_cast hn
    have hd : 0 ≤ 2*(C/N) := by positivity
    have ha := (abs_lt.mp (close a)).1
    have hb := (abs_lt.mp (close b)).2
    rw [heq] at ha
    unfold testValue at ha hb
    linarith [mul_le_mul_of_nonneg_left hr hd]
  rcases lt_or_gt_of_ne hij with hij|hji
  · exact sep i j hij he
  · exact sep j i hji he.symm

/-- This applies to every decoder of r terminal two-valued components,
including nonlinear decoders and all possible choices of their coefficients. -/
theorem binary_grid_lower {C : ℝ} (hC : 0≤C) (r : ℕ) (decode : (Fin r → Bool) → ℝ) :
    ∃ i : Fin (2^r+1), testValue C (2^r) i ∈ Set.Icc (-C) C ∧
      ∀ word : Fin r → Bool, C*((2:ℝ)⁻¹)^r ≤ |testValue C (2^r) i-decode word| := by
  obtain ⟨i,hi⟩ := finite_grid_lower (N:=2^r) hC (by simp) decode
  refine ⟨i,testValue_mem hC (by positivity) _,?_⟩
  simpa [div_eq_mul_inv] using hi

end MO286174
end

section
open MeasureTheory Filter
open scoped Topology
namespace MO286174

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m} {M : ℕ → Ω → ℝ}

def TerminalBand (H : ℕ → MeasurableSpace Ω) (z : Ω → ℝ)
    (n : ℕ) (a b : Ω → ℝ) : Prop :=
  Measurable[H n] a ∧ Measurable[H n] b ∧ ∀ᵐ ω ∂μ, a ω ≤ z ω ∧ z ω ≤ b ω

def LeastTerminalBand (H : ℕ → MeasurableSpace Ω) (z : Ω → ℝ)
    (n : ℕ) (a b : Ω → ℝ) : Prop :=
  TerminalBand (μ:=μ) H z n a b ∧ ∀ c d, TerminalBand (μ:=μ) H z n c d →
    ∀ᵐ ω ∂μ, c ω ≤ a ω ∧ b ω ≤ d ω

/-- No integrability is assumed of the proposed endpoints.  On the return
implication the endpoints can be clipped on the exterior side before conditioning. -/
theorem futureBand_iff_terminal (hM : Martingale M ℱ μ) {C : ℝ} (hC : 0≤C)
    (hb : ∀ n, ∀ᵐ ω ∂μ, |M n ω| ≤ C) (n : ℕ) (a b : Ω → ℝ) :
    FutureBand (μ:=μ) (observedHistory M) M n a b ↔
      TerminalBand (μ:=μ) (observedHistory M) (ℱ.limitProcess M μ) n a b := by
  let z := ℱ.limitProcess M μ
  have hu := bounded_uniformIntegrable hM hC hb
  have ht := hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hu
  have hz : ∀ᵐ ω ∂μ, |z ω|≤C := by
    filter_upwards [ht,ae_all_iff.mpr hb] with ω hw hall
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp hw) hall
  have hzi : Integrable z μ :=
    (integrable_const C).mono' Filtration.stronglyMeasurable_limit_process'.aestronglyMeasurable hz
  have hinc : observedHistory M n ≤ ℱ n := by
    apply iSup₂_le
    intro k hk
    exact (hM.stronglyMeasurable k).measurable.comap_le.trans (ℱ.mono hk)
  constructor
  · rintro ⟨ha,hd,hcover⟩
    refine ⟨ha,hd,?_⟩
    have hall (k : ℕ) := hcover (k+(n+1)) (by omega)
    filter_upwards [ht,ae_all_iff.mpr hall] with ω hw hω
    have hshift := hw.comp (tendsto_add_atTop_nat (n+1))
    exact ⟨ge_of_tendsto' hshift (fun k => (hω k).1),le_of_tendsto' hshift (fun k => (hω k).2)⟩
  · rintro ⟨ha,hd,hcover⟩
    refine ⟨ha,hd,?_⟩
    intro j hj
    let l (ω : Ω) := max (-C) (a ω)
    let u (ω : Ω) := min C (b ω)
    have hac : Measurable[ℱ j] a := ha.mono (hinc.trans (ℱ.mono hj.le)) le_rfl
    have hdc : Measurable[ℱ j] b := hd.mono (hinc.trans (ℱ.mono hj.le)) le_rfl
    have hlm : StronglyMeasurable[ℱ j] l := (measurable_const.max hac).stronglyMeasurable
    have hum : StronglyMeasurable[ℱ j] u := (measurable_const.min hdc).stronglyMeasurable
    have hbr : ∀ᵐ ω ∂μ, (-C ≤ l ω ∧ l ω ≤ z ω) ∧ (z ω ≤ u ω ∧ u ω ≤ C) := by
      filter_upwards [hz,hcover] with ω hw hh
      obtain ⟨h0,h1⟩ := abs_le.mp hw
      exact ⟨⟨le_max_left _ _,max_le h0 hh.1⟩,le_min h1 hh.2,min_le_left _ _⟩
    have hli : Integrable l μ := (integrable_const C).mono'
      ((hlm.mono (ℱ.le j)).aestronglyMeasurable) (by
        filter_upwards [hbr,hz] with ω h1 h2
        exact abs_le.mpr ⟨h1.1.1,h1.1.2.trans (abs_le.mp h2).2⟩)
    have hui : Integrable u μ := (integrable_const C).mono'
      ((hum.mono (ℱ.le j)).aestronglyMeasurable) (by
        filter_upwards [hbr,hz] with ω h1 h2
        exact abs_le.mpr ⟨(abs_le.mp h2).1.trans h1.2.1,h1.2.2⟩)
    have hlow := condExp_mono (m:=ℱ j) hli hzi (hbr.mono (fun _ h => h.1.2))
    have hhigh := condExp_mono (m:=ℱ j) hzi hui (hbr.mono (fun _ h => h.2.1))
    rw [condExp_of_stronglyMeasurable (ℱ.le j) hlm hli] at hlow
    rw [condExp_of_stronglyMeasurable (ℱ.le j) hum hui] at hhigh
    filter_upwards [hlow,hhigh,hM.ae_eq_condExp_limitProcess hu j] with ω h₀ h₁ he
    rw [he]
    exact ⟨(le_max_right _ _).trans h₀,h₁.trans (min_le_right _ _)⟩

theorem leastFutureBand_iff_terminal (hM : Martingale M ℱ μ) {C : ℝ} (hC : 0≤C)
    (hb : ∀ n, ∀ᵐ ω ∂μ, |M n ω| ≤ C) (n : ℕ) (a b : Ω → ℝ) :
    LeastFutureBand (μ:=μ) (observedHistory M) M n a b ↔
      LeastTerminalBand (μ:=μ) (observedHistory M) (ℱ.limitProcess M μ) n a b := by
  simp only [LeastFutureBand,LeastTerminalBand,futureBand_iff_terminal hM hC hb]

omit [IsProbabilityMeasure μ] in
theorem terminalBand_iff_contains_least {H : ℕ → MeasurableSpace Ω} {z : Ω → ℝ}
    {n : ℕ} {l u a b : Ω → ℝ} (h : LeastTerminalBand (μ:=μ) H z n l u)
    (ha : Measurable[H n] a) (hb : Measurable[H n] b) :
    TerminalBand (μ:=μ) H z n a b ↔ ∀ᵐ ω ∂μ, a ω ≤ l ω ∧ u ω ≤ b ω := by
  refine ⟨h.2 a b,fun he => ⟨ha,hb,?_⟩⟩
  filter_upwards [he,h.1.2.2] with ω hw hz
  exact ⟨hw.1.trans hz.1,hz.2.trans hw.2⟩

omit [IsProbabilityMeasure μ] in
theorem observed_band_nested {a b : ℕ → Ω → ℝ}
    (h : ∀ n, LeastFutureBand (μ:=μ) (observedHistory M) M n (a n) (b n)) :
    ∀ᵐ ω ∂μ, Monotone (fun n => a n ω) ∧ Antitone (fun n => b n ω) := by
  have hs (i j : ℕ) : ∀ᵐ ω ∂μ, i≤j → a i ω≤a j ω ∧ b j ω≤b i ω := by
    by_cases hij : i≤j
    · have hinc : observedHistory M i ≤ observedHistory M j :=
        biSup_mono (fun _ h => h.trans hij)
      have hh := (h i).1
      have hj := (h j).2 _ _ ⟨hh.1.mono hinc le_rfl,hh.2.1.mono hinc le_rfl,
        fun k hk => hh.2.2 k (hij.trans_lt hk)⟩
      exact hj.mono (fun _ hw _ => hw)
    · simp [hij]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hs i)] with ω hw
  exact ⟨fun i j hij => (hw i j hij).1, fun i j hij => (hw i j hij).2⟩

/-- Almost surely the two gap limits are the distances from the martingale
limit to the boundaries of the nested intersection. -/
theorem endpoint_path_iff (hM : Martingale M ℱ μ) {C : ℝ} (hC : 0≤C)
    (hb : ∀ n, ∀ᵐ ω ∂μ, |M n ω|≤C) {a b : ℕ → Ω → ℝ}
    (h : ∀ n, LeastFutureBand (μ:=μ) (observedHistory M) M n (a n) (b n)) :
    ∀ᵐ ω ∂μ, (Tendsto (fun n => M (n+1) ω-a n ω) atTop (𝓝 0) ∨
      Tendsto (fun n => b n ω-M (n+1) ω) atTop (𝓝 0)) ↔
      ℱ.limitProcess M μ ω = ⨆ n, a n ω ∨ ℱ.limitProcess M μ ω = ⨅ n, b n ω := by
  have ht := hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable
    (bounded_uniformIntegrable hM hC hb)
  have hs (n) := ((h n).1.2.2 (n+1) (Nat.lt_succ_self n)).and (hb (n+1))
  filter_upwards [ht,ae_all_iff.mpr hs,observed_band_nested h] with ω hx hw hm
  have hab : BddAbove (Set.range (fun n => a n ω)) :=
    ⟨C,by rintro _ ⟨n,rfl⟩; exact (hw n).1.1.trans (abs_le.mp (hw n).2).2⟩
  have hbb : BddBelow (Set.range (fun n => b n ω)) :=
    ⟨-C,by rintro _ ⟨n,rfl⟩; exact (abs_le.mp (hw n).2).1.trans (hw n).1.2⟩
  have hshift := hx.comp (tendsto_add_atTop_nat 1)
  have hl := hshift.sub (tendsto_atTop_ciSup hm.1 hab)
  have hu := (tendsto_atTop_ciInf hm.2 hbb).sub hshift
  constructor
  · rintro (hz|hz)
    · exact Or.inl (sub_eq_zero.mp (tendsto_nhds_unique hl hz))
    · exact Or.inr (sub_eq_zero.mp (tendsto_nhds_unique hu hz)).symm
  · rintro (hz|hz)
    · exact Or.inl (by simpa [hz] using hl)
    · exact Or.inr (by simpa [hz] using hu)

/-- The criterion does not depend on the chosen versions of the least intervals. -/
theorem extreme_iff_terminal_endpoint (hM : Martingale M ℱ μ) {C : ℝ} (hC : 0≤C)
    (hb : ∀ n, ∀ᵐ ω ∂μ, |M n ω|≤C) {a b : ℕ → Ω → ℝ}
    (h : ∀ n, LeastFutureBand (μ:=μ) (observedHistory M) M n (a n) (b n)) :
    HasExtremeConvergence (μ:=μ) (observedHistory M) M ↔
      ∀ᵐ ω ∂μ, ℱ.limitProcess M μ ω = ⨆ n, a n ω ∨ ℱ.limitProcess M μ ω = ⨅ n, b n ω := by
  have hc := endpoint_path_iff hM hC hb h
  constructor
  · intro he
    filter_upwards [he a b h,hc] with ω hω hi
    exact hi.mp hω
  · intro he a' b' h'
    have hh (n : ℕ) : ∀ᵐ ω ∂μ, a n ω = a' n ω ∧ b n ω = b' n ω := by
      filter_upwards [(h n).2 _ _ (h' n).1,(h' n).2 _ _ (h n).1] with ω h0 h1
      exact ⟨le_antisymm h1.1 h0.1,le_antisymm h0.2 h1.2⟩
    filter_upwards [he,hc,ae_all_iff.mpr hh] with ω heω hcω hω
    simpa only [← fun n => (hω n).1,← fun n => (hω n).2] using hcω.mpr heω

end MO286174
end

section
open Finset MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace MO286174.Polya

/-- The probability of a particular chronological sequence with r red draws. -/
def historyWeight (n r : ℕ) : ℝ :=
  (r.factorial : ℝ) * (n-r).factorial / (n+1).factorial

/-- The urn begins with one ball of each color. -/
def redFraction (n r : ℕ) : ℝ := ((r:ℝ)+1)/(n+2)

theorem historyWeight_pos (n r : ℕ) : 0<historyWeight n r := by
  unfold historyWeight
  positivity

theorem redFraction_mem {n r : ℕ} (hr : r≤n) : 0<redFraction n r ∧ redFraction n r<1 := by
  unfold redFraction
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast (show r+1<n+2 by omega))⟩

theorem step_red (n r : ℕ) : historyWeight (n+1) (r+1) = historyWeight n r * redFraction n r := by
  simp only [historyWeight, redFraction,Nat.add_sub_add_right,
    Nat.factorial_succ r,Nat.factorial_succ (n+1),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hf : ((n+1).factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem step_blue {n r : ℕ} (hr : r≤n) :
    historyWeight (n+1) r = historyWeight n r * (1-redFraction n r) := by
  unfold historyWeight redFraction
  rw [show n+1-r=(n-r)+1 by omega,Nat.factorial_succ (n-r),Nat.factorial_succ (n+1)]
  push_cast [Nat.cast_sub hr]
  have hf : ((n+1).factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem children_add {n r : ℕ} (hr : r≤n) :
    historyWeight (n+1) r + historyWeight (n+1) (r+1) = historyWeight n r := by
  rw [step_red,step_blue hr]; ring

theorem binomial_weight {n r : ℕ} (hr : r≤n) :
    (n.choose r:ℝ)*historyWeight n r=1/(n+1) := by
  have h : (n.choose r:ℝ)*r.factorial*(n-r).factorial=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  rw [historyWeight,Nat.factorial_succ]
  push_cast
  field_simp
  nlinarith

/-- The mass of all histories at any specified grid point is exactly 1/(n+1). -/
theorem uniform_count {n r : ℕ} (hr : r≤n) :
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, historyWeight n s.card = 1/(n+1) := by
  rw [Finset.sum_powersetCard]
  simpa only [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] using binomial_weight hr

theorem historyWeight_total (n : ℕ) :
    ∑ s : Finset (Fin n), historyWeight n s.card = 1 := by
  rw [← Finset.powerset_univ,Finset.sum_powerset]
  simp only [Finset.card_univ,Fintype.card_fin]
  rw [sum_congr rfl (fun r hr => uniform_count (show r≤n by simpa using hr))]
  simp
  exact mul_inv_cancel₀ (by positivity)

/-- Actual probability mass function on chronological histories of n draws. -/
def historyLaw (n : ℕ) : PMF (Finset (Fin n)) :=
  PMF.ofFintype (fun s => ENNReal.ofReal (historyWeight n s.card)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => (historyWeight_pos n s.card).le),historyWeight_total]
    simp)

theorem pure_continuations_pos (n r k : ℕ) :
    0<historyWeight (n+k) (r+k)/historyWeight n r ∧
    0<historyWeight (n+k) r/historyWeight n r :=
  ⟨div_pos (historyWeight_pos ..) (historyWeight_pos ..),div_pos (historyWeight_pos ..) (historyWeight_pos ..)⟩

theorem redFraction_martingale (n r : ℕ) :
    redFraction n r * redFraction (n+1) (r+1) +
    (1-redFraction n r) * redFraction (n+1) r = redFraction n r := by
  simp only [redFraction,Nat.cast_succ]
  field_simp
  ring

theorem blue_extreme (n r : ℕ) : Tendsto (fun k : ℕ => redFraction (n+k) r) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => ((n:ℝ)+2)+(k:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  simpa only [redFraction,Nat.cast_add,add_right_comm (n:ℝ) _ 2] using
    (tendsto_const_nhds (x:=(r:ℝ)+1)).div_atTop h

theorem red_extreme (n r : ℕ) : Tendsto (fun k : ℕ => redFraction (n+k) (r+k)) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => ((n:ℝ)+2)+(k:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hh := (tendsto_const_nhds (x:=(n:ℝ)-r+1)).div_atTop h
  convert! (tendsto_const_nhds (x:=(1:ℝ))).sub hh using 1
  · funext k
    simp only [redFraction,Nat.cast_add]
    field_simp
    ring
  · simp

/-- Successive conditional probabilities of a prescribed continuation. -/
def continuation (n r : ℕ) : List Bool → ℝ
  | [] => 1
  | true::bs => redFraction n r * continuation (n+1) (r+1) bs
  | false::bs => (1-redFraction n r) * continuation (n+1) r bs

theorem continuation_mass (n r : ℕ) (hr : r≤n) (bs : List Bool) :
    historyWeight n r * continuation n r bs = historyWeight (n+bs.length) (r+bs.count true) := by
  induction bs generalizing n r with
  | nil => simp [continuation]
  | cons b bs ih =>
    cases b with
    | false =>
      rw [continuation,← mul_assoc,← step_blue hr,ih _ _ (by omega)]
      simp [Nat.add_comm,Nat.add_left_comm]
    | true =>
      rw [continuation,← mul_assoc,← step_red,ih _ _ (by omega)]
      simp [Nat.add_comm,Nat.add_left_comm]

theorem continuation_pos (n r : ℕ) (hr : r≤n) (bs : List Bool) : 0<continuation n r bs := by
  have hp := historyWeight_pos (n+bs.length) (r+bs.count true)
  rw [← continuation_mass n r hr bs] at hp
  exact pos_of_mul_pos_right hp (historyWeight_pos n r).le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem uniform_small {n : ℕ} {v : Ω → ℕ}
    (hv : ∀ r, μ {ω | v ω=r} ≤ ENNReal.ofReal (1/(n+1):ℝ))
    {t : ℝ} (ht : 0<t) :
    μ {ω | redFraction n (v ω)<t} ≤ ENNReal.ofReal (2*t) := by
  let j := ⌊((n:ℝ)+2)*t⌋₊
  have hsub : {ω | redFraction n (v ω)<t} ⊆
      ⋃ i ∈ Finset.range j, {ω | v ω=i} := by
    intro ω hω
    change ((v ω:ℝ)+1)/((n:ℝ)+2)<t at hω
    have hw : (v ω:ℝ)+1<((n:ℝ)+2)*t := by
      simpa only [mul_comm t] using (div_lt_iff₀ (by positivity : 0<(n:ℝ)+2)).mp hω
    have hk : v ω+1≤j := Nat.le_floor (by simpa using hw.le)
    exact Set.mem_iUnion₂.mpr ⟨v ω,Finset.mem_range.mpr (by omega),rfl⟩
  calc
    _ ≤ μ (⋃ i ∈ Finset.range j, {ω | v ω=i}) := measure_mono hsub
    _ ≤ _ := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range j, ENNReal.ofReal (1/(n+1):ℝ) := sum_le_sum (fun i _ => hv i)
    _ = ENNReal.ofReal ((j:ℝ)*(1/(n+1):ℝ)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hj : (j:ℝ) ≤ ((n:ℝ)+2)*t := Nat.floor_le (by positivity)
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg n : 0≤(n:ℝ))]

/-- Uniform count marginals preclude convergence of the urn proportion to zero,
for every possible coupling on an infinite path space. -/
theorem no_zero_limit {v : ℕ → Ω → ℕ}
    (hv : ∀ n r, μ {ω | v n ω=r} ≤ ENNReal.ofReal (1/(n+1):ℝ)) :
    μ {ω | Tendsto (fun n => redFraction n (v n ω)) atTop (𝓝 0)}=0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let t := (ε:ℝ)/2
  have ht : 0<t := by dsimp [t]; positivity
  let good := fun N => {ω | ∀ n : ℕ, N≤n → redFraction n (v n ω)<t}
  have hmono : Monotone good := fun i j hij ω hω n hn => hω n (hij.trans hn)
  have hsub : {ω | Tendsto (fun n => redFraction n (v n ω)) atTop (𝓝 0)} ⊆ ⋃ N, good N := by
    intro ω hω
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hω.eventually_lt_const ht)
    exact Set.mem_iUnion.mpr ⟨N,hN⟩
  have hN (N) : μ (good N)≤ENNReal.ofReal (2*t) :=
    (measure_mono (fun ω (hh : ω∈good N) => hh N le_rfl)).trans (uniform_small (hv N) ht)
  apply (measure_mono hsub).trans
  rw [hmono.measure_iUnion]
  apply iSup_le
  intro N
  have ht' : 2*t=(ε:ℝ) := by dsimp [t]; ring
  change μ (good N) ≤ 0 + (ε:ℝ≥0∞)
  simpa only [ht',ENNReal.ofReal_coe_nnreal,zero_add] using hN N

/-- The case of convergence to one follows by reflecting the counts. -/
theorem no_endpoints {v : ℕ → Ω → ℕ} (hle : ∀ n ω, v n ω≤n)
    (hv : ∀ n r, μ {ω | v n ω=r} ≤ ENNReal.ofReal (1/(n+1):ℝ)) :
    μ {ω | Tendsto (fun n => redFraction n (v n ω)) atTop (𝓝 0) ∨
      Tendsto (fun n => redFraction n (v n ω)) atTop (𝓝 1)}=0 := by
  let u := fun n ω => n-v n ω
  have hu (n r) : μ {ω | u n ω=r} ≤ ENNReal.ofReal (1/(n+1):ℝ) := by
    by_cases hr : r≤n
    · apply (measure_mono (t:={ω | v n ω=n-r}) ?_).trans (hv n _)
      intro ω hω
      change n-v n ω=r at hω
      have := hle n ω
      change v n ω=n-r
      omega
    · have he : {ω | u n ω=r}=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω
        change n-v n ω≠r
        omega
      simp [he]
  have href (n ω) : redFraction n (u n ω) = 1-redFraction n (v n ω) := by
    simp only [redFraction,u,Nat.cast_sub (hle n ω)]
    field_simp
    ring
  have h1 : μ {ω | Tendsto (fun n => redFraction n (v n ω)) atTop (𝓝 1)}=0 := by
    refine measure_mono_null (t:={ω | Tendsto (fun n => redFraction n (u n ω)) atTop (𝓝 0)}) ?_ (no_zero_limit hu)
    intro ω hω
    simp only [Set.mem_ofPred_eq,href]
    simpa using hω.const_sub (1:ℝ)
  exact measure_union_null (no_zero_limit hv) h1

end MO286174.Polya
end
end

theorem OMA.solution : type_of% @OMA.S_mo_286174.main := by
  constructor
  · intro Ω m μ hμ ℱ M C hC hm hb
    exact MO286174.decomposable_of_bounded μ ℱ M C hC hm hb
  · exact MO286174.bounded_counterexample

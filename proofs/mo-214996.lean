import OMAStatements.S_mo_214996
import Mathlib

/-!
# Largest eigenvalue distribution for a finite random path

Source: https://mathoverflow.net/questions/214996 .
The 3 by 3 determinant in the imported statement is due to @Genbox.
Skywardeyes and OpenAI Codex developed the general distribution and this formalization.

The theorem iid_chiSquare_cdf expresses the finite-size distribution for all
positive chi-square degrees of freedom as an infimum of explicit finite sums
of products of one-dimensional gamma integrals. The zero-edge Schur test
evaluates the spectral condition at every lower grid corner. The polynomial
transfer identity is verified using ordinary real interval integrals. See the
accompanying research note for the analytic Legendre expansion and its relation
to the older chain-sequence and graphical Dirichlet formulas.
-/

section
namespace MO214996

open Matrix

/-- Symmetric path with zero diagonal and edge weights from left to right. -/
def path {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  ∑ i : Fin n, (Matrix.single i.castSucc i.succ (w i) + Matrix.single i.succ i.castSucc (w i))

theorem path_hermitian {n : ℕ} (w : Fin n → ℝ) : (path w).IsHermitian := by
  unfold path Matrix.IsHermitian
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_add,Matrix.conjTranspose_single,
    star_trivial,add_comm]

def cross {n : ℕ} (w : Fin n → ℝ) (v : Fin (n+1) → ℝ) : ℝ :=
  ∑ i, w i * v i.castSucc * v i.succ

theorem path_quadratic {n : ℕ} (w : Fin n → ℝ) (v : Fin (n+1) → ℝ) :
    v ⬝ᵥ (path w *ᵥ v) = 2 * cross w v := by
  unfold path cross
  rw [Matrix.sum_mulVec, dotProduct_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.add_mulVec,dotProduct_add,Matrix.single_mulVec_eq,dotProduct_smul,
    dotProduct_single_one,smul_eq_mul]
  ring

/-- First diagonal pivot t, all other diagonal entries x, and off-diagonal -w. -/
def quad {n : ℕ} (x t : ℝ) (w : Fin n → ℝ) (v : Fin (n+1) → ℝ) : ℝ :=
  (t-x) * (v 0)^2 + x * (∑ i, (v i)^2) - 2 * cross w v

theorem quad_cons {n : ℕ} (x t : ℝ) (w : Fin (n+1) → ℝ) (z : ℝ) (v : Fin (n+1) → ℝ) :
    quad x t w (Fin.cons z v) =
      t*z^2 - 2*w 0*z*v 0 + quad x x (fun i => w i.succ) v := by
  unfold quad cross
  rw [Fin.sum_univ_succ (fun i : Fin (n+2) => ((Fin.cons z v : Fin (n+2) → ℝ) i)^2),
    Fin.sum_univ_succ (fun i : Fin (n+1) => w i * (Fin.cons z v : Fin (n+2) → ℝ) i.castSucc *
      (Fin.cons z v : Fin (n+2) → ℝ) i.succ)]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.castSucc_zero,← Fin.succ_castSucc]
  ring

theorem quad_pivot {n : ℕ} (x t : ℝ) (ht : t ≠ 0) (w : Fin (n+1) → ℝ)
    (z : ℝ) (v : Fin (n+1) → ℝ) :
    quad x t w (Fin.cons z v) = t*(z-w 0*v 0/t)^2 +
      quad x (x-(w 0)^2/t) (fun i => w i.succ) v := by
  rw [quad_cons]; unfold quad
  field_simp
  ring

def cert (x t : ℝ) : {n : ℕ} → (Fin n → ℝ) → Prop
  | 0, _ => 0 ≤ t
  | n+1,w => 0 < t ∧ cert x (x-(w 0)^2/t) (fun i : Fin n => w i.succ)

theorem cert_iff_quad {n : ℕ} (x t : ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    cert x t w ↔ ∀ v, 0 ≤ quad x t w v := by
  induction n generalizing t with
  | zero =>
    have h (v : Fin 1 → ℝ) : quad x t w v = t*(v 0)^2 := by
      simp [quad,cross]; ring
    simp only [cert,h]
    constructor
    · intro ht v; positivity
    · intro H; simpa using H (fun _ => 1)
  | succ n ih =>
    change (0 < t ∧ cert x (x-(w 0)^2/t) _) ↔ _
    rw [ih _ _ (fun i => hw i.succ)]
    constructor
    · rintro ⟨ht,h⟩ v
      have eqv : Fin.cons (v 0) (fun i => v i.succ) = v := Fin.cons_self_tail v
      rw [← eqv,quad_pivot x t ht.ne']
      exact add_nonneg (mul_nonneg ht.le (sq_nonneg _)) (h _)
    · intro H
      have hn : 0 ≤ t := by
        have h := H (Fin.cons 1 (0 : Fin (n+1) → ℝ))
        rw [quad_cons] at h
        simpa [quad,cross] using h
      have ht : 0 < t := by
        by_contra! ht
        have he := le_antisymm ht hn
        let v : Fin (n+1) → ℝ := fun _ => 1
        let q := quad x x (fun i => w i.succ) v
        have hp := hw 0
        have h := H (Fin.cons ((q+1)/(2*w 0)) v)
        rw [quad_cons, he] at h
        change 0 ≤ 0*_ - 2*w 0*((q+1)/(2*w 0))*1+q at h
        field_simp at h
        nlinarith
      refine ⟨ht,fun v => ?_⟩
      have h := H (Fin.cons (w 0*v 0/t) v)
      simpa [quad_pivot x t ht.ne'] using h

open scoped MatrixOrder

theorem eigen_le_iff_quad {n : ℕ} (w : Fin n → ℝ) (x : ℝ) :
    (∀ i, (path_hermitian w).eigenvalues i ≤ x) ↔ ∀ v, 0 ≤ quad x x w v := by
  have horder : path w ≤ algebraMap ℝ _ x ↔ ∀ i, (path_hermitian w).eigenvalues i ≤ x := by
    rw [le_algebraMap_iff_spectrum_le (path_hermitian w).isSelfAdjoint,
      (path_hermitian w).spectrum_real_eq_range_eigenvalues]
    simp
  rw [← horder,Matrix.le_iff,Matrix.posSemidef_iff_dotProduct_mulVec]
  have hh : (algebraMap ℝ _ x - path w).IsHermitian := by
    rw [Matrix.algebraMap_eq_diagonal]
    exact (Matrix.isHermitian_diagonal _).sub (path_hermitian w)
  simp only [hh,true_and]
  apply forall_congr'
  intro v
  have hh' : star v = v := by simp
  rw [hh', Matrix.sub_mulVec,dotProduct_sub, Matrix.algebraMap_eq_diagonal, path_quadratic]
  unfold quad
  simp only [sub_self,zero_mul,zero_add]
  simp [dotProduct,Matrix.mulVec_diagonal,Finset.mul_sum,pow_two,mul_left_comm,
    Pi.algebraMap_def]

theorem eigen_le_iff_cert {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (x : ℝ) :
    (∀ i, (path_hermitian w).eigenvalues i ≤ x) ↔ cert x x w :=
  (eigen_le_iff_quad w x).trans (cert_iff_quad x x w hw).symm

theorem cert_mono {n : ℕ} {x y s t : ℝ} (u w : Fin n → ℝ)
    (hu : ∀ i, 0 ≤ u i) (huw : ∀ i, u i ≤ w i) (hxy : x ≤ y) (hst : s ≤ t) :
    cert x s w → cert y t u := by
  induction n generalizing s t with
  | zero => exact fun h => le_trans h hst
  | succ n ih =>
    rintro ⟨hs,h⟩
    have ht := lt_of_lt_of_le hs hst
    refine ⟨ht, ih _ _ (fun i => hu i.succ) (fun i => huw i.succ) ?_ h⟩
    have hn : (u 0)^2 ≤ (w 0)^2 := by nlinarith [hu 0,huw 0,sq_nonneg (w 0-u 0)]
    exact sub_le_sub hxy (div_le_div₀ (sq_nonneg _) hn hs hst)

noncomputable def largest {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (path_hermitian w).eigenvalues

theorem largest_le_iff_cert {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (x : ℝ) :
    largest w ≤ x ↔ cert x x w := by
  simpa [largest,Finset.sup'_le_iff] using eigen_le_iff_cert w hw x

theorem largest_le_iff_quad {n : ℕ} (w : Fin n → ℝ) (x : ℝ) :
    largest w ≤ x ↔ ∀ v, 0 ≤ quad x x w v := by
  simpa [largest,Finset.sup'_le_iff] using eigen_le_iff_quad w x

theorem largest_mono {n : ℕ} (u w : Fin n → ℝ) (hu : ∀ i, 0 < u i) (huw : ∀ i, u i ≤ w i) :
    largest u ≤ largest w := by
  have hw i := (hu i).trans_le (huw i)
  apply (largest_le_iff_cert u hu _).mpr
  apply cert_mono u w (fun i => (hu i).le) huw le_rfl le_rfl
  exact (largest_le_iff_cert w hw _).mp le_rfl

theorem largest_mono_nonneg {n : ℕ} (u w : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (huw : ∀ i, u i ≤ w i) : largest u ≤ largest w := by
  apply (largest_le_iff_quad _ _).mpr
  intro v
  have h := (largest_le_iff_quad w (largest w)).mp le_rfl (fun i => |v i|)
  have hcross : cross u v ≤ cross w (fun i => |v i|) := by
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ |u i * v i.castSucc * v i.succ| := le_abs_self _
      _ = u i * |v i.castSucc| * |v i.succ| := by simp [abs_mul,abs_of_nonneg (hu i)]
      _ ≤ _ := by gcongr; exact huw i
  simp only [quad,sub_self,zero_mul,zero_add,sq_abs] at h ⊢
  linarith

theorem edge_le_largest {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (i : Fin n) :
    w i ≤ largest w := by
  classical
  let v : Fin (n+1) → ℝ := fun j => if j = i.castSucc ∨ j = i.succ then 1 else 0
  have hn : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
  have hv (j) : 0 ≤ v j := by simp [v]; split <;> norm_num
  have hcross : w i ≤ cross w v := by
    unfold cross
    calc
      w i = w i * v i.castSucc * v i.succ := by simp [v]
      _ ≤ _ := Finset.single_le_sum (fun j _ => mul_nonneg (mul_nonneg (hw j) (hv _)) (hv _))
        (Finset.mem_univ i)
  have hvsum : ∑ j, (v j)^2 = 2 := by
    calc
      _ = ∑ j : Fin (n+1), ((if j = i.castSucc then (1:ℝ) else 0) +
            (if j = i.succ then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i.castSucc <;> by_cases h' : j = i.succ <;> simp_all [v]
      _ = _ := by rw [Finset.sum_add_distrib]; simp; norm_num
  have h := (largest_le_iff_quad w (largest w)).mp le_rfl v
  simp only [quad,sub_self,zero_mul,zero_add,hvsum] at h
  linarith

end MO214996
end

section
namespace MO214996

/-- A zero edge splits the path before any pivot is divided by. -/
def totalCert (x t : ℝ) : {n : ℕ} → (Fin n → ℝ) → Prop
  | 0, _ => 0 ≤ t
  | n+1,w =>
    if w 0 = 0 then 0 ≤ t ∧ totalCert x x (fun i : Fin n => w i.succ)
    else 0 < t ∧ totalCert x (x - (w 0)^2 / t) (fun i : Fin n => w i.succ)

theorem totalCert_iff_quad {n : ℕ} (x t : ℝ) (w : Fin n → ℝ) :
    totalCert x t w ↔ ∀ v, 0 ≤ quad x t w v := by
  induction n generalizing t with
  | zero =>
    exact cert_iff_quad x t w (fun i => i.elim0)
  | succ n ih =>
    have ht_of_all (h : ∀ v, 0 ≤ quad x t w v) : 0 ≤ t := by
      have h' := h (Fin.cons 1 (0 : Fin (n+1) → ℝ))
      rw [quad_cons] at h'
      simpa [quad,cross] using h'
    by_cases hz : w 0 = 0
    · simp only [totalCert, if_pos hz, ih]
      constructor
      · rintro ⟨ht,h⟩ v
        rw [← Fin.cons_self_tail v, quad_cons, hz]
        simpa using add_nonneg (mul_nonneg ht (sq_nonneg (v 0))) (h (Fin.tail v))
      · intro h
        refine ⟨ht_of_all h, fun v => ?_⟩
        have h' := h (Fin.cons 0 v)
        simpa [quad_cons] using h'
    · simp only [totalCert, if_neg hz, ih]
      constructor
      · rintro ⟨ht,h⟩ v
        rw [← Fin.cons_self_tail v, quad_pivot x t ht.ne']
        exact add_nonneg (mul_nonneg ht.le (sq_nonneg _)) (h _)
      · intro h
        have ht : 0 < t := by
          by_contra! ht
          have h0 := le_antisymm ht (ht_of_all h)
          let v : Fin (n+1) → ℝ := fun _ => 1
          let q := quad x x (fun i => w i.succ) v
          have bad := h (Fin.cons ((q+1)/(2*w 0)) v)
          rw [quad_cons, h0] at bad
          change 0 ≤ 0*_ - 2*w 0*((q+1)/(2*w 0))*1+q at bad
          have factor : 2*w 0*((q+1)/(2*w 0)) = q+1 := by field_simp
          rw [factor] at bad
          linarith
        refine ⟨ht, fun v => ?_⟩
        simpa [quad_pivot x t ht.ne'] using h (Fin.cons (w 0*v 0/t) v)

theorem largest_le_iff_totalCert {n : ℕ} (w : Fin n → ℝ) (x : ℝ) :
    largest w ≤ x ↔ totalCert x x w :=
  (largest_le_iff_quad w x).trans (totalCert_iff_quad x x w).symm

end MO214996
end

section
open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal BigOperators

namespace MO214996

namespace Grid

noncomputable section

def scale (r : ℕ) : ℝ≥0 := 2 ^ r

theorem scale_pos (r : ℕ) : 0 < scale r := by unfold scale; positivity

def index (r : ℕ) (x : ℝ≥0) : ℕ := ⌊scale r * x⌋₊

def point (r j : ℕ) : ℝ≥0 := j / scale r

def lower (r : ℕ) (x : ℝ≥0) : ℝ≥0 := point r (index r x)

theorem lower_le (r : ℕ) (x : ℝ≥0) : lower r x ≤ x := by
  rw [lower, point, div_le_iff₀ (scale_pos r), mul_comm]
  exact Nat.floor_le (by positivity)

theorem lt_lower_add (r : ℕ) (x : ℝ≥0) :
    x < lower r x + (scale r)⁻¹ := by
  rw [lower, point, ← one_div, ← add_div, lt_div_iff₀ (scale_pos r), mul_comm]
  exact Nat.lt_floor_add_one _

theorem lower_mono (x : ℝ≥0) : Monotone (fun r => lower r x) := by
  apply monotone_nat_of_le_succ
  intro r
  change (index r x : ℝ≥0) / scale r ≤ (index (r+1) x : ℝ≥0) / scale (r+1)
  have hs : scale (r+1) = scale r * 2 := by simp [scale, pow_succ]
  have h : 2 * index r x ≤ index (r+1) x := by
    apply Nat.le_floor
    push_cast
    rw [hs]
    have := Nat.floor_le (show 0 ≤ scale r * x by positivity)
    unfold index
    nlinarith
  rw [hs, div_le_div_iff₀ (scale_pos r) (mul_pos (scale_pos r) (by norm_num))]
  have h' : 2 * (index r x : ℝ≥0) ≤ (index (r+1) x : ℝ≥0) := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ scale r by positivity)]

theorem lower_tendsto (x : ℝ≥0) : Tendsto (fun r => lower r x) atTop (𝓝 x) := by
  apply NNReal.tendsto_coe.mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun r : ℕ => (x : ℝ) - (1/2 : ℝ)^r) (h := fun _ : ℕ => (x : ℝ))
  · simpa using (tendsto_const_nhds (x := (x : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  · exact tendsto_const_nhds
  · filter_upwards with r
    have hr := lt_lower_add r x
    have he : ((scale r : ℝ≥0) : ℝ) = 2^r := by simp [scale]
    have : (x : ℝ) < (lower r x : ℝ) + ((scale r : ℝ≥0) : ℝ)⁻¹ := by exact_mod_cast hr
    rw [he, ← inv_pow] at this
    linarith [show (2:ℝ)⁻¹ = 1/2 by norm_num]
  · exact Filter.Eventually.of_forall fun r => by exact_mod_cast lower_le r x

def cell (r j : ℕ) : Set ℝ≥0 := {x | index r x = j}

theorem cell_eq (r j : ℕ) :
    cell r j = Ico (point r j) (point r (j+1)) := by
  ext x
  change ⌊scale r * x⌋₊ = j ↔ _ ≤ x ∧ x < _
  rw [Nat.floor_eq_iff (by positivity)]
  simp [point, div_le_iff₀ (scale_pos r), lt_div_iff₀ (scale_pos r), mul_comm]

variable {n : ℕ}

def good (E : Set (Fin n → ℝ≥0)) (r : ℕ) : Set (Fin n → ℝ≥0) :=
  {w | (fun i => lower r (w i)) ∈ E}

def box (r : ℕ) (j : Fin n → ℕ) : Set (Fin n → ℝ≥0) :=
  Set.univ.pi fun i => cell r (j i)

theorem good_eq (E : Set (Fin n → ℝ≥0)) (r : ℕ) :
    good E r = ⋃ j : {j : Fin n → ℕ // (fun i => point r (j i)) ∈ E}, box r j.1 := by
  ext w
  constructor
  · intro hw
    exact mem_iUnion.mpr ⟨⟨fun i => index r (w i), hw⟩, fun _ _ => rfl⟩
  · intro hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    change (fun i => point r (index r (w i))) ∈ E
    have he : (fun i => index r (w i)) = j.1 := funext fun i => hj i (mem_univ _)
    have he' : (fun i => point r (index r (w i))) = (fun i => point r (j.1 i)) :=
      funext fun i => congrArg (point r) (congrFun he i)
    rw [he']
    exact j.2

theorem box_measurable (r : ℕ) (j : Fin n → ℕ) : MeasurableSet (box r j) := by
  apply MeasurableSet.univ_pi
  intro i
  rw [cell_eq]
  exact measurableSet_Ico

theorem box_disjoint (r : ℕ) {j k : Fin n → ℕ} (hne : j ≠ k) :
    Disjoint (box r j) (box r k) := by
  apply Set.disjoint_left.mpr
  intro w hj hk
  apply hne
  funext i
  exact (hj i (mem_univ _)).symm.trans (hk i (mem_univ _))

theorem closed_eq (E : Set (Fin n → ℝ≥0)) (closed : IsClosed E) (down : IsLowerSet E) :
    E = ⋂ r, good E r := by
  ext w
  constructor
  · intro hw
    exact mem_iInter.mpr fun r => down (fun i => lower_le r (w i)) hw
  · intro hw
    exact closed.mem_of_tendsto (tendsto_pi_nhds.mpr fun i => lower_tendsto (w i))
      (Eventually.of_forall (mem_iInter.mp hw))

theorem distribution (μ : Fin n → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (μ i)]
    (E : Set (Fin n → ℝ≥0)) (closed : IsClosed E) (down : IsLowerSet E) :
    Measure.pi μ E = ⨅ r : ℕ, ∑' j : {j : Fin n → ℕ // (fun i => point r (j i)) ∈ E},
        ∏ i, μ i (Ico (point r (j.1 i)) (point r (j.1 i + 1))) := by
  classical
  have hmono : Antitone (good E) := by
    intro a b hab w hw
    exact down (fun i => lower_mono (w i) hab) hw
  have hm (r : ℕ) : MeasurableSet (good E r) := by
    rw [good_eq]
    exact MeasurableSet.iUnion fun j => box_measurable r j.1
  calc
    Measure.pi μ E = Measure.pi μ (⋂ r, good E r) := congrArg _ (closed_eq E closed down)
    _ = ⨅ r, Measure.pi μ (good E r) := hmono.measure_iInter (fun r => (hm r).nullMeasurableSet)
        ⟨0, measure_ne_top _ _⟩
    _ = _ := by
      congr 1
      funext r
      rw [good_eq, measure_iUnion (fun j k hne =>
        box_disjoint r (fun h => hne (Subtype.ext h))) (fun j => box_measurable r j.1)]
      apply tsum_congr
      intro j
      simp only [box, Measure.pi_pi, cell_eq]

end
end Grid
end MO214996
end

section
open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal BigOperators
namespace MO214996.Grid

noncomputable section
open Classical

def boundedIndices {n : ℕ} (r : ℕ) (X : ℝ≥0) (E : Set (Fin n → ℝ≥0)) :=
  {q : Fin n → Fin (index r X + 1) // (fun i => point r (q i).val) ∈ E}

noncomputable instance {n r : ℕ} {X : ℝ≥0} {E : Set (Fin n → ℝ≥0)} :
    Fintype (boundedIndices r X E) := by
  unfold boundedIndices
  infer_instance

theorem finite_distribution {n : ℕ} (μ : Fin n → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (μ i)] (E : Set (Fin n → ℝ≥0))
    (closed : IsClosed E) (down : IsLowerSet E) (X : ℝ≥0)
    (cap : ∀ w ∈ E, ∀ i, w i ≤ X) :
    Measure.pi μ E = ⨅ r : ℕ, ∑ q : boundedIndices r X E,
      ∏ i, μ i (Ico (point r (q.1 i).val) (point r ((q.1 i).val + 1))) := by
  classical
  rw [distribution μ E closed down]
  congr 1
  funext r
  let A := {j : Fin n → ℕ // (fun i => point r (j i)) ∈ E}
  have hk (j : A) (i : Fin n) : j.1 i < index r X + 1 := by
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    have hi := (div_le_iff₀ (scale_pos r)).mp (cap _ j.2 i)
    simpa [mul_comm] using hi
  let e : boundedIndices r X E ≃ A :=
    { toFun := fun q => ⟨fun i => (q.1 i).val, q.2⟩
      invFun := fun j => ⟨fun i => ⟨j.1 i, hk j i⟩, j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑' q : boundedIndices r X E, ∏ i, μ i
        (Ico (point r (q.1 i).val) (point r ((q.1 i).val + 1))) :=
      (e.tsum_eq (fun j : A => ∏ i, μ i
        (Ico (point r (j.1 i)) (point r (j.1 i + 1))))).symm
    _ = _ := tsum_fintype _

end
end MO214996.Grid
end

section
open Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BigOperators

namespace MO214996
noncomputable section

/-- Closed sublevel set for the actual path matrix with nonnegative edge weights. -/
def spectralSet (n : ℕ) (x : ℝ) : Set (Fin n → ℝ≥0) :=
  {w | largest (fun i => (w i : ℝ)) ≤ x}

theorem spectral_closed (n : ℕ) (x : ℝ) : IsClosed (spectralSet n x) := by
  have he : spectralSet n x = ⋂ v : Fin (n + 1) → ℝ,
      {w : Fin n → ℝ≥0 | 0 ≤ quad x x (fun i => (w i : ℝ)) v} := by
    ext w
    simpa [spectralSet] using (largest_le_iff_quad (fun i => (w i : ℝ)) x)
  rw [he]
  apply isClosed_iInter
  intro v
  apply isClosed_le continuous_const
  unfold quad cross
  fun_prop

theorem spectral_lower (n : ℕ) (x : ℝ) : IsLowerSet (spectralSet n x) := by
  intro w u huw hw
  exact (largest_mono_nonneg _ _ (fun i => (u i).coe_nonneg) (fun i => huw i)).trans hw

theorem pathDistribution (n : ℕ) (x : ℝ≥0) (μ : Fin n → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (μ i)] :
    Measure.pi μ (spectralSet n x) = ⨅ r : ℕ, ∑ q : Grid.boundedIndices r x (spectralSet n x),
      ∏ i, μ i (Ico (Grid.point r (q.1 i).val) (Grid.point r ((q.1 i).val + 1))) := by
  apply Grid.finite_distribution μ _ (spectral_closed n _) (spectral_lower n _)
  intro w hw i
  exact_mod_cast (edge_le_largest (fun i => (w i : ℝ)) (fun i => (w i).coe_nonneg) i).trans hw

/-- Off-diagonal entry of the path when the corresponding rate is t. -/
def rateWeight (t : ℝ) : ℝ≥0 := ((Real.sqrt t)⁻¹).toNNReal

theorem rateWeight_measurable : Measurable rateWeight := by
  unfold rateWeight
  fun_prop

/-- The iid chi-square model. Every term at one grid resolution is a product
of explicitly specified one-dimensional gamma integrals, summed over finitely
many integer vectors. The left side is the probability of an actual eigenvalue event. -/
theorem iid_chiSquare_cdf (n : ℕ) (ν : ℝ) (hν : 0 < ν) (x : ℝ≥0) :
    (Measure.pi fun _ : Fin n => gammaMeasure (ν / 2) (1 / 2))
      {t : Fin n → ℝ | largest (fun i => (rateWeight (t i) : ℝ)) ≤ x}
    = ⨅ r : ℕ, ∑ q : Grid.boundedIndices r x (spectralSet n x),
        ∏ i, ∫⁻ t in rateWeight ⁻¹' Ico (Grid.point r (q.1 i).val)
          (Grid.point r ((q.1 i).val + 1)), gammaPDF (ν / 2) (1 / 2) t := by
  classical
  let γ := gammaMeasure (ν / 2) (1 / 2)
  let : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  let ρ : Measure ℝ≥0 := γ.map rateWeight
  let : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map rateWeight_measurable.aemeasurable
  have hmap : (Measure.pi (fun _ : Fin n => γ)).map (fun t i => rateWeight (t i)) =
      Measure.pi (fun _ : Fin n => ρ) :=
    Measure.pi_map_pi (μ := fun _ : Fin n => γ) (f := fun _ => rateWeight)
      (fun _ => rateWeight_measurable.aemeasurable)
  calc
    _ = ((Measure.pi (fun _ : Fin n => γ)).map (fun t i => rateWeight (t i))) (spectralSet n x) := by
      have hm : Measurable (fun (t : Fin n → ℝ) (i : Fin n) => rateWeight (t i)) :=
        measurable_pi_lambda _ (fun i => rateWeight_measurable.comp (measurable_pi_apply i))
      exact (Measure.map_apply (μ := Measure.pi (fun _ : Fin n => γ)) hm
        (spectral_closed n (x : ℝ)).measurableSet).symm
    _ = _ := by
      rw [hmap, pathDistribution]
      congr 1
      funext r
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.prod_congr rfl
      intro i _
      change γ.map rateWeight _ = _
      rw [Measure.map_apply rateWeight_measurable measurableSet_Ico]
      exact withDensity_apply _ (rateWeight_measurable measurableSet_Ico)

end
end MO214996
end

section
namespace MO214996.Moment

open Matrix MeasureTheory
open scoped Interval

noncomputable section

def betaMoment (m k : ℕ) : ℝ := ∫ v in (0:ℝ)..1, v^m * (1-v)^k

theorem betaMoment_factorial (m k : ℕ) :
    betaMoment m k = (m.factorial : ℝ) * k.factorial / (m+k+1).factorial := by
  induction k generalizing m with
  | zero =>
    simp [betaMoment, integral_pow, Nat.factorial_succ]
    field_simp
  | succ k ih =>
    have eq : betaMoment m (k+1) = betaMoment m k - betaMoment (m+1) k := by
      unfold betaMoment
      rw [← intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun v : ℝ => v^m*(1-v)^k)).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun v : ℝ => v^(m+1)*(1-v)^k)).intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro v _
      ring
    rw [eq, ih, ih]
    rw [show m+(k+1)+1=(m+k+1)+1 by omega,show m+1+k+1=(m+k+1)+1 by omega]
    rw [Nat.factorial_succ (m+k+1),Nat.factorial_succ m,Nat.factorial_succ k]
    push_cast
    field_simp
    ring

theorem betaMoment_binomial (k l : ℕ) :
    betaMoment (l+1) k = 1 / (((k+l+2 : ℕ) : ℝ) * ((k+l+1).choose k : ℝ)) := by
  rw [betaMoment_factorial,show l+1+k+1=k+l+1+1 by omega,Nat.factorial_succ (k+l+1)]
  have h := Nat.add_choose_mul_factorial_mul_factorial (l+1) k
  have h' : (((k+l+1).choose k : ℕ) : ℝ) * k.factorial * (l+1).factorial =
      ((k+l+1).factorial : ℕ) := by
    exact_mod_cast (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.mul_assoc,
      Nat.mul_left_comm,Nat.mul_comm] using h :
      (k+l+1).choose k * k.factorial * (l+1).factorial = (k+l+1).factorial)
  have hc : 0 < (k+l+1).choose k := Nat.choose_pos (by omega)
  push_cast
  field_simp
  nlinarith [congrArg (fun t : ℝ => t*((k:ℝ)+l+2)) h']

def polynomial {d : ℕ} (b : Fin (d+1) → ℝ) (u : ℝ) : ℝ := ∑ k, b k * u^k.val

def chainIntegral (P : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0,_ => 1
  | n+1,u => u * ∫ v in (0:ℝ)..1, P (u*(1-v)) * chainIntegral P n v

def transfer {d : ℕ} (b : Fin (d+1) → ℝ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  fun k l => b l * betaMoment (l.val+1) k.val

def terminal (d : ℕ) (k : Fin (d+1)) : ℝ := 1 / (k.val+1)

theorem transfer_apply {d : ℕ} (b : Fin (d+1) → ℝ) (k l : Fin (d+1)) :
    transfer b k l = b l / (((k.val+l.val+2 : ℕ) : ℝ) * ((k.val+l.val+1).choose k.val : ℝ)) := by
  rw [transfer,betaMoment_binomial]
  ring

private theorem polynomial_step {d : ℕ} (b : Fin (d+1) → ℝ) (u : ℝ) (F : ℝ → ℝ)
    (hF : Continuous F) :
    u * (∫ v in (0:ℝ)..1, polynomial b (u*(1-v)) * F v) =
      ∑ k, b k * u^(k.val+1) * ∫ v in (0:ℝ)..1, (1-v)^k.val * F v := by
  have eq (v : ℝ) : polynomial b (u*(1-v)) * F v =
      ∑ k, (b k * u^k.val) * ((1-v)^k.val * F v) := by
    simp only [polynomial,Finset.sum_mul,mul_pow]
    apply Finset.sum_congr rfl
    intro k _; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul]
    ring
  · intro k _
    exact (by fun_prop : Continuous (fun v : ℝ => (b k*u^k.val)*((1-v)^k.val*F v))).intervalIntegrable _ _

private theorem integrated_tail {d : ℕ} (c : Fin (d+1) → ℝ) (k : ℕ) :
    (∫ v in (0:ℝ)..1, (1-v)^k * ∑ l, c l * v^(l.val+1)) =
      ∑ l, c l * betaMoment (l.val+1) k := by
  have eq (v : ℝ) : (1-v)^k * (∑ l, c l * v^(l.val+1)) =
      ∑ l, c l * (v^(l.val+1)*(1-v)^k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul,betaMoment]
  · intro l _
    exact (by fun_prop : Continuous (fun v : ℝ => c l*(v^(l.val+1)*(1-v)^k))).intervalIntegrable _ _

theorem chainIntegral_expansion {d : ℕ} (b : Fin (d+1) → ℝ) (n : ℕ) (u : ℝ) :
    chainIntegral (polynomial b) (n+1) u =
      ∑ k, b k * u^(k.val+1) * (((transfer b)^n *ᵥ terminal d) k) := by
  induction n generalizing u with
  | zero =>
    simp only [chainIntegral,pow_zero,Matrix.one_mulVec]
    rw [polynomial_step b u (fun _ => 1) continuous_const]
    apply Finset.sum_congr rfl
    intro k _
    have h := betaMoment_factorial 0 k.val
    simp only [betaMoment,pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,Nat.zero_add] at h
    simp only [mul_one]
    rw [h]
    simp [terminal,Nat.factorial_succ]
    field_simp
    simp
  | succ n ih =>
    rw [chainIntegral]
    simp_rw [ih]
    rw [polynomial_step b u _ (by fun_prop)]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    let c := fun l : Fin (d+1) => b l * (((transfer b)^n *ᵥ terminal d) l)
    have eq (v : ℝ) :
        (∑ l, b l * v^(l.val+1) * (((transfer b)^n *ᵥ terminal d) l)) =
          ∑ l, c l * v^(l.val+1) := by
      apply Finset.sum_congr rfl
      intro l _; dsimp [c]; ring
    simp_rw [eq,integrated_tail]
    rw [pow_succ',← Matrix.mulVec_mulVec]
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro l _
    change (b l * (((transfer b)^n *ᵥ terminal d) l))*betaMoment (l.val+1) k.val =
      (b l * betaMoment (l.val+1) k.val)*(((transfer b)^n *ᵥ terminal d) l)
    ring

theorem polynomial_chain_transfer {d : ℕ} (b : Fin (d+1) → ℝ) (n : ℕ) :
    chainIntegral (polynomial b) (n+1) 1 = b ⬝ᵥ ((transfer b)^n *ᵥ terminal d) := by
  simpa [dotProduct] using chainIntegral_expansion b n 1

end
end MO214996.Moment
end

section
namespace MO214996.Moment

open MeasureTheory
open scoped Interval
noncomputable section

theorem continuous_chainIntegral {P : ℝ → ℝ} (hP : Continuous P) (n : ℕ) :
    Continuous (chainIntegral P n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun u : ℝ => u * ∫ v in (0:ℝ)..1, P (u*(1-v))*chainIntegral P n v)
    apply continuous_id.mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun p : ℝ × ℝ => P (p.1*(1-p.2))*chainIntegral P n p.2)
    fun_prop

private theorem integral_le_const {F : ℝ → ℝ} {C : ℝ} (h : ∀ v ∈ Set.Icc (0:ℝ) 1, |F v| ≤ C) :
    |∫ v in (0:ℝ)..1, F v| ≤ C := by
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := F) (C := C) (by
      intro v hv
      rw [Set.uIoc_of_le zero_le_one] at hv
      exact h v ⟨hv.1.le,hv.2⟩)
  simpa using H

private theorem uv_mem {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    u*(1-v) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hu.1 (sub_nonneg.mpr hv.2),mul_le_one₀ hu.2 (sub_nonneg.mpr hv.2) (by linarith [hv.1])⟩

theorem chainIntegral_bound {P : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ u ∈ Set.Icc (0:ℝ) 1, |P u| ≤ B) (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |chainIntegral P n u| ≤ B^n := by
  induction n generalizing u with
  | zero => simp [chainIntegral]
  | succ n ih =>
    rw [chainIntegral,abs_mul,abs_of_nonneg hu.1]
    refine (mul_le_mul_of_nonneg_left (integral_le_const (C := B*B^n) ?_) hu.1).trans ?_
    · intro v hv
      rw [abs_mul]
      exact mul_le_mul (hP _ (uv_mem hu hv)) (ih hv) (abs_nonneg _) hB
    · rw [pow_succ']
      exact mul_le_of_le_one_left (by positivity) hu.2

private def errorFactor (B : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => B^n+B*errorFactor B n

private theorem factor_eq (B : ℝ) (n : ℕ) : errorFactor B (n+1) = (n+1)*B^n := by
  induction n with
  | zero => simp [errorFactor]
  | succ n ih =>
    rw [errorFactor,ih]
    push_cast; ring

private theorem error_aux {P Q : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    {B ε : ℝ} (hB : 0 ≤ B) (he : 0 ≤ ε)
    (bp : ∀ u ∈ Set.Icc (0:ℝ) 1, |P u| ≤ B)
    (bq : ∀ u ∈ Set.Icc (0:ℝ) 1, |Q u| ≤ B)
    (err : ∀ u ∈ Set.Icc (0:ℝ) 1, |P u-Q u| ≤ ε)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |chainIntegral P n u-chainIntegral Q n u| ≤ ε*errorFactor B n := by
  induction n generalizing u with
  | zero => simp [chainIntegral,errorFactor]
  | succ n ih =>
    rw [chainIntegral,chainIntegral,← mul_sub,abs_mul,abs_of_nonneg hu.1]
    have cP : Continuous (fun v : ℝ => P (u*(1-v))*chainIntegral P n v) := by
      have := continuous_chainIntegral hP n; fun_prop
    have cQ : Continuous (fun v : ℝ => Q (u*(1-v))*chainIntegral Q n v) := by
      have := continuous_chainIntegral hQ n; fun_prop
    rw [← intervalIntegral.integral_sub (cP.intervalIntegrable _ _) (cQ.intervalIntegrable _ _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans
    apply integral_le_const
    intro v hv
    let s := u*(1-v)
    have hs := uv_mem hu hv
    have prodEq : P s*chainIntegral P n v-Q s*chainIntegral Q n v =
        (P s-Q s)*chainIntegral P n v + Q s*(chainIntegral P n v-chainIntegral Q n v) := by ring
    change |P s*chainIntegral P n v-Q s*chainIntegral Q n v| ≤ _
    rw [prodEq]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ ε*B^n+B*(ε*errorFactor B n) :=
        add_le_add (mul_le_mul (err s hs) (chainIntegral_bound hB bp n hv) (abs_nonneg _) he)
          (mul_le_mul (bq s hs) (ih hv) (abs_nonneg _) hB)
      _ = _ := by rw [errorFactor]; ring

/-- A uniform density error propagates through the exact n-edge Jacobian integral. -/
theorem chainIntegral_error {P Q : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    {B ε : ℝ} (hB : 0 ≤ B) (he : 0 ≤ ε)
    (bp : ∀ u ∈ Set.Icc (0:ℝ) 1, |P u| ≤ B)
    (bq : ∀ u ∈ Set.Icc (0:ℝ) 1, |Q u| ≤ B)
    (err : ∀ u ∈ Set.Icc (0:ℝ) 1, |P u-Q u| ≤ ε)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |chainIntegral P (n+1) u-chainIntegral Q (n+1) u| ≤ (n+1)*B^n*ε := by
  simpa [factor_eq,mul_comm] using error_aux hP hQ hB he bp bq err (n+1) hu

end
end MO214996.Moment
end

section
namespace MO214996.Moment
open MeasureTheory

noncomputable section

def legendreEntry (j k : ℕ) : ℝ :=
  (-1 : ℝ)^(j-k) * j.choose k * (j+k).choose k

/-- The sign converts Mathlib's P_j(1-2z) to P_j(2z-1). -/
def legendre (j : ℕ) (z : ℝ) : ℝ :=
  (-1)^j * Polynomial.aeval z (Polynomial.shiftedLegendre j)

private theorem signed_pow {j k : ℕ} (hk : k ≤ j) :
    (-1 : ℝ)^j * (-1)^k = (-1)^(j-k) := by
  rw [← pow_add,show j+k=(j-k)+2*k by omega,pow_add,pow_mul]
  norm_num

theorem legendre_expand (j : ℕ) (z : ℝ) :
    legendre j z = ∑ k ∈ Finset.range (j+1), legendreEntry j k * z^k := by
  unfold legendre Polynomial.shiftedLegendre
  simp only [map_sum,map_mul,map_pow,Polynomial.aeval_X,
    map_neg,map_one,map_natCast,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hs := signed_pow (j := j) (k := k) (by simpa using Finset.mem_range.mp hk)
  have hc : (j+k).choose j = (j+k).choose k := by
    rw [← Nat.choose_symm_add]
  unfold legendreEntry
  rw [hc,← hs]
  ring

def powerMoment (f : ℝ → ℝ) (k : ℕ) : ℝ := ∫ z in (0:ℝ)..1, f z * z^k

def projectionCoeff (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  (2*(j:ℝ)+1) * ∫ z in (0:ℝ)..1, f z * legendre j z

theorem projectionCoeff_moments (f : ℝ → ℝ) (hf : Continuous f) (j : ℕ) :
    projectionCoeff f j =
      (2*(j:ℝ)+1)*∑ k ∈ Finset.range (j+1), legendreEntry j k * powerMoment f k := by
  unfold projectionCoeff
  congr 1
  have h (z : ℝ) : f z*legendre j z = ∑ k ∈ Finset.range (j+1), legendreEntry j k * (f z*z^k) := by
    rw [legendre_expand,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _; ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul,powerMoment]
  · intro k _
    exact (by fun_prop : Continuous (fun z : ℝ => legendreEntry j k*(f z*z^k))).intervalIntegrable _ _

def projectionVector (d : ℕ) (f : ℝ → ℝ) (k : Fin (d+1)) : ℝ :=
  ∑ j : Fin (d+1), projectionCoeff f j.val * legendreEntry j.val k.val

theorem polynomial_projection (d : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    polynomial (projectionVector d f) z =
      ∑ j : Fin (d+1), projectionCoeff f j.val * legendre j.val z := by
  simp only [polynomial,projectionVector,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [legendre_expand,Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => projectionCoeff f j.val * legendreEntry j.val k * z^k)]
  · rw [← Finset.sum_subset (Finset.range_mono (show j.val+1 ≤ d+1 by omega))]
    · apply Finset.sum_congr rfl
      intro k _; ring
    · intro k _ hk
      have hj : j.val < k := by simp only [Finset.mem_range] at hk; omega
      simp [legendreEntry,Nat.choose_eq_zero_of_lt hj]

end
end MO214996.Moment
end

theorem OMA.solution : type_of% @OMA.S_mo_214996.main := by
  intro a b x
  simp [Matrix.det_fin_three]
  ring

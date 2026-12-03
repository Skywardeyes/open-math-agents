import Mathlib

/-!
# A deterministic selection bound for inverse sample covariance

Supplement to MathOverflow question 492751
https://mathoverflow.net/questions/492751

Formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- MatrixLoss
section
open Matrix
noncomputable section
namespace MO492751
variable {n N : ℕ}

def selected (X : Matrix (Fin n) (Fin N) ℝ) (e : Fin n ↪ Fin N) :
    Matrix (Fin n) (Fin n) ℝ := X.submatrix id e

def loss (X : Matrix (Fin n) (Fin N) ℝ) (u : Fin n → ℝ) (e : Fin n ↪ Fin N) : ℝ :=
  let Y := selected X e
  u ⬝ᵥ ((((n:ℝ)⁻¹ • (Y * Yᵀ))⁻¹) *ᵥ u)

theorem square_loss (hn : 0 < n) (Y : Matrix (Fin n) (Fin n) ℝ)
    (hy : IsUnit Y.det) (u c : Fin n → ℝ) (hc : Y *ᵥ c = u) :
    u ⬝ᵥ ((((n:ℝ)⁻¹ • (Y * Yᵀ))⁻¹) *ᵥ u) = n * ∑ i, c i ^ 2 := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  have h₁ := Y.nonsing_inv_mul hy
  have h₂ := Y.mul_nonsing_inv hy
  have h₃ : Y⁻¹ᵀ * Yᵀ = 1 := by rw [← transpose_mul,h₂,transpose_one]
  have he : ((n:ℝ)⁻¹ • (Y * Yᵀ))⁻¹ = (n:ℝ) • (Y⁻¹ᵀ * Y⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hp,one_smul,
      Matrix.mul_assoc,← Matrix.mul_assoc Y⁻¹,h₁,one_mul,h₃]
  have hcu : Y⁻¹ *ᵥ u = c := by rw [← hc,mulVec_mulVec,h₁,one_mulVec]
  rw [he,smul_mulVec,dotProduct_smul,← mulVec_mulVec,hcu,dotProduct_mulVec,
    vecMul_transpose,hcu]
  simp [dotProduct,sq]

end MO492751
end
end

-- Sparse
section
open Finset
namespace MO492751
variable {N n : ℕ}

private theorem direction (v : Fin N → Fin n → ℝ) (s : Finset (Fin N)) (hs : n < s.card) :
    ∃ h : Fin N → ℝ, (∀ j, j ∉ s → h j = 0) ∧ (∑ j, h j • v j) = 0 ∧
      0 ≤ ∑ j, h j ∧ ∃ j, h j ≠ 0 := by
  have hi : ¬ LinearIndepOn ℝ v (s : Set (Fin N)) := by
    intro hl
    have he := (show LinearIndependent ℝ (fun j : s => v j) from hl).fintype_card_le_finrank
    simp at he
    omega
  rw [linearIndepOn_finset_iff] at hi
  push Not at hi
  obtain ⟨f, hf, i, hi, hfi⟩ := hi
  let g := fun j => if j ∈ s then f j else 0
  have hg : ∀ j, j ∉ s → g j = 0 := by intro j hj; simp [g,hj]
  have he : (∑ j, g j • v j) = 0 := by
    rw [← sum_subset (subset_univ s) (fun j _ hj => by rw [hg j hj, zero_smul])]
    exact (sum_congr rfl (fun j hj => by simp [g, hj])).trans hf
  have hgi : g i ≠ 0 := by simpa [g, hi] using hfi
  rcases le_total 0 (∑ j, g j) with h|h
  · exact ⟨g,hg,he,h,i,hgi⟩
  · refine ⟨fun j => -g j, fun j hj => by simp [hg j hj], ?_, ?_, i, neg_ne_zero.mpr hgi⟩
    · simp [neg_smul, sum_neg_distrib, he]
    · simpa [sum_neg_distrib] using h

theorem sparse_nonneg (v : Fin N → Fin n → ℝ) (c : Fin N → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ d : Fin N → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i, d i • v i) = (∑ i, c i • v i) ∧
      (∑ i, d i) ≤ (∑ i, c i) ∧ (univ.filter (fun i => d i ≠ 0)).card ≤ n := by
  classical
  let supp := fun p : Fin N → ℝ => univ.filter (fun i => p i ≠ 0)
  have ex : ∃ m, ∃ p : Fin N → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i • v i) = (∑ i, c i • v i) ∧
      (∑ i, p i) ≤ (∑ i, c i) ∧ (supp p).card = m :=
    ⟨_,c,hc,rfl,le_rfl,rfl⟩
  obtain ⟨p,hp,he,hw,hm⟩ := Nat.find_spec ex
  refine ⟨p,hp,he,hw,?_⟩
  change (supp p).card ≤ n
  by_contra! hbig
  obtain ⟨h,hs,hv,ht,i,hi⟩ := direction v (supp p) hbig
  have hpos : ∃ j, 0 < h j := by
    by_contra! hn
    have hh := sum_neg' (s := univ) (fun j _ => hn j)
      ⟨i,mem_univ _,lt_of_le_of_ne (hn i) hi⟩
    exact not_lt_of_ge ht hh
  obtain ⟨j,hj⟩ := hpos
  have hj' : j ∈ supp p := by
    by_contra hn
    exact hj.ne' (hs j hn)
  have pp : ∀ k ∈ supp p, 0 < p k := fun k hk =>
    lt_of_le_of_ne (hp k) (Ne.symm (mem_filter.mp hk).2)
  obtain ⟨k,hk,hmax⟩ := exists_max_image (supp p) (fun i => h i / p i) ⟨j,hj'⟩
  let r := h k / p k
  have hr : 0 < r := lt_of_lt_of_le (div_pos hj (pp j hj')) (hmax j hj')
  let b := fun i => p i - h i / r
  have hb : ∀ t, 0 ≤ b t := by
    intro t
    apply sub_nonneg.mpr
    by_cases ha : t ∈ supp p
    · exact (div_le_iff₀ hr).mpr (by rw [mul_comm]; exact (div_le_iff₀ (pp t ha)).mp (hmax t ha))
    · simpa [hs t ha] using hp t
  have hz : b k = 0 := by
    apply sub_eq_zero.mpr
    exact ((div_eq_iff hr.ne').mpr (by rw [mul_comm]; exact (div_eq_iff (pp k hk).ne').mp rfl)).symm
  have hlt : (supp b).card < (supp p).card := by
    apply card_lt_card
    refine ⟨?_, fun hsub => (mem_filter.mp (hsub hk)).2 hz⟩
    intro t ht'
    by_contra hn
    have hpt : p t = 0 := by simpa [supp] using hn
    exact (mem_filter.mp ht').2 (by simp [b,hpt,hs t hn])
  have hbe : (∑ i, b i • v i) = (∑ i, c i • v i) := by
    simp only [b, div_eq_inv_mul, sub_smul, mul_smul]
    rw [sum_sub_distrib, ← smul_sum, hv, smul_zero, sub_zero, he]
  have hbw : (∑ i, b i) ≤ ∑ i, c i := by
    simp only [b, div_eq_inv_mul]
    rw [sum_sub_distrib, ← mul_sum]
    exact (sub_le_self _ (mul_nonneg (inv_nonneg.mpr hr.le) ht)).trans hw
  exact not_le_of_gt hlt (hm.trans_le (Nat.find_min' ex ⟨b,hb,hbe,hbw,rfl⟩))

theorem sparse (v : Fin N → Fin n → ℝ) (c : Fin N → ℝ) :
    ∃ d : Fin N → ℝ, (∑ i, d i • v i) = (∑ i, c i • v i) ∧
      (∑ i, |d i|) ≤ (∑ i, |c i|) ∧ (univ.filter (fun i => d i ≠ 0)).card ≤ n := by
  let r := fun i => if c i < 0 then (-1 : ℝ) else 1
  have hr : ∀ i, |r i| = 1 := by intro i; unfold r; split <;> simp
  have he : ∀ i, |c i| * r i = c i := by
    intro i
    by_cases h : c i < 0
    · simp [r,h,abs_of_neg h]
    · simp [r,h,abs_of_nonneg (not_lt.mp h)]
  obtain ⟨b,hb,hv,hw,hs⟩ := sparse_nonneg (fun i => r i • v i) (fun i => |c i|) (fun _ => abs_nonneg _)
  refine ⟨fun i => b i * r i, ?_, ?_, le_trans (card_le_card ?_) hs⟩
  · simpa only [← mul_smul, he] using hv
  · simpa only [abs_mul,hr,mul_one,abs_of_nonneg (hb _)] using hw
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, left_ne_zero_of_mul (mem_filter.mp hi).2⟩

end MO492751
end

-- Reduction
section
open Matrix
noncomputable section
namespace MO492751
variable {n N : ℕ}

theorem support_embedding (hN : n ≤ N) (c : Fin N → ℝ)
    (hc : (Finset.univ.filter (fun i => c i ≠ 0)).card ≤ n) :
    ∃ e : Fin n ↪ Fin N, ∀ i ∉ Set.range e, c i = 0 := by
  obtain ⟨s,hs,hn⟩ := Finset.exists_superset_card_eq hc (by simpa using hN)
  let f : Fin n ≃ s := (Fintype.equivFinOfCardEq (by simpa using hn)).symm
  let e : Fin n ↪ Fin N := ⟨fun i => (f i).val, Subtype.val_injective.comp f.injective⟩
  refine ⟨e,fun i hi => ?_⟩
  by_contra h
  have hm := hs (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
  exact hi ⟨f.symm ⟨i,hm⟩,congrArg Subtype.val (f.apply_symm_apply ⟨i,hm⟩)⟩

theorem columns_sum (X : Matrix (Fin n) (Fin N) ℝ) (c : Fin N → ℝ) :
    (∑ i, c i • (fun j => X j i)) = X *ᵥ c := by
  ext j
  simp [Finset.sum_apply,Matrix.mulVec,dotProduct,mul_comm]

theorem sparse_loss (hn : 0 < n) (hN : n ≤ N)
    (X : Matrix (Fin n) (Fin N) ℝ) (u : Fin n → ℝ)
    (hX : ∀ e, IsUnit (selected X e).det)
    (c : Fin N → ℝ) (hc : X *ᵥ c = u) :
    ∃ (e : Fin n ↪ Fin N) (d : Fin N → ℝ),
      X *ᵥ d = u ∧ (Finset.univ.filter (fun i => d i ≠ 0)).card ≤ n ∧
      (∑ i, |d i|) ≤ (∑ i, |c i|) ∧ loss X u e = n * ∑ i, d i ^ 2 := by
  obtain ⟨d,he,hl,hs⟩ := sparse (fun i j => X j i) c
  rw [columns_sum,columns_sum,hc] at he
  obtain ⟨e,hz⟩ := support_embedding hN d hs
  have hm : selected X e *ᵥ (fun i => d (e i)) = u := by
    rw [← he]
    ext j
    exact Fintype.sum_of_injective e e.injective _ (fun i => X j i*d i)
      (fun i hi => by rw [hz i hi,mul_zero]) (fun _ => rfl)
  have hq : (∑ i, d (e i)^2) = ∑ i, d i^2 :=
    Fintype.sum_of_injective e e.injective _ (fun i => d i^2)
      (fun i hi => by simp [hz i hi]) (fun _ => rfl)
  exact ⟨e,d,he,hs,hl,(square_loss hn _ (hX e) _ _ hm).trans (congrArg (fun x => (n:ℝ)*x) hq)⟩

theorem selection_bound (hn : 0 < n) (hN : n ≤ N)
    (X : Matrix (Fin n) (Fin N) ℝ) (u : Fin n → ℝ)
    (hX : ∀ e, IsUnit (selected X e).det)
    (R : ℝ) (hr : 0 ≤ R)
    (spread : ∀ d : Fin N → ℝ, X *ᵥ d = u →
      (Finset.univ.filter (fun i => d i ≠ 0)).card ≤ n →
      (n:ℝ) * (∑ i, d i^2) ≤ R * (∑ i, |d i|)^2)
    (c : Fin N → ℝ) (hc : X *ᵥ c = u) :
    ∃ e, loss X u e ≤ R * (∑ i, |c i|)^2 ∧
      R * (∑ i, |c i|)^2 ≤ R * (N * ∑ i, c i^2) := by
  obtain ⟨e,d,he,hs,hl,hq⟩ := sparse_loss hn hN X u hX c hc
  refine ⟨e,?_,?_⟩
  · rw [hq]
    apply (spread d he hs).trans
    gcongr
  · apply mul_le_mul_of_nonneg_left _ hr
    simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin N => (1:ℝ)) (fun i => |c i|)
end MO492751
end
end

-- Projection
section
open Matrix
noncomputable section
namespace MO492751
variable {n N : ℕ}

theorem projection_sandwich (hn : 0 < n) (hN : n ≤ N)
    (X : Matrix (Fin n) (Fin N) ℝ) (u : Fin n → ℝ)
    (hX : ∀ e, IsUnit (selected X e).det)
    (R : ℝ) (hr : 0 ≤ R)
    (spread : ∀ d : Fin N → ℝ, X *ᵥ d = u →
      (Finset.univ.filter (fun i => d i ≠ 0)).card ≤ n →
      (n:ℝ) * (∑ i, d i^2) ≤ R * (∑ i, |d i|)^2)
    (r : Fin N → ℝ) (D : ℝ) (hd : 0 < D)
    (hD : ∑ i, r i ^ 2 = D) (hXr : X *ᵥ r = D • u)
    (dual : ∀ e, ∀ c, selected X e *ᵥ c = u → (∑ i, r (e i) * c i) = 1) :
    (∀ e, (n:ℝ)/D ≤ loss X u e) ∧ (∃ e, loss X u e ≤ R * N / D) := by
  constructor
  · intro e
    let Y := selected X e
    let c := Y⁻¹ *ᵥ u
    have hc : selected X e *ᵥ c = u := by
      change Y *ᵥ (Y⁻¹ *ᵥ u) = u
      rw [mulVec_mulVec,Y.mul_nonsing_inv (hX e),one_mulVec]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => r (e i)) c
    rw [dual e c hc,one_pow] at h
    have ht : (∑ i, r (e i)^2) ≤ D := by
      rw [← hD,← Finset.sum_map Finset.univ e (fun i => r i^2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hl : 1 ≤ D * ∑ i, c i ^ 2 :=
      h.trans (mul_le_mul_of_nonneg_right ht (by positivity))
    unfold loss
    dsimp only
    rw [square_loss hn _ (hX e) u c hc,div_le_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)]
  · let c := D⁻¹ • r
    have hc : X *ᵥ c = u := by
      rw [show c = D⁻¹ • r from rfl,mulVec_smul,hXr,inv_smul_smul₀ hd.ne']
    obtain ⟨e,he,hb⟩ := selection_bound hn hN X u hX R hr spread c hc
    have hs : (∑ i, c i^2) = D⁻¹ := by
      simp only [c,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,hD]
      field_simp
    refine ⟨e,(he.trans hb).trans_eq ?_⟩
    rw [hs,div_eq_mul_inv,mul_assoc]

end MO492751
end
end

-- Certificate
section
open Matrix
noncomputable section
namespace MO492751
variable {n N : ℕ}

theorem normalized_spread (X : Matrix (Fin n) (Fin N) ℝ) (u : Fin n → ℝ)
    (L : ℝ) (hl : 0 < L)
    (line : ∀ v : Fin N → ℝ, (∑ i, v i ^ 2) = 1 →
      (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ n →
      (∃ t : ℝ, X *ᵥ v = t • u) → L ≤ ∑ i, |v i|)
    (d : Fin N → ℝ) (hd : X *ᵥ d = u)
    (hs : (Finset.univ.filter (fun i => d i ≠ 0)).card ≤ n) :
    (n:ℝ) * (∑ i, d i^2) ≤ ((n:ℝ)/L^2) * (∑ i, |d i|)^2 := by
  let t := Real.sqrt (∑ i, d i^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = ∑ i, d i^2 := Real.sq_sqrt (by positivity)
  suffices h : L*t ≤ ∑ i, |d i| by
    have hq := pow_le_pow_left₀ (mul_nonneg hl.le ht) h 2
    rw [mul_pow,ht2] at hq
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < L^2)]
    nlinarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) n)]
  rcases ht.eq_or_lt with he|he
  · rw [← he,mul_zero]
    positivity
  let v := t⁻¹ • d
  have hv : (∑ i, v i ^ 2) = 1 := by
    simp only [v,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,← ht2]
    field_simp
  have hs' : (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ n := by
    apply le_trans (Finset.card_le_card _) hs
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,right_ne_zero_of_mul (Finset.mem_filter.mp hi).2⟩
  have h := line v hv hs' ⟨t⁻¹,by rw [show v = t⁻¹ • d from rfl,mulVec_smul,hd]⟩
  simp only [v,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos he,← Finset.mul_sum] at h
  rwa [inv_mul_eq_div,le_div_iff₀ he] at h

theorem certificate (hn : 0 < n) (hN : n ≤ N)
    (X : Matrix (Fin n) (Fin N) ℝ) (u y : Fin n → ℝ)
    (hX : ∀ e, IsUnit (selected X e).det)
    (L D : ℝ) (hl : 0 < L) (hd : 0 < D)
    (hy : y ⬝ᵥ u = 1) (hp : X *ᵥ (y ᵥ* X) = D • u)
    (line : ∀ v : Fin N → ℝ, (∑ i, v i ^ 2) = 1 →
      (Finset.univ.filter (fun i => v i ≠ 0)).card ≤ n →
      (∃ t : ℝ, X *ᵥ v = t • u) → L ≤ ∑ i, |v i|) :
    (∀ e, (n:ℝ)/D ≤ loss X u e) ∧
      (∃ e, loss X u e ≤ ((n:ℝ)/L^2)*N/D) := by
  refine projection_sandwich hn hN X u hX _ (by positivity)
    (normalized_spread X u L hl line) (y ᵥ* X) D hd ?_ hp ?_
  · simp_rw [sq]
    change (y ᵥ* X) ⬝ᵥ (y ᵥ* X) = D
    rw [← dotProduct_mulVec,hp,dotProduct_smul,hy,smul_eq_mul,mul_one]
  · intro e c hc
    change (y ᵥ* selected X e) ⬝ᵥ c = 1
    rw [← dotProduct_mulVec,hc,hy]
end MO492751
end
end

-- Moment
section
open MeasureTheory Set
namespace MO492751

private theorem square_vs_pow (n : ℕ) : (n:ℝ)^2 ≤ 2*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : 3 ≤ n
    · have hr : (3:ℝ) ≤ n := by exact_mod_cast hn
      rw [pow_succ (2:ℝ) n]
      push_cast
      nlinarith
    · have : n < 3 := by omega
      interval_cases n <;> norm_num

/-- A union of exponentially rare exceptional supports contributes a bounded
second moment even when the deterministic bound on the ratio grows linearly. -/
theorem ratio_second_moment {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (hc : Fintype.card I ≤ 128^n)
    (bad : I → Set Ω) (hb : ∀ i, MeasurableSet (bad i))
    (hp : ∀ i, μ.real (bad i) ≤ 1/(256:ℝ)^n)
    (R : Ω → ℝ) (hR : Measurable R) (hr : ∀ ω, 0 ≤ R ω ∧ R ω ≤ n)
    (C : ℝ) (good : ∀ ω, (∀ i, ω ∉ bad i) → R ω ≤ C) :
    (∫ ω, R ω ^ 2 ∂μ) ≤ C^2 + 2 := by
  classical
  let f (i : I) := (bad i).indicator (fun _ => (n:ℝ)^2)
  have hf : ∀ i, Integrable (f i) μ :=
    fun i => (integrable_const _).indicator (hb i)
  have fn : ∀ i ω, 0 ≤ f i ω := by
    intro i ω
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hsum : Integrable (fun ω => ∑ i, f i ω) μ :=
    integrable_finsetSum _ fun i _ => hf i
  have hdom : ∀ ω, R ω ^ 2 ≤ C^2 + ∑ i, f i ω := by
    intro ω
    rcases hr ω with ⟨h₀,h₁⟩
    by_cases h : ∀ i, ω ∉ bad i
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ h₀ (good ω h) 2)
        (Finset.sum_nonneg fun i _ => fn i ω)
    push Not at h
    obtain ⟨i,hi⟩ := h
    have ht := Finset.single_le_sum (f:=fun j => f j ω) (fun j _ => fn j ω)
      (Finset.mem_univ i)
    rw [show f i ω = (n:ℝ)^2 from indicator_of_mem hi _] at ht
    exact le_add_of_nonneg_of_le (sq_nonneg _) ((pow_le_pow_left₀ h₀ h₁ 2).trans ht)
  have hri : Integrable (fun ω => R ω^2) μ :=
    (integrable_const ((n:ℝ)^2)).mono' (hR.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hr ω).1 (hr ω).2 2)
  refine (integral_mono hri ((integrable_const (C^2)).add hsum) hdom).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hsum,integral_const]
  simp only [probReal_univ,one_smul]
  apply add_le_add le_rfl
  rw [integral_finsetSum _ fun i _ => hf i]
  calc
    _ ≤ ∑ _i : I, 1/(256:ℝ)^n * n^2 := Finset.sum_le_sum fun i _ => by
      dsimp only [f]
      rw [integral_indicator (hb i),setIntegral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hp i) (sq_nonneg _)
    _ ≤ (128:ℝ)^n * (1/256^n * n^2) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ 2 := by
      rw [show (256:ℝ) = 128*2 by norm_num,mul_pow]
      have h := square_vs_pow n
      field_simp
      linarith

end MO492751
end

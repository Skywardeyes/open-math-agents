import OMAStatements.S_mo_413633

-- Proof formalization: @Skywardeyes. Convergence was proved by Keith Rush, arXiv:2603.19465.
-- Target from @rynkatze, open-math-agents PR #113691.

open Matrix
open scoped MatrixOrder

namespace Mo413633

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem polar_of_gram {Z Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (hgram : Zᵀ * Z = Q * Q) :
    ∃ U : Matrix n n ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ U * Q = Z := by
  have hdet : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hsym : Qᵀ = Q := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  let U := Z * Q⁻¹
  have hU : Uᵀ * U = 1 := by
    dsimp [U]
    rw [transpose_mul, transpose_nonsing_inv, hsym, ← Matrix.mul_assoc, Matrix.mul_assoc Q⁻¹, hgram,
      ← Matrix.mul_assoc Q⁻¹, nonsing_inv_mul _ hdet, one_mul, mul_nonsing_inv _ hdet]
  exact ⟨U, hU, mul_eq_one_comm.mp hU, nonsing_inv_mul_cancel_right Q Z hdet⟩

theorem trace_polar_lower {Q U : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (hU : Uᵀ * U = 1) : (U * Q).trace ≤ Q.trace := by
  have hsym : Qᵀ = Q := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hcongr := (hQ.mul_mul_conjTranspose_same (U - 1)).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one,
    sub_mul, one_mul, mul_sub, sub_mul, sub_mul, mul_one, mul_one,
    trace_sub, trace_sub, trace_sub, trace_mul_cycle, hU, one_mul] at hcongr
  have hcross : (Q * Uᵀ).trace = (U * Q).trace := by
    conv_lhs => rw [← hsym, trace_transpose_mul, trace_mul_comm]
  linarith [hcross]

def IsPos (v : n → ℝ) : Prop := ∀ i, 0 < v i

noncomputable def root (A : Matrix n n ℝ) (v : n → ℝ) : Matrix n n ℝ :=
  CFC.sqrt (diagonal (fun i => Real.sqrt (v i)) * A * diagonal (fun i => Real.sqrt (v i)))

theorem root_data {A : Matrix n n ℝ} {v : n → ℝ} (ha : A.PosDef) (hv : IsPos v) :
    (root A v).PosDef ∧ root A v * root A v =
      diagonal (fun i => Real.sqrt (v i)) * A * diagonal (fun i => Real.sqrt (v i)) := by
  let D : Matrix n n ℝ := diagonal fun i => Real.sqrt (v i)
  have hd : D.PosDef := posDef_diagonal_iff.mpr fun i => Real.sqrt_pos.mpr (hv i)
  have hg : (D * A * D).PosDef := by
    have h := ha.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hd.isStrictlyPositive.isUnit)
    simpa [D, conjTranspose_eq_transpose_of_trivial] using h
  have h := CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp
    hg.isStrictlyPositive
  exact ⟨h.1.posDef, h.2.symm⟩

theorem pair_data {A : Matrix n n ℝ} {v w : n → ℝ} (ha : A.PosDef) (hv : IsPos v)
    (hw : IsPos w) :
    let P := root A v
    let Q := root A w
    let R := diagonal (fun i => Real.sqrt (w i) / Real.sqrt (v i))
    P.PosDef ∧ Q.PosDef ∧ ∃ U : Matrix n n ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ U * Q = P * R := by
  let D : (n → ℝ) → Matrix n n ℝ := fun z => diagonal fun i => Real.sqrt (z i)
  let R : Matrix n n ℝ := diagonal fun i => Real.sqrt (w i) / Real.sqrt (v i)
  let P := root A v
  let Q := root A w
  obtain ⟨hp, hp2⟩ := root_data ha hv
  obtain ⟨hq, hq2⟩ := root_data ha hw
  have hpsym : Pᵀ = P := by
    simpa [conjTranspose_eq_transpose_of_trivial, P] using hp.isHermitian.eq
  have hrd : R * D v = D w := by
    dsimp only [D, R]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hv i)).ne'
  have hdr : D v * R = D w := by
    simpa [D, R, diagonal_mul_diagonal, mul_comm] using hrd
  refine ⟨hp, hq, polar_of_gram hq ?_⟩
  change (P * R)ᵀ * (P * R) = Q * Q
  have hr : Rᵀ = R := by simp [R]
  change P * P = D v * A * D v at hp2
  change Q * Q = D w * A * D w at hq2
  rw [transpose_mul, hr, hpsym, ← Matrix.mul_assoc, Matrix.mul_assoc R P P, hp2,
    ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hrd, Matrix.mul_assoc _ (D v), hdr, hq2]

end Mo413633

namespace Mo413633

open Matrix
open scoped MatrixOrder
variable {n : ℕ}


theorem trace_gram_pos {P C : (Matrix (Fin n) (Fin n) ℝ)} (hp : P.PosDef) (hc : C ≠ 0) :
    0 < (Cᵀ * P * C).trace := by
  have hps : (Cᵀ * P * C).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hp.posSemidef.conjTranspose_mul_mul_same C
  apply lt_of_le_of_ne hps.trace_nonneg
  intro zero
  have h0 := hps.trace_eq_zero_iff.mp zero.symm
  apply hc
  ext i j
  by_contra hij
  have col_ne : (fun k => C k j) ≠ 0 := by
    intro hz
    exact hij (congrFun hz i)
  have hcol := hp.dotProduct_mulVec_pos col_ne
  have hj := congrArg (fun N : (Matrix (Fin n) (Fin n) ℝ) => N j j) h0
  rw [Matrix.mul_assoc] at hj
  have heq : star (fun k => C k j) ⬝ᵥ (P *ᵥ fun k => C k j) = (Cᵀ * (P * C)) j j := by
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply]
  rw [heq] at hcol
  simpa [hj] using hcol

theorem trace_upper_strict {P Q R U : (Matrix (Fin n) (Fin n) ℝ)} (hp : P.PosDef) (hs : Rᵀ = R)
    (hq : Qᵀ = Q) (hu : U * Uᵀ = 1) (hut : Uᵀ * U = 1)
    (hprod : U * Q = P * R) (hne : U ≠ R) :
    2 * Q.trace < P.trace + (R * P * R).trace := by
  have hpt : Pᵀ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hp.isHermitian.eq
  have hcross : Uᵀ * P * R = Q := by
    rw [Matrix.mul_assoc, ← hprod, ← Matrix.mul_assoc, hut, one_mul]
  have hcross' : R * P * U = Q := by
    have h := congrArg Matrix.transpose hcross
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hs, hpt, hq, Matrix.mul_assoc] using h
  have h0 : (Uᵀ * P * U).trace = P.trace := by rw [Matrix.trace_mul_cycle, hu, one_mul]
  have h := trace_gram_pos hp (sub_ne_zero.mpr hne)
  rw [Matrix.transpose_sub, hs, sub_mul, mul_sub, sub_mul, sub_mul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, h0, hcross, hcross'] at h
  linarith

end Mo413633
namespace Mo413633

open Matrix
open scoped MatrixOrder

private theorem sqrt_ratio_sq {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a * (Real.sqrt b / Real.sqrt a) ^ 2 = b := by
  rw [div_pow, Real.sq_sqrt hb, Real.sq_sqrt ha.le]
  field_simp

noncomputable def score {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :=
  2 * (root A v).trace - ∑ i, v i

theorem strict_ascent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosDef)
    {v : Fin n → ℝ} (hv : IsPos v) (hw : IsPos (OMA.S_mo_413633.phi A v))
    (hne : OMA.S_mo_413633.phi A v ≠ v) : score A v < score A (OMA.S_mo_413633.phi A v) := by
  let w := OMA.S_mo_413633.phi A v
  let r (i : Fin n) := Real.sqrt (w i) / Real.sqrt (v i)
  let P := root A v
  let Q := root A w
  obtain ⟨hp,hq,U,hu,_,hm⟩ := pair_data ha hv hw
  have hbound : (P * diagonal r).trace ≤ Q.trace := by
    rw [← show U * Q = P * diagonal r from hm]
    exact trace_polar_lower hq.posSemidef hu
  have htr : (P * diagonal r).trace = ∑ i, w i * r i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    rfl
  rw [htr] at hbound
  have hbase : P.trace = ∑ i, w i := rfl
  have hsq (i : Fin n) : v i * (r i)^2 = w i := sqrt_ratio_sq (hv i) (hw i).le
  have hr (i : Fin n) : 0 < r i := div_pos (Real.sqrt_pos.mpr (hw i)) (Real.sqrt_pos.mpr (hv i))
  have hterm (i : Fin n) : 2*(w i*r i) - 3*w i + v i =
      v i * (r i-1)^2 * (2*r i+1) := by rw [← hsq]; ring
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hdiff : r j ≠ 1 := by
    intro h
    exact hj (by simpa [h] using (hsq j).symm)
  have ht : 0 < ∑ i, (2*(w i*r i) - 3*w i + v i) := by
    apply Finset.sum_pos'
    · intro i _
      rw [hterm]
      exact mul_nonneg (mul_nonneg (hv i).le (sq_nonneg _)) (by linarith [hr i])
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [hterm]
      exact mul_pos (mul_pos (hv j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff))) (by linarith [hr j])
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
  change 2*P.trace - ∑ i, v i < 2*Q.trace - ∑ i, w i
  rw [hbase]
  linarith

theorem strict_max_of_fixed {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosDef)
    {v w : Fin n → ℝ} (hv : IsPos v) (hw : IsPos w)
    (fixed : OMA.S_mo_413633.phi A v = v) (hne : w ≠ v) : score A w < score A v := by
  let r (i : Fin n) := Real.sqrt (w i) / Real.sqrt (v i)
  let P := root A v
  let Q := root A w
  obtain ⟨hp,hq,U,hut,hu,hm⟩ := pair_data ha hv hw
  have hsq (i : Fin n) : v i * (r i)^2 = w i := sqrt_ratio_sq (hv i) (hw i).le
  have hdiag (i : Fin n) : P i i = v i := congrFun fixed i
  have hneU : U ≠ diagonal r := by
    intro heq
    apply hne
    funext i
    have h : (diagonal r)ᵀ * diagonal r = 1 := heq ▸ hut
    have hi := congrArg (fun mat : Matrix (Fin n) (Fin n) ℝ => mat i i) h
    rw [show (diagonal r)ᵀ = diagonal r by simp] at hi
    simp only [Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hi
    have hr : (r i)^2 = 1 := by nlinarith
    simpa [hr] using (hsq i).symm
  have hqt : Qᵀ = Q := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hq.isHermitian.eq
  have h := trace_upper_strict hp (show (diagonal r)ᵀ = diagonal r by simp) hqt hu hut hm hneU
  have hbase : P.trace = ∑ i, v i := Finset.sum_congr rfl fun i _ => hdiag i
  have htr : (diagonal r * P * diagonal r).trace = ∑ i, w i := by
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hdiag]
    nlinarith [hsq i]
  change 2*Q.trace < P.trace + (diagonal r * P * diagonal r).trace at h
  rw [htr, hbase] at h
  change 2*Q.trace - ∑ i, w i < 2*P.trace - ∑ i, v i
  linarith

end Mo413633

open Matrix Set Filter Topology OMA.S_mo_413633
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace LeftToSolve
variable {n : ℕ}



private lemma sqrt_scalar_bounds {B : (Matrix (Fin n) (Fin n) ℝ)} (hb : 0 ≤ B) {a b : ℝ} (_ha : 0 ≤ a) (hb' : 0 ≤ b)
    (lower : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (a^2) ≤ B) (upper : B ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (b^2)) :
    algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) a ≤ CFC.sqrt B ∧ CFC.sqrt B ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) b := by
  have hn := CFC.sqrt_nonneg B
  have spectrumSq {t : ℝ} (ht : t ∈ spectrum ℝ (CFC.sqrt B)) : t ^ 2 ∈ spectrum ℝ B := by
    simpa only [CFC.sq_sqrt B hb] using spectrum.pow_mem_pow (CFC.sqrt B) 2 ht
  constructor
  · refine (algebraMap_le_iff_le_spectrum (IsSelfAdjoint.of_nonneg hn)).2 ?_
    intro t ht
    have h0 := spectrum_nonneg_of_nonneg hn ht
    have h1 := (algebraMap_le_iff_le_spectrum (IsSelfAdjoint.of_nonneg hb)).1 lower _ (spectrumSq ht)
    nlinarith
  · refine (le_algebraMap_iff_spectrum_le (IsSelfAdjoint.of_nonneg hn)).2 ?_
    intro t ht
    have h1 := (le_algebraMap_iff_spectrum_le (IsSelfAdjoint.of_nonneg hb)).1 upper _ (spectrumSq ht)
    nlinarith

private lemma diag_le {v w : (Fin n → ℝ)} (h : v ≤ w) : Matrix.diagonal v ≤ Matrix.diagonal w := by
  rw [Matrix.le_iff, Matrix.diagonal_sub, posSemidef_diagonal_iff]
  exact fun i => sub_nonneg.mpr (h i)

private lemma scalar_diag (r : ℝ) : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) r = Matrix.diagonal (fun _ => r) := by
  rw [Matrix.algebraMap_eq_diagonal]
  rfl

private lemma diag_of_le {A B : (Matrix (Fin n) (Fin n) ℝ)} (h : A ≤ B) (i : Fin n) : A i i ≤ B i i :=
  sub_nonneg.mp ((Matrix.le_iff.mp h).diag_nonneg (i := i))

theorem phi_continuous {A : (Matrix (Fin n) (Fin n) ℝ)} (hA : A.PosDef) : Continuous (phi A) := by
  let D (v : (Fin n → ℝ)) : (Matrix (Fin n) (Fin n) ℝ) := Matrix.diagonal fun i => Real.sqrt (v i)
  have hd : Continuous D := (continuous_pi fun i => Real.continuous_sqrt.comp (continuous_apply i)).matrix_diagonal
  have hD (v : (Fin n → ℝ)) : 0 ≤ D v := (PosSemidef.diagonal (fun i => Real.sqrt_nonneg (v i))).nonneg
  have hb (v : (Fin n → ℝ)) : 0 ≤ D v * A * D v := by
    have h := conjugate_le_conjugate_of_nonneg hA.posSemidef.nonneg (hD v)
    simpa only [mul_zero, zero_mul] using h
  have cont : Continuous (fun v => CFC.sqrt (D v * A * D v)) :=
    CFC.continuousOn_sqrt.comp_continuous ((hd.mul continuous_const).mul hd) hb
  exact continuous_pi (fun i => cont.matrix_elem i i)

theorem phi_box {A : (Matrix (Fin n) (Fin n) ℝ)} (hA : A.PosDef) {l u : ℝ}
    (hl : 0 < l) (hu : 0 ≤ u)
    (lower : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) l ≤ A) (upper : A ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) u) :
    MapsTo (phi A) (Icc (fun _ => l : (Fin n → ℝ)) (fun _ => u))
      (Icc (fun _ => l : (Fin n → ℝ)) (fun _ => u)) := by
  intro v hv
  let D : (Matrix (Fin n) (Fin n) ℝ) := Matrix.diagonal fun i => Real.sqrt (v i)
  have hD : 0 ≤ D := (PosSemidef.diagonal (fun i => Real.sqrt_nonneg (v i))).nonneg
  have hp (i : Fin n) : 0 ≤ v i := hl.le.trans (hv.1 i)
  have expand (c : ℝ) : D * algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) c * D = Matrix.diagonal (fun i => c * v i) := by
    rw [scalar_diag]; dsimp [D]; simp only [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [mul_comm (Real.sqrt _), mul_assoc, Real.mul_self_sqrt (hp i)]
  have hL := conjugate_le_conjugate_of_nonneg lower hD
  have hU := conjugate_le_conjugate_of_nonneg upper hD
  rw [expand] at hL hU
  have la : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (l^2) ≤ D*A*D := by
    rw [scalar_diag]; apply le_trans _ hL; apply diag_le
    exact fun i => by simpa only [pow_two] using mul_le_mul_of_nonneg_left (hv.1 i) hl.le
  have ua : D*A*D ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (u^2) := by
    rw [scalar_diag]; apply le_trans hU; apply diag_le
    exact fun i => by simpa only [pow_two] using mul_le_mul_of_nonneg_left (hv.2 i) hu
  have hB := conjugate_le_conjugate_of_nonneg hA.posSemidef.nonneg hD
  simp only [mul_zero, zero_mul] at hB
  obtain ⟨left, right⟩ := sqrt_scalar_bounds hB hl.le hu la ua
  rw [scalar_diag] at left right
  exact ⟨fun i => by simpa only [phi, D, diagonal_apply_eq] using diag_of_le left i,
      fun i => by simpa only [phi, D, diagonal_apply_eq] using diag_of_le right i⟩

/-- A positive seed lies in a compact invariant subset of the strictly positive cone. -/
theorem exists_invariant_box [Nonempty (Fin n)] {A : (Matrix (Fin n) (Fin n) ℝ)} (hA : A.PosDef)
    {v : (Fin n → ℝ)} (hv : IsPos v) :
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ v ∈ K ∧
      (∀ x ∈ K, IsPos x) ∧ MapsTo (phi A) K K ∧ ContinuousOn (phi A) K := by
  classical
  obtain ⟨a, ha, hlow⟩ := (CFC.exists_pos_algebraMap_le_iff hA.isStrictlyPositive.isSelfAdjoint).2
    (fun t ht => hA.isStrictlyPositive.spectrum_pos ht)
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image v Finset.univ_nonempty
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image v Finset.univ_nonempty
  let l := min a (v i)
  let u := max ‖A‖ (v j)
  have hl : 0 < l := lt_min ha (hv i)
  have hu : 0 ≤ u := (norm_nonneg _).trans (le_max_left _ _)
  have low : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) l ≤ A := by
    apply le_trans _ hlow
    rw [scalar_diag, scalar_diag]; exact diag_le (fun _ => min_le_left _ _)
  have high : A ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) u := by
    refine (le_algebraMap_iff_spectrum_le hA.isStrictlyPositive.isSelfAdjoint).2 ?_
    intro t ht
    exact (Real.le_norm_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans (le_max_left _ _))
  refine ⟨Icc (fun _ => l) (fun _ => u), isCompact_Icc,
    ⟨fun k => (min_le_right _ _).trans (hi k (Finset.mem_univ _)),
     fun k => (hj k (Finset.mem_univ _)).trans (le_max_right _ _)⟩, ?_,
    phi_box hA hl hu low high, (phi_continuous hA).continuousOn⟩
  exact fun x hx k => hl.trans_le (hx.1 k)

end LeftToSolve

open Set Filter Function Topology

namespace LeftToSolve

/-- A continuous real ascent function with strict ascent away from fixed points forces every
orbit in a nonempty compact invariant set to converge if there is at most one fixed point. -/
theorem convergence_of_strict_ascent {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) {f : X → X} (maps : MapsTo f K K)
    (hf : ContinuousOn f K) {H : X → ℝ} (hH : ContinuousOn H K)
    (ascent : ∀ x ∈ K, H x ≤ H (f x))
    (strict : ∀ x ∈ K, H (f x) = H x → f x = x)
    (unique : ∀ x ∈ K, ∀ y ∈ K, f x = x → f y = y → x = y) :
    ∃ p ∈ K, f p = p ∧ ∀ x ∈ K, Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 p) := by
  obtain ⟨p, hp, htop⟩ := hK.exists_isMaxOn hne hH
  have hfix : f p = p := strict p hp (le_antisymm (htop (maps hp)) (ascent p hp))
  refine ⟨p, hp, hfix, ?_⟩
  intro x hx
  let u (n : ℕ) := f^[n] x
  have hu (n : ℕ) : u n ∈ K := maps.iterate n hx
  have step (n : ℕ) : f (u n) = u (n + 1) := (Function.iterate_succ_apply' f n x).symm
  let a (n : ℕ) := H (u n)
  have mono : Monotone a := monotone_nat_of_le_succ (fun n => by
    change H (u n) ≤ H (u (n+1))
    rw [← step]
    exact ascent _ (hu n))
  have bounded : BddAbove (range a) := ⟨H p, by
    rintro _ ⟨n, rfl⟩
    exact htop (hu n)⟩
  have limit := tendsto_atTop_ciSup mono bounded
  apply hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hu)
  intro y hy hcluster
  apply unique y hy p hp _ hfix
  apply strict y hy
  obtain ⟨σ, hσ, hsub⟩ := hcluster.tendsto_subseq
  have within : Tendsto (u ∘ σ) atTop (𝓝[K] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsub, Eventually.of_forall (fun n => hu (σ n))⟩
  have first : H y = ⨆ n, a n :=
    tendsto_nhds_unique ((hH y hy).tendsto.comp within) (limit.comp hσ.tendsto_atTop)
  have hfH := hH.comp hf maps
  have second : Tendsto (fun n => H (f (u (σ n)))) atTop (𝓝 (H (f y))) :=
    (hfH y hy).tendsto.comp within
  have shifted : Tendsto (fun n => H (f (u (σ n)))) atTop (𝓝 (⨆ n, a n)) := by
    simpa only [step, a, Function.comp_def] using
      (limit.comp ((tendsto_add_atTop_nat 1).comp hσ.tendsto_atTop))
  exact (tendsto_nhds_unique second shifted).trans first.symm

end LeftToSolve
namespace Mo413633
open Set Filter Topology OMA.S_mo_413633
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

private theorem fixed_unique (ha : A.PosDef) {v w : Fin n → ℝ}
    (hv : IsPos v) (hw : IsPos w) (fv : phi A v = v) (fw : phi A w = w) : v = w := by
  by_contra h
  exact (lt_asymm (strict_max_of_fixed ha hv hw fv (Ne.symm h)))
    (strict_max_of_fixed ha hw hv fw h)

private theorem orbit_limit [Nonempty (Fin n)] (ha : A.PosDef) {v : Fin n → ℝ}
    (hv : IsPos v) :
    ∃ p, IsPos p ∧ phi A p = p ∧ Tendsto (fun k : ℕ => (phi A)^[k] v) atTop (𝓝 p) := by
  obtain ⟨K, comp, vk, pos, maps, cont⟩ := LeftToSolve.exists_invariant_box ha hv
  have hc : Continuous (score A) := by
    change Continuous (fun x => 2 * (∑ i, phi A x i) - ∑ i, x i)
    exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp (LeftToSolve.phi_continuous ha))).sub
        (continuous_finsetSum _ fun i _ => continuous_apply i)
  have improves (x) (hx : x ∈ K) (h : phi A x ≠ x) : score A x < score A (phi A x) :=
    strict_ascent ha (pos _ hx) (pos _ (maps hx)) h
  have asc (x) (hx : x ∈ K) : score A x ≤ score A (phi A x) := by
    by_cases f : phi A x = x
    · simp [f]
    · exact (improves _ hx f).le
  have eqfixed (x) (hx : x ∈ K) (h : score A (phi A x) = score A x) : phi A x = x := by
    by_contra f
    exact (improves _ hx f).ne h.symm
  obtain ⟨p, pk, fp, lim⟩ := LeftToSolve.convergence_of_strict_ascent comp ⟨v,vk⟩
    maps cont hc.continuousOn asc eqfixed
    (fun x hx y hy => fixed_unique ha (pos x hx) (pos y hy))
  exact ⟨p,pos _ pk,fp,lim _ vk⟩
end Mo413633

open Filter Topology OMA.S_mo_413633 in
theorem OMA.solution : type_of% @OMA.S_mo_413633.main := by
  intro n A ha
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    let _ := h
    let p : Fin n → ℝ := fun _ => 1
    refine ⟨p, fun _ => zero_lt_one, Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    intro x _
    simpa only [show (fun k : ℕ => (phi A)^[k] x) = (fun _ : ℕ => p) from
      funext (fun _ => Subsingleton.elim _ _)] using (tendsto_const_nhds (x := p) (f := atTop (α := ℕ)))
  | inr h =>
    let _ := h
    obtain ⟨p, hp, fp, _⟩ := Mo413633.orbit_limit (v := fun _ => 1) ha (fun _ => zero_lt_one)
    refine ⟨p, hp, fp, fun w hw fw => Mo413633.fixed_unique ha hw hp fw fp, ?_⟩
    intro x hx
    obtain ⟨q, hq, fq, lim⟩ := Mo413633.orbit_limit ha hx
    rwa [Mo413633.fixed_unique ha hq hp fq fp] at lim

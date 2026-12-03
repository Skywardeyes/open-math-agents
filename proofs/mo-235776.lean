import OMAStatements.S_mo_235776
import Mathlib

/-!
# Convex hull edges and labelled length sums

Manfred Weis's problem and original test
https://mathoverflow.net/questions/235776
https://mathoverflow.net/a/235765

The perturbation argument extends Günter Rote's four-point observation
https://mathoverflow.net/a/122034

Formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- Avoidance
section
open Set Filter Topology
open scoped BigOperators

namespace MO235776

private theorem analytic_distance {a z : ℂ} (h : z ≠ a) :
    AnalyticAt ℝ (fun w : ℂ => dist w a) z :=
  (contDiffAt_id.dist ℝ contDiffAt_const h).analyticAt

private theorem distance_cusp (a : ℂ) :
    ¬ DifferentiableAt ℝ (fun w : ℂ => dist w a) a := by
  intro h
  have ht : DifferentiableAt ℝ (fun w : ℂ => w + a) 0 := by fun_prop
  have hh : DifferentiableAt ℝ (fun w : ℂ => dist w a) ((0 : ℂ) + a) := by simpa using h
  have hc := hh.comp (0 : ℂ) ht
  apply not_differentiableAt_norm_zero ℂ
  simpa [Function.comp_def, dist_eq_norm] using hc

/-- A nontrivial combination of distances to distinct planar anchors cannot be constant on
an open set. The individual distance to each anchor has a cusp at its own centre. -/
theorem distance_form_dense {I : Type*} [Fintype I] (q : I → ℂ)
    (hq : Function.Injective q) (c : I → ℝ) (hc : ∃ i, c i ≠ 0) (b : ℝ) :
    Dense {z : ℂ | (∑ i, c i * dist z (q i)) ≠ b} := by
  classical
  rw [dense_iff_inter_open]
  intro U hU hUo
  by_contra hn
  have hconst : ∀ z ∈ U, (∑ i, c i * dist z (q i)) = b := by
    intro z hz
    by_contra he
    exact hn ⟨z, hz, he⟩
  let D : Set ℂ := (Set.range q)ᶜ
  have hD : Dense D := (Set.countable_range q).dense_compl ℝ
  have hpre : IsPreconnected D :=
    ((Set.countable_range q).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  obtain ⟨z, hzU, hzD⟩ := hD.inter_open_nonempty U hU hUo
  have han : AnalyticOnNhd ℝ (fun w : ℂ => ∑ i, c i * dist w (q i)) D := by
    intro w hw
    exact Finset.univ.analyticAt_fun_sum fun i _ =>
      analyticAt_const.mul (analytic_distance fun he => hw ⟨i, he.symm⟩)
  have hlocal : (fun w : ℂ => ∑ i, c i * dist w (q i)) =ᶠ[𝓝 z] fun _ => b :=
    Filter.mem_of_superset (hU.mem_nhds hzU) hconst
  have heq := han.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => b)
    analyticOnNhd_const hpre hzD hlocal
  have hsum : ∀ w : ℂ, (∑ i, c i * dist w (q i)) = b := by
    intro w
    exact heq.closure (by fun_prop) continuous_const (hD w)
  obtain ⟨j, hj⟩ := hc
  let rem := fun w : ℂ => ∑ i ∈ Finset.univ.erase j, c i * dist w (q i)
  have hr : DifferentiableAt ℝ rem (q j) := by
    apply DifferentiableAt.fun_sum
    intro i hi
    apply DifferentiableAt.const_mul
    exact (analytic_distance (hq.ne (Finset.ne_of_mem_erase hi).symm)).differentiableAt
  have hsplit (w : ℂ) : dist w (q j) = (b - rem w) / c j := by
    apply (eq_div_iff hj).mpr
    have h := Finset.sum_erase_add Finset.univ (fun i => c i * dist w (q i))
      (Finset.mem_univ j)
    rw [hsum w] at h
    dsimp [rem]
    linarith [mul_comm (c j) (dist w (q j))]
  apply distance_cusp (q j)
  rw [show (fun w : ℂ => dist w (q j)) = _ from funext hsplit]
  simp only [div_eq_mul_inv]
  fun_prop

/-- Even countably many nonconstant distance tests can all be avoided while restricting
the new point to any prescribed nonempty open set. -/
theorem exists_avoiding_distances {I J : Type*} [Fintype I] [Countable J] (q : I → ℂ)
    (hq : Function.Injective q) (c : J → I → ℝ) (hc : ∀ j, ∃ i, c j i ≠ 0) (b : J → ℝ)
    {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ z ∈ U, ∀ j, (∑ i, c j i * dist z (q i)) ≠ b j := by
  let S (j : J) := {z : ℂ | (∑ i, c j i * dist z (q i)) ≠ b j}
  have hop (j : J) : IsOpen (S j) := isOpen_ne_fun (by fun_prop) continuous_const
  have hd := dense_iInter_of_isOpen hop (fun j => distance_form_dense q hq (c j) (hc j) (b j))
  obtain ⟨z, hzU, hz⟩ := hd.inter_open_nonempty U ho hu
  exact ⟨z, hzU, Set.mem_iInter.mp hz⟩

end MO235776
end

-- Generic
section
open Set
open scoped BigOperators

namespace MO235776

/-- The coefficients on edges with the larger endpoint first give a unique signed encoding. -/
noncomputable def lengthForm {n : ℕ} (q : Fin n → ℂ) (c : Fin n → Fin n → ℤ) : ℝ :=
  ∑ i, ∑ j, if j < i then (c i j : ℝ) * dist (q i) (q j) else 0

theorem continuous_lengthForm {n : ℕ} (c : Fin n → Fin n → ℤ) :
    Continuous (fun q : Fin n → ℂ => lengthForm q c) := by
  unfold lengthForm
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  by_cases hj : j < i <;> simp only [hj, if_true, if_false] <;> fun_prop

private theorem lengthForm_snoc {n : ℕ} (q : Fin n → ℂ) (z : ℂ)
    (c : Fin (n+1) → Fin (n+1) → ℤ) :
    lengthForm (Fin.snoc q z) c =
      lengthForm q (fun i j => c i.castSucc j.castSucc) +
      ∑ j : Fin n, (c (Fin.last n) j.castSucc : ℝ) * dist z (q j) := by
  unfold lengthForm
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_castSucc]
    simp [not_lt_of_ge (Fin.le_last _)]
  · rw [Fin.sum_univ_castSucc]
    simp

/-- In a configuration with three distinguished initial vertices, all exact rational length
relations involve only edges among those three vertices. -/
def GenericOverThree {n : ℕ} (q : Fin n → ℂ) : Prop :=
  ∀ c : Fin n → Fin n → ℤ, lengthForm q c = 0 →
    ∀ i : Fin n, 3 ≤ i.val → ∀ j < i, c i j = 0

private theorem generic_add {n : ℕ} (q : Fin n → ℂ) (hq : Function.Injective q)
    (hg : GenericOverThree q) :
    ∃ z : ℂ, 0 < z.im ∧ z ∉ Set.range q ∧ GenericOverThree (Fin.snoc q z) := by
  classical
  let J := (Fin n → Fin n → ℤ) × {c : Fin n → ℤ // ∃ i, c i ≠ 0}
  let U : Set ℂ := {z | 0 < z.im} ∩ (Set.range q)ᶜ
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
      (Set.finite_range q).isClosed.isOpen_compl
  have hUne : U.Nonempty := ((Set.countable_range q).dense_compl ℝ).inter_open_nonempty _
    (isOpen_lt continuous_const Complex.continuous_im)
    ⟨Complex.I, by simp⟩
  obtain ⟨z, hz, hav⟩ := exists_avoiding_distances (J := J) q hq
    (fun c i => (c.2.val i : ℝ)) (fun c => by
      obtain ⟨i, hi⟩ := c.2.property
      exact ⟨i, by exact_mod_cast hi⟩) (fun c => -lengthForm q c.1) hU hUne
  refine ⟨z, hz.1, hz.2, ?_⟩
  intro c hc
  let d : Fin n → Fin n → ℤ := fun i j => c i.castSucc j.castSucc
  let v : Fin n → ℤ := fun j => c (Fin.last n) j.castSucc
  have heq := (lengthForm_snoc q z c).symm.trans hc
  have hv : ∀ j, v j = 0 := by
    by_contra! he
    have hne := hav ((d,⟨v, he⟩) : J)
    apply hne
    change (∑ j, (v j : ℝ) * dist z (q j)) = -lengthForm q d
    change lengthForm q d + (∑ j, (v j : ℝ) * dist z (q j)) = 0 at heq
    linarith
  have hd : lengthForm q d = 0 := by
    change lengthForm q d + (∑ j, (v j : ℝ) * dist z (q j)) = 0 at heq
    simpa [hv] using heq
  intro i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · intro _ j hj
    obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last hj.ne
    exact hv b
  · intro h j hj
    have hjl := (lt_of_lt_of_le hj (Fin.le_last _)).ne
    obtain ⟨b, rfl⟩ := Fin.eq_castSucc_of_ne_last hjl
    exact hg d hd a h b (Fin.castSucc_lt_castSucc_iff.mp hj)

private lemma injective_snoc {n : ℕ} (q : Fin n → ℂ) (hq : Function.Injective q)
    (z : ℂ) (hz : z ∉ Set.range q) : Function.Injective (Fin.snoc q z) := by
  intro i j
  refine Fin.lastCases ?_ (fun a => ?_) i <;>
    refine Fin.lastCases ?_ (fun b => ?_) j
  · simp
  · simp only [Fin.snoc_last, Fin.snoc_castSucc]
    exact fun h => False.elim (hz ⟨_, h.symm⟩)
  · simp only [Fin.snoc_last, Fin.snoc_castSucc]
    exact fun h => False.elim (hz ⟨_, h⟩)
  · simp only [Fin.snoc_castSucc]
    exact fun h => congrArg Fin.castSucc (hq h)

/-- Add arbitrarily many anchors above the real axis to any three distinct base points, while
preserving the rational independence of all new distances over the old lengths. -/
theorem generic_configuration (q₀ : Fin 3 → ℂ) (h₀ : Function.Injective q₀) (m : ℕ) :
    ∃ q : Fin (m+3) → ℂ, Function.Injective q ∧ GenericOverThree q ∧
      (∀ i : Fin 3, q ⟨i.val, by omega⟩ = q₀ i) ∧
      ∀ i, 3 ≤ i.val → 0 < (q i).im := by
  induction m with
  | zero =>
    refine ⟨q₀, h₀, ?_, fun _ => rfl, ?_⟩
    · intro c hc i hi
      omega
    · intro i hi
      omega
  | succ m ih =>
    obtain ⟨q, hq, hg, hbase, hupper⟩ := ih
    obtain ⟨z, hpos, hz, hgen⟩ := generic_add q hq hg
    refine ⟨Fin.snoc q z, injective_snoc q hq z hz, hgen, ?_, ?_⟩
    · intro i
      let j : Fin (m+3) := ⟨i.val, by omega⟩
      exact (Fin.snoc_castSucc (α := fun _ : Fin ((m+3)+1) => ℂ) z q j).trans (hbase i)
    · intro i
      refine Fin.lastCases (by simpa using hpos) (fun j => ?_) i
      simpa using hupper j

end MO235776
end

-- GeneralPosition
section
open Set Filter Topology
open scoped BigOperators

namespace MO235776

def triangleCoefficients {n : ℕ} (a b c : Fin n) (u v w : ℤ) (i j : Fin n) : ℤ :=
  (if i = b ∧ j = a then u else 0) +
  (if i = c ∧ j = a then v else 0) +
  (if i = c ∧ j = b then w else 0)

theorem lengthForm_one {n : ℕ} (q : Fin n → ℂ) {a b : Fin n} (h : a < b) (u : ℤ) :
    lengthForm q (fun i j => if i = b ∧ j = a then u else 0) =
      (u : ℝ)*dist (q b) (q a) := by
  classical
  unfold lengthForm
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp [h]
    · intro k _ hk
      simp [hk]
    · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem lengthForm_add {n : ℕ} (q : Fin n → ℂ) (c d : Fin n → Fin n → ℤ) :
    lengthForm q (fun i j => c i j + d i j) = lengthForm q c + lengthForm q d := by
  simp only [lengthForm, Int.cast_add, add_mul, ← Finset.sum_add_distrib]
  congr 1
  ext i
  congr 1
  ext j
  split <;> simp

theorem lengthForm_triangle {n : ℕ} (q : Fin n → ℂ) {a b c : Fin n}
    (hab : a < b) (hbc : b < c) (u v w : ℤ) :
    lengthForm q (triangleCoefficients a b c u v w) =
      (u:ℝ)*dist (q b) (q a) + (v:ℝ)*dist (q c) (q a) + (w:ℝ)*dist (q c) (q b) := by
  unfold triangleCoefficients
  rw [lengthForm_add,lengthForm_add,lengthForm_one q hab,
    lengthForm_one q (hab.trans hbc),lengthForm_one q hbc]

/-- No triple with an added point can be flat: its largest-indexed vertex contributes
two signed edges to a would-be triangle equality. -/
theorem generic_not_collinear {n : ℕ} {q : Fin n → ℂ} (hg : GenericOverThree q)
    {a b c : Fin n} (hab : a < b) (hbc : b < c) (hc : 3 ≤ c.val) :
    ¬ Collinear ℝ ({q a, q b, q c} : Set ℂ) := by
  have hne (u v w : ℤ) (hw : w ≠ 0) :
      (u:ℝ)*dist (q b) (q a) + (v:ℝ)*dist (q c) (q a) + (w:ℝ)*dist (q c) (q b) ≠ 0 := by
    intro he
    rw [← lengthForm_triangle q hab hbc] at he
    have hzero := hg _ he c hc b hbc
    simp [triangleCoefficients,hbc.ne.symm,hab.ne.symm,hw] at hzero
  intro hh
  rcases hh.wbtw_or_wbtw_or_wbtw with h | h | h
  · have hd := h.dist_add_dist
    rw [dist_comm (q a) (q b),dist_comm (q b) (q c),dist_comm (q a) (q c)] at hd
    apply hne 1 (-1) 1 (by decide)
    norm_num
    linarith
  · have hd := h.dist_add_dist
    rw [dist_comm (q b) (q c)] at hd
    apply hne (-1) 1 1 (by decide)
    norm_num
    linarith
  · have hd := h.dist_add_dist
    rw [dist_comm (q a) (q b)] at hd
    apply hne 1 1 (-1) (by decide)
    norm_num
    linarith

end MO235776
end

-- Perturb
section
open Set Filter Topology
open scoped BigOperators ComplexConjugate

namespace MO235776

/-- Move one point vertically, leaving every other label fixed. -/
noncomputable def bumped {n : ℕ} (q : Fin n → ℂ) (k : Fin n) (t : ℝ) : Fin n → ℂ :=
  Function.update q k ((t : ℂ)*Complex.I)

theorem continuous_bumped {n : ℕ} (q : Fin n → ℂ) (k : Fin n) :
    Continuous (bumped q k) := by
  apply continuous_pi_iff.mpr
  intro i
  by_cases h : i = k
  · subst i
    simp only [bumped, Function.update_self]
    fun_prop
  · simp [bumped, Function.update_of_ne h, continuous_const]

theorem bumped_zero {n : ℕ} (q : Fin n → ℂ) (k : Fin n) (hk : q k = 0) :
    bumped q k 0 = q := by
  funext i
  by_cases hi : i = k <;> simp [bumped, Function.update, hi, hk]

private theorem conj_bumped {n : ℕ} (q : Fin n → ℂ) (k i : Fin n)
    (hi : (q i).im = 0) (t : ℝ) : conj (bumped q k t i) = bumped q k (-t) i := by
  by_cases hik : i = k
  · subst i
    apply Complex.ext <;> simp [bumped]
  · apply Complex.ext <;> simp [bumped, Function.update_of_ne hik, hi]

private theorem form_equal_if_baseline_zero {n : ℕ} (q : Fin n → ℂ) (k : Fin n)
    (hg : GenericOverThree q) (hreal : ∀ i : Fin n, i.val < 3 → (q i).im = 0)
    (c : Fin n → Fin n → ℤ) (hzc : lengthForm q c = 0) (t : ℝ) :
    lengthForm (bumped q k t) c = lengthForm (bumped q k (-t)) c := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j < i
  · simp only [hji, if_true]
    by_cases hi : 3 ≤ i.val
    · simp [hg c hzc i hi j hji]
    · have ri := hreal i (by omega)
      have rj := hreal j (lt_trans hji (by omega))
      rw [← conj_bumped q k i ri t, ← conj_bumped q k j rj t, Complex.dist_conj_conj]
  · simp [hji]

/-- Every fixed finite family of integer-linear comparisons has identical outcomes on both
sides of the supporting line for sufficiently small opposite displacements. -/
theorem sign_stable {n : ℕ} (q : Fin n → ℂ) (k : Fin n) (hk : q k = 0)
    (hg : GenericOverThree q) (hreal : ∀ i : Fin n, i.val < 3 → (q i).im = 0)
    (F : Finset (Fin n → Fin n → ℤ)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ c ∈ F, SignType.sign (lengthForm (bumped q k t) c) =
        SignType.sign (lengthForm (bumped q k (-t)) c) := by
  apply (Filter.eventually_all_finset _).2
  intro c _
  by_cases hc : lengthForm q c = 0
  · exact Filter.Eventually.of_forall fun t =>
      congrArg SignType.sign (form_equal_if_baseline_zero q k hg hreal c hc t)
  · have hcont : ContinuousAt (fun t : ℝ => SignType.sign (lengthForm (bumped q k t) c)) 0 :=
      (continuousAt_sign_of_ne_zero (by simpa [bumped_zero q k hk] using hc)).comp
        ((continuous_lengthForm c).comp (continuous_bumped q k)).continuousAt
    have he := hcont.tendsto
    rw [nhds_discrete SignType, Filter.tendsto_pure] at he
    have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    filter_upwards [he, ht.eventually he] with t hp hm
    exact hp.trans hm.symm

end MO235776
end

-- Counterexample
section
open Set Filter Topology

namespace MO235776

/-- Distinct triples have nonzero area, expressed without choosing an orientation. -/
def GeneralPosition {n : ℕ} (q : Fin n → ℂ) : Prop :=
  ∀ a b c, a < b → b < c → ¬ Collinear ℝ ({q a,q b,q c} : Set ℂ)

/-- The oriented line through the two base points is a supporting line of the point set. -/
def SupportsRealAxis {n : ℕ} (q : Fin n → ℂ) : Prop :=
  (∀ i, 0 ≤ (q i).im) ∨ (∀ i, (q i).im ≤ 0)

private def basePoints : Fin 3 → ℂ := ![-1,1,0]

private lemma base_injective : Function.Injective basePoints := by
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [basePoints]

private theorem lifted_triangle {t : ℝ} (ht : t ≠ 0) :
    ¬ Collinear ℝ ({-1,1,(t : ℂ)*Complex.I} : Set ℂ) := by
  intro h
  have hm := h.mem_affineSpan_of_mem_of_ne (p₁ := (-1 : ℂ)) (p₂ := 1)
    (p₃ := (t:ℂ)*Complex.I) (by simp) (by simp) (by simp) (by norm_num)
  obtain ⟨r, e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  have hi := congrArg Complex.im e
  simp [AffineMap.lineMap_apply_module,Complex.real_smul] at hi
  exact ht hi.symm

private theorem locally_noncollinear {n : ℕ} (q : Fin n → ℂ) (k a b c : Fin n)
    (hk : q k = 0) (hg : ¬Collinear ℝ ({q a,q b,q c} : Set ℂ)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ¬ Collinear ℝ
      ({bumped q k t a,bumped q k t b,bumped q k t c} : Set ℂ) := by
  let f := fun t : ℝ => (![bumped q k t a,bumped q k t b,bumped q k t c] : Fin 3 → ℂ)
  have hf : Continuous f := by
    apply continuous_pi_iff.mpr
    intro i
    fin_cases i <;> simpa [f] using
      (show Continuous (fun t => bumped q k t _) from
        (continuous_apply _).comp (continuous_bumped q k))
  have hmem : AffineIndependent ℝ (f 0) := by
    simpa [f,bumped_zero q k hk,affineIndependent_iff_not_collinear_set] using hg
  have ho : IsOpen {p : Fin 3 → ℂ | AffineIndependent ℝ p} :=
    isOpen_setOfPred_affineIndependent
  have hev := hf.continuousAt (ho.mem_nhds hmem)
  filter_upwards [hev] with t ht
  exact affineIndependent_iff_not_collinear_set.mp ht

private theorem eventually_injective {n : ℕ} (q : Fin n → ℂ) (hq : Function.Injective q)
    (k : Fin n) (hk : q k = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (bumped q k t) := by
  have hi (a b : Fin n) : ∀ᶠ t in 𝓝 (0 : ℝ), bumped q k t a = bumped q k t b → a = b := by
    by_cases hab : a = b
    · simp [hab]
    · have ho : IsOpen {t : ℝ | bumped q k t a ≠ bumped q k t b} :=
        isOpen_ne_fun ((continuous_apply a).comp (continuous_bumped q k))
          ((continuous_apply b).comp (continuous_bumped q k))
      have hz : (0 : ℝ) ∈ {t : ℝ | bumped q k t a ≠ bumped q k t b} := by
        simpa [bumped_zero q k hk] using hq.ne hab
      filter_upwards [ho.mem_nhds hz] with t ht
      exact fun h => (ht h).elim
  exact Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr (hi a)

private theorem eventually_general {m : ℕ} (q : Fin (m+4) → ℂ)
    (hg : GenericOverThree q)
    (hbase : ∀ i : Fin 3, q ⟨i.val,by omega⟩ = basePoints i) :
    let k : Fin (m+4) := ⟨2,by omega⟩
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → GeneralPosition (bumped q k t) := by
  let k : Fin (m+4) := ⟨2,by omega⟩
  have hk : q k = 0 := hbase 2
  have H (a b c : Fin (m+4)) : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → a < b → b < c →
      ¬ Collinear ℝ ({bumped q k t a,bumped q k t b,bumped q k t c} : Set ℂ) := by
    by_cases h : a < b ∧ b < c
    · by_cases hc : 3 ≤ c.val
      · filter_upwards [locally_noncollinear q k a b c hk (generic_not_collinear hg h.1 h.2 hc)]
          with t ht using fun _ _ _ => ht
      · have ha : a = ⟨0,by omega⟩ := Fin.ext (by change a.val = 0; omega)
        have hb : b = ⟨1,by omega⟩ := Fin.ext (by change b.val = 1; omega)
        have hc' : c = k := Fin.ext (by dsimp [k]; omega)
        have hka : (⟨0,by omega⟩ : Fin (m+4)) ≠ k := by simp [k,Fin.ext_iff]
        have hkb : (⟨1,by omega⟩ : Fin (m+4)) ≠ k := by simp [k,Fin.ext_iff]
        have hA : q ⟨0,by omega⟩ = -1 := hbase 0
        have hB : q ⟨1,by omega⟩ = 1 := hbase 1
        exact Filter.Eventually.of_forall fun t ht _ _ => by
          rw [ha,hb,hc']
          simpa only [bumped,Function.update_of_ne hka,Function.update_of_ne hkb,
            Function.update_self,hA,hB] using lifted_triangle ht
    · exact Filter.Eventually.of_forall fun _ _ hab hbc => (h ⟨hab,hbc⟩).elim
  have hall := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
    Filter.eventually_all.mpr (H a b)
  filter_upwards [hall] with t ht
  exact fun ht0 a b c => ht a b c ht0

/-- Arbitrarily large, labelled configurations with identical finite integer-linear comparison
data and a different answer to the supporting-edge test for the *same labelled pair*. -/
theorem indistinguishable_configurations (m : ℕ) (F : Finset (Fin (m+4) → Fin (m+4) → ℤ)) :
    ∃ q r : Fin (m+4) → ℂ, Function.Injective q ∧ Function.Injective r ∧
      GeneralPosition q ∧ GeneralPosition r ∧
      (q ⟨0,by omega⟩ = -1 ∧ r ⟨0,by omega⟩ = -1) ∧
      (q ⟨1,by omega⟩ = 1 ∧ r ⟨1,by omega⟩ = 1) ∧
      SupportsRealAxis q ∧ ¬SupportsRealAxis r ∧
      (∀ i, i.val ≠ 0 → i.val ≠ 1 → 0 < (q i).im) ∧
      (r ⟨2,by omega⟩).im < 0 ∧ 0 < (r ⟨3,by omega⟩).im ∧
      ∀ c ∈ F, SignType.sign (lengthForm q c) = SignType.sign (lengthForm r c) := by
  obtain ⟨q, hq, hg, hb, hu⟩ := generic_configuration basePoints base_injective (m+1)
  let k : Fin (m+4) := ⟨2,by omega⟩
  let j : Fin (m+4) := ⟨3,by omega⟩
  have hk : q k = 0 := hb 2
  have hA : q ⟨0,by omega⟩ = -1 := hb 0
  have hB : q ⟨1,by omega⟩ = 1 := hb 1
  have hreal (i : Fin (m+4)) (hi : i.val < 3) : (q i).im = 0 := by
    let l : Fin 3 := ⟨i.val,hi⟩
    have hh : q i = basePoints l := hb l
    have hbim (v : Fin 3) : (basePoints v).im = 0 := by
      fin_cases v <;> norm_num [basePoints]
    exact hh ▸ hbim l
  have H := (sign_stable q k hk hg hreal F).and ((eventually_injective q hq k hk).and
    (eventually_general q hg hb))
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨t, ⟨ht, hminus⟩, hpos⟩ := ((H.and (hneg.eventually H)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) |>.and self_mem_nhdsWithin).exists
  change 0 < t at hpos
  have h0 : (⟨0,by omega⟩ : Fin (m+4)) ≠ k := by simp [k,Fin.ext_iff]
  have h1 : (⟨1,by omega⟩ : Fin (m+4)) ≠ k := by simp [k,Fin.ext_iff]
  have hj : j ≠ k := by simp [j,k,Fin.ext_iff]
  refine ⟨bumped q k t,bumped q k (-t),ht.2.1,hminus.2.1,ht.2.2 hpos.ne',
    hminus.2.2 (neg_ne_zero.mpr hpos.ne'), ?_, ?_, Or.inl ?_, ?_, ?_, ?_, ?_, ht.1⟩
  · simp only [bumped,Function.update_of_ne h0,hA,and_self]
  · simp only [bumped,Function.update_of_ne h1,hB,and_self]
  · intro i
    by_cases hik : i = k
    · subst i
      simpa [bumped] using hpos.le
    · simp only [bumped,Function.update_of_ne hik]
      by_cases hi : i.val < 3
      · simp [hreal i hi]
      · exact (hu i (by omega)).le
  · intro hs
    rcases hs with h | h
    · have := h k
      simp [bumped] at this
      linarith
    · have := h j
      simp [bumped,hj] at this
      exact (not_lt_of_ge this) (hu j (by simp [j]))
  · intro i hi₀ hi₁
    by_cases hik : i=k
    · subst i
      simpa [bumped] using hpos
    · have hv : i.val ≠ 2 := by
        intro hv
        exact hik (Fin.ext hv)
      rw [bumped,Function.update_of_ne hik]
      exact hu i (by omega)
  · change (bumped q k (-t) k).im < 0
    simpa [bumped] using hpos
  · change 0 < (bumped q k (-t) j).im
    rw [bumped,Function.update_of_ne hj]
    exact hu j (by simp [j])

end MO235776
end

-- SubsetOrder
section
open Finset
open scoped BigOperators

namespace MO235776

/-- An undirected labelled edge, stored once with its larger label first. -/
abbrev LabelledEdge (n : ℕ) := {p : Fin n × Fin n // p.2 < p.1}

noncomputable def subsetLength {n : ℕ} (q : Fin n → ℂ) (S : Finset (LabelledEdge n)) : ℝ :=
  ∑ e ∈ S, dist (q e.val.1) (q e.val.2)

private def weightVector {n : ℕ} (S : Finset (LabelledEdge n)) (i j : Fin n) : ℤ :=
  ∑ e ∈ S, if i = e.val.1 ∧ j = e.val.2 then 1 else 0

private theorem lengthForm_weight {n : ℕ} (q : Fin n → ℂ) (S : Finset (LabelledEdge n)) :
    lengthForm q (weightVector S) = subsetLength q S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weightVector,lengthForm,subsetLength]
  | @insert e S he ih =>
    have hvec : weightVector (insert e S) = fun i j =>
        (if i=e.val.1 ∧ j=e.val.2 then (1:ℤ) else 0) + weightVector S i j := by
      funext i j
      simp only [weightVector,Finset.sum_insert he]
    rw [hvec,lengthForm_add,lengthForm_one q e.property,ih]
    simp [subsetLength,he]

private theorem lengthForm_neg {n : ℕ} (q : Fin n → ℂ) (v : Fin n → Fin n → ℤ) :
    lengthForm q (fun i j => -v i j) = -lengthForm q v := by
  unfold lengthForm
  simp only [Int.cast_neg,neg_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j < i <;> simp [h]

/-- The two configurations give exactly the same weak order on *all* labelled edge-subset
sums. A fortiori they agree on every allowed four-point comparison. -/
theorem same_subset_order (m : ℕ) :
    ∃ q r : Fin (m+4) → ℂ, Function.Injective q ∧ Function.Injective r ∧
      GeneralPosition q ∧ GeneralPosition r ∧
      (q ⟨0,by omega⟩ = -1 ∧ r ⟨0,by omega⟩ = -1) ∧
      (q ⟨1,by omega⟩ = 1 ∧ r ⟨1,by omega⟩ = 1) ∧
      SupportsRealAxis q ∧ ¬SupportsRealAxis r ∧
      (∀ i, i.val ≠ 0 → i.val ≠ 1 → 0 < (q i).im) ∧
      (r ⟨2,by omega⟩).im < 0 ∧ 0 < (r ⟨3,by omega⟩).im ∧
      ∀ S T : Finset (LabelledEdge (m+4)), subsetLength q S ≤ subsetLength q T ↔
        subsetLength r S ≤ subsetLength r T := by
  classical
  let diff (p : Finset (LabelledEdge (m+4)) × Finset (LabelledEdge (m+4))) :=
    fun i j => weightVector p.2 i j + (-weightVector p.1 i j)
  have eval (q : Fin (m+4) → ℂ) (S T : Finset (LabelledEdge (m+4))) :
      lengthForm q (diff (S,T)) = subsetLength q T - subsetLength q S := by
    dsimp only [diff]
    rw [lengthForm_add,lengthForm_neg,lengthForm_weight,lengthForm_weight,sub_eq_add_neg]
  obtain ⟨q,r,hq,hr,hgp,hgr,h0,h1,hs,hn,hup,hdown,hback,hcmp⟩ :=
    indistinguishable_configurations m (Finset.univ.image diff)
  refine ⟨q,r,hq,hr,hgp,hgr,h0,h1,hs,hn,hup,hdown,hback,?_⟩
  intro S T
  have h := hcmp (diff (S,T)) (Finset.mem_image.mpr ⟨(S,T),Finset.mem_univ _,rfl⟩)
  rw [eval,eval] at h
  have e := congrArg (fun x : SignType => x = -1) h
  simpa [sign_eq_neg_one_iff,not_lt] using not_congr (iff_of_eq e)

end MO235776
end

-- Pruning
section
open Set
noncomputable section
namespace MO235776

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sum of the distances from a variable point to a labelled finite family. -/
def totalDist {ι : Type*} (s : Finset ι) (q : ι → E) (x : E) : ℝ := ∑ i ∈ s, dist x (q i)

theorem distance_mix {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1)
    (x y a : E) : dist (r • x + s • y) a ≤ r*dist x a+s*dist y a := by
  have eq : r • x + s • y - a = r • (x-a)+s • (y-a) := by
    rw [smul_sub,smul_sub]
    have ha : r • a + s • a = a := by rw [← add_smul,hrs,one_smul]
    nth_rw 1 [← ha]
    abel
  simpa only [dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hs]
    using norm_add_le (r • (x-a)) (s • (y-a))

theorem dist_sublevel_convex {ι : Type*} (s : Finset ι) (q : ι → E) (M : ℝ) :
    Convex ℝ {x | totalDist s q x ≤ M} := by
  intro x hx y hy r v hr hv hrv
  change totalDist s q (r • x+v • y) ≤ M
  calc
    _ ≤ ∑ i ∈ s, (r*dist x (q i)+v*dist y (q i)) :=
      Finset.sum_le_sum (fun i _ => distance_mix hr hv hrv x y (q i))
    _ = r*totalDist s q x+v*totalDist s q y := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      rfl
    _ ≤ r*M+v*M := add_le_add (mul_le_mul_of_nonneg_left hx hr) (mul_le_mul_of_nonneg_left hy hv)
    _ = M := by rw [← add_mul,hrv,one_mul]

/-- A vertex certificate that uses only sums and comparisons of labelled distances.
If the score at x beats every other vertex score, x lies outside their convex hull. -/
theorem outside_of_dist_test {ι : Type*} (s : Finset ι) (q : ι → E) (x : E)
    (h : ∀ i ∈ s, totalDist s q (q i) < totalDist s q x) :
    x ∉ convexHull ℝ (q '' (s : Set ι)) := by
  classical
  by_cases hs : s.Nonempty
  · let M := s.sup' hs (fun i => totalDist s q (q i))
    have hM : M < totalDist s q x := (Finset.sup'_lt_iff hs).mpr h
    have hsub : q '' (s : Set ι) ⊆ {v | totalDist s q v ≤ M} := by
      rintro _ ⟨i,hi,rfl⟩
      change totalDist s q (q i) ≤ s.sup' hs (fun j => totalDist s q (q j))
      exact Finset.le_sup' (s:=s) (fun j => totalDist s q (q j)) hi
    intro hin
    exact (not_le.mpr hM) (convexHull_min hsub (dist_sublevel_convex s q M) hin)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

/-- The four tests certify all four labelled points are extreme. -/
theorem quadrilateral_extreme (q : Fin 4 → E)
    (h : ∀ i, ∀ j ∈ Finset.univ.erase i, totalDist (Finset.univ.erase i) q (q j) <
      totalDist (Finset.univ.erase i) q (q i)) (i : Fin 4) :
    q i ∉ convexHull ℝ (q '' (↑(Finset.univ.erase i) : Set (Fin 4))) :=
  outside_of_dist_test _ q _ (h i)

end MO235776
end
end

-- RadonCut
section
open Set
noncomputable section
namespace MO235776

def extremeFour (q : Fin 4 → ℂ) : Prop :=
  ∀ i, q i ∉ convexHull ℝ (q '' (({i} : Set (Fin 4))ᶜ))

theorem extremeFour_of_test (q : Fin 4 → ℂ)
    (h : ∀ i, ∀ j ∈ Finset.univ.erase i, totalDist (Finset.univ.erase i) q (q j) <
      totalDist (Finset.univ.erase i) q (q i)) : extremeFour q := by
  intro i
  simpa [Set.compl_eq_univ_sdiff] using quadrilateral_extreme q h i

private theorem two_vertices (q : Fin 4 → ℂ) (hq : extremeFour q) (s : Finset (Fin 4))
    {x : ℂ} (hx : x ∈ convexHull ℝ (q '' (s : Set (Fin 4))))
    (hy : x ∈ convexHull ℝ (q '' (s : Set (Fin 4))ᶜ)) : 2 ≤ s.card := by
  classical
  have cases : ∀ s : Finset (Fin 4), s = ∅ ∨ (∃ i : Fin 4, s = {i}) ∨ 2 ≤ s.card := by decide
  rcases cases s with he|⟨i,he⟩|he
  · subst s
    simp at hx
  · subst s
    simp at hx
    subst x
    exact False.elim (hq i (by simpa using hy))
  · exact he

/-- A certificate checked only with sums of incident labelled lengths forces a
partition into two pairs with intersecting segments. A Radon partition cannot
have a one-point part because each of the four vertices passes the test. -/
theorem two_pair_cut (q : Fin 4 → ℂ) (hq : extremeFour q) :
    ∃ s : Finset (Fin 4), s.card=2 ∧ sᶜ.card=2 ∧
      (convexHull ℝ (q '' (s : Set (Fin 4))) ∩
        convexHull ℝ (q '' (sᶜ : Finset (Fin 4)))).Nonempty := by
  classical
  have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range q)) ≤ 2 := by
    simpa using (Submodule.finrank_le (vectorSpan ℝ (Set.range q)))
  have ha := (finrank_vectorSpan_le_iff_not_affineIndependent ℝ q (n:=2) (by decide)).1 hdim
  obtain ⟨t,x,h1,h2⟩ := Convex.radon_partition ha
  let s := t.toFinset
  have h1' : x ∈ convexHull ℝ (q '' (s : Set (Fin 4))) := by simpa [s] using h1
  have h2' : x ∈ convexHull ℝ (q '' (s : Set (Fin 4))ᶜ) := by simpa [s] using h2
  have i := two_vertices q hq s h1' h2'
  have j := two_vertices q hq sᶜ (by simpa using h2') (by simpa using h1')
  have sum := Finset.card_compl_add_card s
  simp only [Fintype.card_fin] at sum
  exact ⟨s,by omega,by omega,x,h1',by simpa using h2'⟩

end MO235776
end
end

-- Bounds
section
open Set
namespace MO235776

private theorem cross_side_strict {a b c o : ℂ} (h : Sbtw ℝ a o b)
    (hn : ¬Collinear ℝ ({a,b,c} : Set ℂ)) :
    dist a c < dist a o + dist o c := by
  apply dist_lt_dist_add_dist_iff.mpr
  intro hw
  have hc := hw.right_mem_affineSpan_of_left_ne h.left_ne
  have hb := h.wbtw.right_mem_affineSpan_of_left_ne h.left_ne
  have hall := collinear_insert_insert_of_mem_affineSpan_pair hb hc
  apply hn
  apply hall.subset
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
  tauto

/-- In the plane two properly crossing segments form the unique heaviest perfect matching. -/
theorem crossing_matching_strict {a b c d o : ℂ} (hab : Sbtw ℝ a o b) (hcd : Sbtw ℝ c o d)
    (hn : ¬Collinear ℝ ({a,b,c} : Set ℂ)) :
    dist a c + dist b d < dist a b + dist c d ∧
    dist a d + dist b c < dist a b + dist c d := by
  have hac := cross_side_strict hab hn
  have hbc := cross_side_strict hab.symm (c := c) (by
    simpa only [Set.insert_comm b a] using hn)
  have hbd := dist_triangle b o d
  have had := dist_triangle a o d
  have h1 := dist_add_dist_eq_iff.mpr hab.wbtw
  have h2 := dist_add_dist_eq_iff.mpr hcd.wbtw
  rw [dist_comm b o] at hbc hbd
  rw [dist_comm o c] at hbc hac
  exact ⟨by linarith, by linarith⟩

/-- The three perfect matchings of four labels. -/
inductive FourPairing | ab_cd | ac_bd | ad_bc
  deriving DecidableEq

def FourPairing.first : FourPairing → Fin 4 × Fin 4
  | .ab_cd => (0,1)
  | .ac_bd => (0,2)
  | .ad_bc => (0,3)

def FourPairing.second : FourPairing → Fin 4 × Fin 4
  | .ab_cd => (2,3)
  | .ac_bd => (1,3)
  | .ad_bc => (1,2)

noncomputable def FourPairing.weight (m : FourPairing) (x : Fin 4 → ℂ) : ℝ :=
  dist (x m.first.1) (x m.first.2) + dist (x m.second.1) (x m.second.2)

/-- The unique matching edge outside a triangle is the edge incident to its omitted vertex. -/
def FourPairing.cut (m : FourPairing) (omitted : Fin 4) : Fin 4 × Fin 4 :=
  if omitted = m.first.1 ∨ omitted = m.first.2 then m.first else m.second

theorem FourPairing.cut_incident (m : FourPairing) (i : Fin 4) :
    i = (m.cut i).1 ∨ i = (m.cut i).2 := by
  cases m <;> fin_cases i <;> decide

structure FourRule {V : Type*} (q : V → ℂ) where
  pairing : (Fin 4 ↪ V) → FourPairing
  omitted : (Fin 4 ↪ V) → Fin 4
  maximal : ∀ (f : Fin 4 ↪ V) (m : FourPairing), m.weight (q ∘ f) ≤ (pairing f).weight (q ∘ f)

/-- Applying the chosen deletion on every four-point set. A choice which is
equivariant under reordering makes all enumerations of a set delete the same edge. -/
def FourRule.graph {V : Type*} {q : V → ℂ} (R : FourRule q) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∀ e : Fin 4 ↪ V,
    let v := (R.pairing e).cut (R.omitted e)
    ¬ ((a = e v.1 ∧ b = e v.2) ∨ (b = e v.1 ∧ a = e v.2))
  symm := ⟨by
    intro a b h
    refine ⟨h.1.symm, fun f => ?_⟩
    exact fun h' => h.2 f h'.symm⟩
  loopless := ⟨fun a h => h.1 rfl⟩

private theorem FourRule.cut_not_adj {V : Type*} {q : V → ℂ} (R : FourRule q) (e : Fin 4 ↪ V) :
    let v := (R.pairing e).cut (R.omitted e)
    ¬R.graph.Adj (e v.1) (e v.2) := by
  intro v h
  exact h.2 e (Or.inl ⟨rfl, rfl⟩)

theorem FourRule.noncrossing {V : Type*} {q : V → ℂ} (R : FourRule q) (e : Fin 4 ↪ V)
    {o : ℂ} (hab : Sbtw ℝ (q (e 0)) o (q (e 1))) (hcd : Sbtw ℝ (q (e 2)) o (q (e 3)))
    (hn : ¬Collinear ℝ ({q (e 0),q (e 1),q (e 2)} : Set ℂ)) :
    ¬(R.graph.Adj (e 0) (e 1) ∧ R.graph.Adj (e 2) (e 3)) := by
  obtain ⟨h₁,h₂⟩ := crossing_matching_strict hab hcd hn
  have hm := R.maximal e .ab_cd
  have heq : R.pairing e = .ab_cd := by
    cases h : R.pairing e with
    | ab_cd => rfl
    | ac_bd => rw [h] at hm; exact False.elim (not_le_of_gt h₁ hm)
    | ad_bc => rw [h] at hm; exact False.elim (not_le_of_gt h₂ hm)
  have hc := R.cut_not_adj e
  dsimp only at hc
  rw [heq] at hc
  intro hs
  unfold FourPairing.cut at hc
  split at hc
  · exact hc hs.1
  · exact hc hs.2

theorem FourRule.cliqueFree {V : Type*} {q : V → ℂ} (R : FourRule q) : R.graph.CliqueFree 4 := by
  by_contra hn
  let f := SimpleGraph.topEmbeddingOfNotCliqueFree hn
  let e : Fin 4 ↪ V := f.toEmbedding
  let v := (R.pairing e).cut (R.omitted e)
  have hne : v.1 ≠ v.2 := by
    dsimp [v, FourPairing.cut]
    split <;> cases R.pairing e <;> decide
  exact R.cut_not_adj e (f.map_rel_iff.mpr hne)

theorem FourRule.card_edges_le {V : Type*} [Fintype V] {q : V → ℂ} (R : FourRule q)
    [DecidableRel R.graph.Adj] : R.graph.edgeFinset.card ≤ Fintype.card V ^ 2 / 3 := by
  let n := Fintype.card V
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 3) R.cliqueFree
  have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
  change R.graph.edgeFinset.card ≤ (n ^ 2 - (n % 3)^2) * (3 - 1) / (2 * 3) + (n % 3).choose 2 at h
  change R.graph.edgeFinset.card ≤ n ^ 2 / 3
  have hsq : n % 3 = 2 → 4 ≤ n ^ 2 := by
    intro he
    have hle := Nat.mod_le n 3
    have hn : 2 ≤ n := by omega
    exact Nat.pow_le_pow_left hn 2
  interval_cases hh : n % 3 <;> norm_num [Nat.choose] at h <;> omega

end MO235776
end

-- Diagonal
section
open Set
noncomputable section
namespace MO235776

def leftPair (m : FourPairing) : Finset (Fin 4) := {m.first.1,m.first.2}
def rightPair (m : FourPairing) : Finset (Fin 4) := {m.second.1,m.second.2}

private theorem matching_split (s : Finset (Fin 4)) (hs : s.card = 2) :
    ∃ m, (s = leftPair m ∧ sᶜ = rightPair m) ∨ (s = rightPair m ∧ sᶜ = leftPair m) := by
  let test (s : Finset (Fin 4)) (m : FourPairing) :=
    (s = leftPair m ∧ sᶜ = rightPair m) ∨ (s = rightPair m ∧ sᶜ = leftPair m)
  have enum : ∀ t : Finset (Fin 4), t.card = 2 →
      test t .ab_cd ∨ test t .ac_bd ∨ test t .ad_bc := by decide
  rcases enum s hs with h|h|h
  · exact ⟨.ab_cd,h⟩
  · exact ⟨.ac_bd,h⟩
  · exact ⟨.ad_bc,h⟩

def ProperPairCross (q : Fin 4 → ℂ) (m : FourPairing) : Prop :=
  ∃ z, Sbtw ℝ (q m.first.1) z (q m.first.2) ∧ Sbtw ℝ (q m.second.1) z (q m.second.2)

private theorem pairHull (q : Fin 4 → ℂ) (a b : Fin 4) :
    convexHull ℝ (q '' (↑({a,b} : Finset (Fin 4)) : Set (Fin 4))) = segment ℝ (q a) (q b) := by
  simp [Set.image_insert_eq,Set.image_singleton,convexHull_pair]

private theorem away {q : Fin 4 → ℂ} (hq : extremeFour q) {i : Fin 4} {t : Finset (Fin 4)}
    (hi : i ∉ t) {x : ℂ} (hx : x ∈ convexHull ℝ (q '' (t : Set (Fin 4)))) : x ≠ q i := by
  rintro rfl
  apply hq i
  apply convexHull_mono (Set.image_mono ?_) hx
  intro j hj he
  exact hi (Set.mem_singleton_iff.mp he ▸ hj)

theorem some_cross (q : Fin 4 → ℂ) (hq : extremeFour q) : ∃ m, ProperPairCross q m := by
  obtain ⟨s,hs,_,z,hx,hy⟩ := two_pair_cut q hq
  obtain ⟨m,he⟩ := matching_split s hs
  have pair : z ∈ convexHull ℝ (q '' (leftPair m : Set (Fin 4))) ∧
      z ∈ convexHull ℝ (q '' (rightPair m : Set (Fin 4))) := by
    rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨h1 ▸ hx,h2 ▸ hy⟩
    · exact ⟨h2 ▸ hy,h1 ▸ hx⟩
  have a : m.first.1 ∉ rightPair m := by cases m <;> decide
  have b : m.first.2 ∉ rightPair m := by cases m <;> decide
  have c : m.second.1 ∉ leftPair m := by cases m <;> decide
  have d : m.second.2 ∉ leftPair m := by cases m <;> decide
  obtain ⟨hx,hy⟩ := pair
  refine ⟨m,z,⟨?_,away hq a hy,away hq b hy⟩,⟨?_,away hq c hx,away hq d hx⟩⟩
  · exact mem_segment_iff_wbtw.mp (pairHull q m.first.1 m.first.2 ▸ hx)
  · exact mem_segment_iff_wbtw.mp (pairHull q m.second.1 m.second.2 ▸ hy)

/-- Convex position already forces every heaviest matching to cross. -/
theorem maximum_crosses_of_extreme (q : Fin 4 → ℂ) (h : extremeFour q)
    (hn : ∀ m : FourPairing, ¬Collinear ℝ ({q m.first.1,q m.first.2,q m.second.1} : Set ℂ))
    (m : FourPairing) (hm : ∀ k : FourPairing, k.weight q ≤ m.weight q) : ProperPairCross q m := by
  obtain ⟨k,hk⟩ := some_cross q h
  obtain ⟨z,ha,hb⟩ := hk
  have pair := crossing_matching_strict ha hb (hn k)
  by_cases e : k=m
  · exact e ▸ ⟨z,ha,hb⟩
  · exfalso
    have he := hm k
    cases k <;> cases m <;> simp only [FourPairing.weight,FourPairing.first,FourPairing.second,dist_comm] at he pair <;> first | exact e rfl | linarith [pair.1,pair.2]

/-- The new test certifies that both edges of any maximum-weight matching cross. -/
theorem certified_maximum_crosses (q : Fin 4 → ℂ)
    (h : ∀ i, ∀ j ∈ Finset.univ.erase i, totalDist (Finset.univ.erase i) q (q j) <
      totalDist (Finset.univ.erase i) q (q i))
    (hn : ∀ m : FourPairing, ¬Collinear ℝ ({q m.first.1,q m.first.2,q m.second.1} : Set ℂ))
    (m : FourPairing) (hm : ∀ k : FourPairing, k.weight q ≤ m.weight q) : ProperPairCross q m := by
  exact maximum_crosses_of_extreme q (extremeFour_of_test q h) hn m hm

end MO235776
end
end

-- SafeCut
section
open Set
noncomputable section
namespace MO235776

/-- Strict supporting line criterion for an edge in general position. -/
def supportingEdge {ι : Type*} (q : ι → ℂ) (a b : ι) : Prop :=
  ∃ L : ℂ →ₗ[ℝ] ℝ, L (q a) = L (q b) ∧
    ∀ i, i ≠ a → i ≠ b → L (q a) < L (q i)

theorem crossing_not_supporting {ι : Type*} {q : ι → ℂ} {a b c d : ι} {z : ℂ}
    (hc₁ : c ≠ a) (hc₂ : c ≠ b) (hd₁ : d ≠ a) (hd₂ : d ≠ b)
    (hz₁ : z ∈ segment ℝ (q a) (q b)) (hz₂ : z ∈ segment ℝ (q c) (q d)) :
    ¬ supportingEdge q a b := by
  rintro ⟨L,hbase,hrest⟩
  have low : L z ≤ L (q a) :=
    (convex_halfSpace_le L.isLinear (L (q a))).segment_subset (show L (q a) ≤ L (q a) from le_rfl) hbase.ge hz₁
  have high : L (q a) < L z :=
    (convex_halfSpace_gt L.isLinear (L (q a))).segment_subset
      (hrest c hc₁ hc₂) (hrest d hd₁ hd₂) hz₂
  exact high.not_ge low

/-- Once a quadruple passes the numerical test, both edges of its maximum-weight
perfect matching fail the supporting-line test, also in any larger point family. -/
theorem both_edges_safe {ι : Type*} (q : ι → ℂ) (f : Fin 4 ↪ ι)
    (h : ∀ i, ∀ j ∈ Finset.univ.erase i, totalDist (Finset.univ.erase i) (q ∘ f) (q (f j)) <
      totalDist (Finset.univ.erase i) (q ∘ f) (q (f i)))
    (hn : ∀ m : FourPairing, ¬Collinear ℝ ({q (f m.first.1),q (f m.first.2),q (f m.second.1)} : Set ℂ))
    (m : FourPairing) (hm : ∀ k : FourPairing, k.weight (q ∘ f) ≤ m.weight (q ∘ f)) :
    ¬supportingEdge q (f m.first.1) (f m.first.2) ∧ ¬supportingEdge q (f m.second.1) (f m.second.2) := by
  obtain ⟨z,ha,hb⟩ := certified_maximum_crosses (q ∘ f) h hn m hm
  have c₁ : f m.second.1 ≠ f m.first.1 := f.injective.ne (by cases m <;> decide)
  have c₂ : f m.second.1 ≠ f m.first.2 := f.injective.ne (by cases m <;> decide)
  have d₁ : f m.second.2 ≠ f m.first.1 := f.injective.ne (by cases m <;> decide)
  have d₂ : f m.second.2 ≠ f m.first.2 := f.injective.ne (by cases m <;> decide)
  exact ⟨crossing_not_supporting c₁ c₂ d₁ d₂ ha.wbtw.mem_segment hb.wbtw.mem_segment,
    crossing_not_supporting c₁.symm d₁.symm c₂.symm d₂.symm hb.wbtw.mem_segment ha.wbtw.mem_segment⟩

end MO235776
end
end

-- HullAxis
section
open Set
noncomputable section
namespace MO235776

theorem axis_support {ι : Type*} {q : ι → ℂ} {a b : ι} (ha : q a = -1) (hb : q b = 1)
    (h : ∀ i, i ≠ a → i ≠ b → 0 < (q i).im) : supportingEdge q a b := by
  refine ⟨Complex.imCLM.toLinearMap,by simp [ha,hb],?_⟩
  intro i hia hib
  simpa [ha] using h i hia hib

private theorem axis_functional (L : ℂ →ₗ[ℝ] ℝ) (hL : L (-1) = L 1) (z : ℂ) :
    L z = z.im * L Complex.I := by
  have hz : L 1 = 0 := by rw [map_neg] at hL; linarith
  have h : z.re • (1:ℂ) + z.im • Complex.I = z := by
    simp [Complex.real_smul]
  calc
    L z = L (z.re • (1:ℂ) + z.im • Complex.I) := congrArg L h.symm
    _ = _ := by rw [map_add,map_smul,map_smul,hz]; simp

theorem axis_not_support {ι : Type*} {q : ι → ℂ} {a b c d : ι} (ha : q a = -1) (hb : q b = 1)
    (hc : c ≠ a) (hc' : c ≠ b) (hd : d ≠ a) (hd' : d ≠ b)
    (hcneg : (q c).im < 0) (hdpos : 0 < (q d).im) : ¬supportingEdge q a b := by
  rintro ⟨L,hab,ht⟩
  rw [ha,hb] at hab
  have hl (i : ι) (hia : i ≠ a) (hib : i ≠ b) : 0 < (q i).im * L Complex.I := by
    have hi := ht i hia hib
    rw [ha,axis_functional L hab (-1),axis_functional L hab (q i)] at hi
    simpa using hi
  have hdL : 0 < L Complex.I := pos_of_mul_pos_right (hl d hd hd') hdpos.le
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hcneg.le hdL.le)) (hl c hc hc')

end MO235776
end
end

-- OfficialThree
section
namespace MO235776
open OMA.S_mo_235776

theorem official_three_edge (m : ℕ) :
    ∃ q r : Fin (m+4) → ℂ, Function.Injective q ∧ Function.Injective r ∧
      generalPosition q ∧ generalPosition r ∧
      (q ⟨0,by omega⟩ = -1 ∧ r ⟨0,by omega⟩ = -1) ∧
      (q ⟨1,by omega⟩ = 1 ∧ r ⟨1,by omega⟩ = 1) ∧
      supportAxis q ∧ ¬supportAxis r ∧
      OMA.S_mo_235776.supportingEdge q ⟨0,by omega⟩ ⟨1,by omega⟩ ∧
      ¬OMA.S_mo_235776.supportingEdge r ⟨0,by omega⟩ ⟨1,by omega⟩ ∧
      ∀ S T : Finset (OMA.S_mo_235776.LabelledEdge (m+4)),
        OMA.S_mo_235776.subsetLength q S ≤ OMA.S_mo_235776.subsetLength q T ↔
        OMA.S_mo_235776.subsetLength r S ≤ OMA.S_mo_235776.subsetLength r T := by
  obtain ⟨q,r,hq,hr,hgp,hgr,h0,h1,hs,hn,hup,hdown,hback,hcmp⟩ := same_subset_order m
  refine ⟨q,r,hq,hr,hgp,hgr,h0,h1,hs,hn,?_,?_,hcmp⟩
  · exact axis_support h0.1 h1.1 (fun i hi hj =>
      hup i (fun e => hi (Fin.ext e)) (fun e => hj (Fin.ext e)))
  · exact axis_not_support h0.2 h1.2
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) hdown hback

end MO235776
end

-- OldCriterion
section
open Set
noncomputable section
namespace MO235776

/-- For a labelled candidate pair, strict versions of the two-longest-edges test
always pass the incident-distance test. This implication works in any metric space
whose distances come from a real normed vector space. -/
theorem two_longest_implies_dist_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Fin 4 → E) (h : ∀ i j : Fin 4, i.val < 2 → 2 ≤ j.val →
      dist (q i) (q j) < dist (q 0) (q 1) ∧ dist (q i) (q j) < dist (q 2) (q 3)) :
    ∀ i, ∀ j ∈ Finset.univ.erase i, totalDist (Finset.univ.erase i) q (q j) <
      totalDist (Finset.univ.erase i) q (q i) := by
  have score (i j : Fin 4) : totalDist (Finset.univ.erase i) q (q j) =
      (∑ k : Fin 4, dist (q j) (q k)) - dist (q j) (q i) := by
    exact Finset.sum_erase_eq_sub (Finset.mem_univ i)
  obtain ⟨a,a'⟩ := h 0 2 (by decide) (by decide)
  obtain ⟨b,b'⟩ := h 0 3 (by decide) (by decide)
  obtain ⟨c,c'⟩ := h 1 2 (by decide) (by decide)
  obtain ⟨d,d'⟩ := h 1 3 (by decide) (by decide)
  have ti := dist_triangle (q 2) (q 0) (q 3)
  have tj := dist_triangle (q 2) (q 1) (q 3)
  have tk := dist_triangle (q 0) (q 2) (q 1)
  have tl := dist_triangle (q 0) (q 3) (q 1)
  intro i j hj
  have jne : j ≠ i := (Finset.mem_erase.mp hj).1
  clear hj
  rw [score,score]
  have four : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
    first | exact False.elim (jne rfl) |
    (simp only [Fin.sum_univ_four,dist_self,dist_comm,zero_add,add_zero] at *; linarith)

end MO235776
end
end

-- Rhombus
section
open Set
noncomputable section
namespace MO235776

def rhombus : Fin 4 → ℂ := ![2,-2,Complex.I,-Complex.I]

def modelDist (i j : Fin 4) : ℝ :=
  if i = j then 0 else if i.val < 2 ∧ j.val < 2 then 4 else if 2 ≤ i.val ∧ 2 ≤ j.val then 2 else Real.sqrt 5

private theorem table (i j : Fin 4) : dist (rhombus i) (rhombus j) = modelDist i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rhombus,modelDist,dist_eq_norm,Complex.norm_def,Complex.normSq_apply]

private theorem score_eq (i j : Fin 4) :
    totalDist (Finset.univ.erase i) rhombus (rhombus j) =
      (∑ k : Fin 4, modelDist j k) - modelDist j i := by
  unfold totalDist
  simp only [table]
  exact Finset.sum_erase_eq_sub (Finset.mem_univ i)

theorem rhombus_passes (i : Fin 4) :
    ∀ j ∈ Finset.univ.erase i, totalDist (Finset.univ.erase i) rhombus (rhombus j) <
      totalDist (Finset.univ.erase i) rhombus (rhombus i) := by
  have hlt : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  intro j hj
  rw [score_eq,score_eq]
  have jne : j ≠ i := (Finset.mem_erase.mp hj).1
  clear hj
  have four : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  have e00 : modelDist 0 0 = 0 := rfl
  have e01 : modelDist 0 1 = 4 := rfl
  have e02 : modelDist 0 2 = Real.sqrt 5 := rfl
  have e03 : modelDist 0 3 = Real.sqrt 5 := rfl
  have e10 : modelDist 1 0 = 4 := rfl
  have e11 : modelDist 1 1 = 0 := rfl
  have e12 : modelDist 1 2 = Real.sqrt 5 := rfl
  have e13 : modelDist 1 3 = Real.sqrt 5 := rfl
  have e20 : modelDist 2 0 = Real.sqrt 5 := rfl
  have e21 : modelDist 2 1 = Real.sqrt 5 := rfl
  have e22 : modelDist 2 2 = 0 := rfl
  have e23 : modelDist 2 3 = 2 := rfl
  have e30 : modelDist 3 0 = Real.sqrt 5 := rfl
  have e31 : modelDist 3 1 = Real.sqrt 5 := rfl
  have e32 : modelDist 3 2 = 2 := rfl
  have e33 : modelDist 3 3 = 0 := rfl
  rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
    first | exact False.elim (jne rfl) |
      (simp only [Fin.sum_univ_four, e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33] <;> linarith)

/-- The shorter of the two diagonals is shorter than an adjacent side. -/
theorem rhombus_short_diagonal :
    dist (rhombus 2) (rhombus 3) < dist (rhombus 0) (rhombus 2) := by
  rw [table,table]
  change (2:ℝ) < Real.sqrt 5
  exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

theorem rhombus_matching (m : FourPairing) (hm : m ≠ .ab_cd) :
    m.weight rhombus < FourPairing.ab_cd.weight rhombus := by
  have h3 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  cases m <;> simp_all [FourPairing.weight,FourPairing.first,FourPairing.second,table,modelDist] <;> norm_num at * <;> linarith

end MO235776
end
end

-- BoundsCross
section
open Set AffineMap
namespace MO235776

/-- The signed doubled area, with the plane represented as the complex numbers. -/
def orient (a b c : ℂ) : ℝ :=
  (b.re-a.re)*(c.im-a.im) - (b.im-a.im)*(c.re-a.re)

private theorem orient_cycle (a b c : ℂ) : orient a b c = orient b c a := by
  unfold orient; ring

private theorem orient_swap (a b c : ℂ) : orient b a c = -orient a b c := by
  unfold orient; ring

theorem orient_zero_of_collinear {a b c : ℂ} (h : Collinear ℝ ({a,b,c} : Set ℂ)) :
    orient a b c = 0 := by
  rcases collinear_iff_exists_forall_eq_smul_vadd _ |>.mp h with ⟨p,v,hv⟩
  obtain ⟨ra,ha⟩ := hv a (by simp)
  obtain ⟨rb,hb⟩ := hv b (by simp)
  obtain ⟨rc,hc⟩ := hv c (by simp)
  rw [ha,hb,hc]
  simp [orient, vadd_eq_add, Complex.add_re, Complex.add_im]
  ring

/-- A chosen red-red and blue-blue side are both supporting, so one of the
two matchings joining unlike colors consists of properly crossing segments. -/
private theorem cross_alt_one {a b c d : ℂ}
    (ha : 0 < orient c d b) (hb : 0 < orient c d a)
    (hc : 0 < orient a b d) (hd : 0 < orient a b c) :
    ∃ o : ℂ, Sbtw ℝ a o c ∧ Sbtw ℝ b o d := by
  let A := orient c d b
  let B := orient c d a
  let C := orient a b d
  let D := orient a b c
  have hs : A+C = B+D := by dsimp [A,B,C,D,orient]; ring
  have hsp : 0 < A+C := add_pos ha hc
  have hsd : 0 < B+D := add_pos hb hd
  have hz : lineMap (k := ℝ) a c (C/(A+C)) = lineMap (k := ℝ) b d (D/(B+D)) := by
    rw [← hs]
    apply Complex.ext
    · simp only [lineMap_apply_module', Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
      field_simp [hsp.ne']
      dsimp [A,B,C,D,orient]
      ring
    · simp only [lineMap_apply_module', Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im]
      field_simp [hsp.ne']
      dsimp [A,B,C,D,orient]
      ring
  refine ⟨_, sbtw_lineMap_iff.mpr ⟨?_, div_pos hc hsp, (div_lt_one hsp).mpr (by linarith)⟩,
    hz ▸ sbtw_lineMap_iff.mpr ⟨?_, div_pos hd hsd, (div_lt_one hsd).mpr (by linarith)⟩⟩
  · rintro rfl
    simp [orient] at hd
  · rintro rfl
    simp [orient, mul_comm] at hc

theorem supporting_pairs_cross {a b c d : ℂ} (hu : 0 < orient a b c * orient a b d)
    (hv : 0 < orient c d a * orient c d b) :
    (∃ o : ℂ, Sbtw ℝ a o c ∧ Sbtw ℝ b o d) ∨
    (∃ o : ℂ, Sbtw ℝ a o d ∧ Sbtw ℝ b o c) := by
  rcases mul_pos_iff.mp hu with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · rcases mul_pos_iff.mp hv with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact .inl (cross_alt_one hb ha hd hc)
    · exact .inr (cross_alt_one (by simpa [orient_swap d c b] using neg_pos.mpr hb)
        (by simpa [orient_swap d c a] using neg_pos.mpr ha) hc hd)
  · rcases mul_pos_iff.mp hv with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · obtain ⟨o,h₁,h₂⟩ := cross_alt_one ha hb
        (by simpa [orient_swap b a d] using neg_pos.mpr hd)
        (by simpa [orient_swap b a c] using neg_pos.mpr hc)
      exact .inr ⟨o,h₂,h₁⟩
    · obtain ⟨o,h₁,h₂⟩ := cross_alt_one
        (by simpa [orient_swap d c a] using neg_pos.mpr ha)
        (by simpa [orient_swap d c b] using neg_pos.mpr hb)
        (by simpa [orient_swap b a c] using neg_pos.mpr hc)
        (by simpa [orient_swap b a d] using neg_pos.mpr hd)
      exact .inl ⟨o,h₂,h₁⟩

end MO235776
end

-- BoundsBiclique
section
open Set
namespace MO235776

/-- All triples of distinct labels have nonzero signed area. -/
def GeneralDrawing {V : Type*} (q : V → ℂ) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (q a) (q b) (q c) ≠ 0

private theorem sign_product {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : decide (0 < x) = decide (0 < y)) : 0 < x*y := by
  by_cases hp : 0 < x
  · exact mul_pos hp (by simpa [hp] using h.symm)
  · have hq : ¬0 < y := by simpa [hp] using h.symm
    exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt hp) hx)
      (lt_of_le_of_ne (le_of_not_gt hq) hy)

private theorem four_edge_obstruction {V : Type*} {q : V → ℂ} (R : FourRule q)
    (gp : GeneralDrawing q) {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : R.graph.Adj a c) (had : R.graph.Adj a d) (hbc : R.graph.Adj b c)
    (hbd : R.graph.Adj b d)
    (hu : 0 < orient (q a) (q b) (q c) * orient (q a) (q b) (q d))
    (hv : 0 < orient (q c) (q d) (q a) * orient (q c) (q d) (q b)) : False := by
  have h₁ := hac.ne; have h₂ := had.ne; have h₃ := hbc.ne; have h₄ := hbd.ne
  have suppress {r s : V} (hrs : r ≠ s) (har : R.graph.Adj a r) (hbs : R.graph.Adj b s)
      (has : a ≠ s) (hbr : b ≠ r)
      {o : ℂ} (hr : Sbtw ℝ (q a) o (q r)) (hs : Sbtw ℝ (q b) o (q s)) : False := by
    let e : Fin 4 ↪ V := ⟨![a,r,b,s], by
      have har' := har.ne
      have hbs' := hbs.ne
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
    exact R.noncrossing e hr hs (fun hh => gp a r b har.ne hab hbr.symm
      (orient_zero_of_collinear hh)) ⟨har,hbs⟩
  rcases supporting_pairs_cross hu hv with ⟨o,h,h'⟩ | ⟨o,h,h'⟩
  · exact suppress hcd hac hbd h₂ h₃ h h'
  · exact suppress hcd.symm had hbc h₁ h₄ h h'

private noncomputable def redColor {V : Type*} (q : V → ℂ) (r : Fin 3 ↪ V) (z : V) : Bool × Bool × Bool :=
  (decide (0 < orient (q (r 0)) (q (r 1)) (q z)),
   decide (0 < orient (q (r 0)) (q (r 2)) (q z)),
   decide (0 < orient (q (r 1)) (q (r 2)) (q z)))

private theorem redColor_pair {V : Type*} {q : V → ℂ} {r : Fin 3 ↪ V} {x y : V}
    (h : redColor q r x = redColor q r y) {i j : Fin 3} (hij : i < j) :
    decide (0 < orient (q (r i)) (q (r j)) (q x)) =
    decide (0 < orient (q (r i)) (q (r j)) (q y)) := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun t => t.2.1) h
  have h₃ := congrArg (fun t => t.2.2) h
  dsimp [redColor] at h₁ h₂ h₃
  fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | exact h₃ | (exfalso; revert hij; decide)

theorem FourRule.no_three_nine {V : Type*} {q : V → ℂ} (R : FourRule q) (gp : GeneralDrawing q)
    (r : Fin 3 ↪ V) (b : Fin 9 ↪ V) : ¬∀ i j, R.graph.Adj (r i) (b j) := by
  intro h
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j => redColor q r (b j))
    (by decide)
  let color (i : Fin 3) := decide (0 < orient (q (b u)) (q (b v)) (q (r i)))
  obtain ⟨i,j,hij,he'⟩ := Fintype.exists_ne_map_eq_of_card_lt color (by decide)
  obtain ⟨k,l,hkl,heq⟩ : ∃ k l : Fin 3, k < l ∧ color k = color l :=
    (lt_or_gt_of_ne hij).elim (fun hlt => ⟨i,j,hlt,he'⟩) (fun hlt => ⟨j,i,hlt,he'.symm⟩)
  have hred := r.injective.ne hkl.ne
  have hblue := b.injective.ne huv
  have hsep (k : Fin 3) (l : Fin 9) := (h k l).ne
  exact four_edge_obstruction R gp hred hblue (h k u) (h k v) (h l u) (h l v)
    (sign_product (gp _ _ _ hred (hsep k u) (hsep l u)) (gp _ _ _ hred (hsep k v) (hsep l v))
      (redColor_pair he hkl))
    (sign_product (gp _ _ _ hblue (hsep k u).symm (hsep k v).symm)
      (gp _ _ _ hblue (hsep l u).symm (hsep l v).symm) heq)

end MO235776
end

-- BoundsKST
section
open Finset
open scoped BigOperators
namespace MO235776

private theorem degree_cube (d : ℕ) : d^3 ≤ 27 * d.choose 3 + 8 := by
  rcases d with _|d
  · decide
  rcases d with _|d
  · decide
  rcases d with _|d
  · decide
  have he := Nat.descFactorial_eq_factorial_mul_choose (d+3) 3
  norm_num [Nat.descFactorial, Nat.factorial] at he
  rw [show d+3-2=d+1 by omega] at he
  change (d+3)^3 ≤ 27*(d+3).choose 3+8
  nlinarith [Nat.zero_le (d^3),Nat.zero_le (d^2)]

/-- The elementary bipartite forbidden-subgraph count, with an explicit uniform constant. -/
theorem edges_cube_of_triple_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ s : Finset V, s.card=3 → (univ.filter (fun v => ∀ w ∈ s, G.Adj v w)).card ≤ 8) :
    (2 * G.edgeFinset.card)^3 ≤ 224 * (Fintype.card V)^5 := by
  classical
  let n := Fintype.card V
  let trip := (univ : Finset V).powersetCard 3
  let rel (v : V) (s : Finset V) := ∀ w ∈ s, G.Adj v w
  have hdeg (v : V) : (trip.bipartiteAbove rel v).card = (G.degree v).choose 3 := by
    have he : trip.bipartiteAbove rel v = (G.neighborFinset v).powersetCard 3 := by
      ext t
      simp only [trip, mem_bipartiteAbove, mem_powersetCard, subset_univ, true_and, rel]
      rw [and_comm]
      exact and_congr (by exact ⟨fun ht w hw => (G.mem_neighborFinset _ _).mpr (ht w hw),
        fun ht w hw => (G.mem_neighborFinset _ _).mp (ht hw)⟩) Iff.rfl
    rw [he, card_powersetCard, G.card_neighborFinset_eq_degree]
  have hsum : (∑ v, (G.degree v).choose 3) ≤ 8 * n.choose 3 := by
    calc
      _ = ∑ v, (trip.bipartiteAbove rel v).card := by simp_rw [hdeg]
      _ = ∑ s ∈ trip, (univ.bipartiteBelow rel s).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
      _ ≤ ∑ _s ∈ trip, 8 := Finset.sum_le_sum fun s hs => h s (mem_powersetCard.mp hs).2
      _ = _ := by simp [trip,n,Nat.mul_comm]
  have hcube : (∑ v, (G.degree v)^3) ≤ 216 * n^3 + 8*n := by
    calc
      _ ≤ ∑ v, (27*(G.degree v).choose 3+8) := sum_le_sum fun v _ => degree_cube _
      _ = 27*(∑ v, (G.degree v).choose 3)+8*n := by simp [sum_add_distrib, ← mul_sum, n, Nat.mul_comm]
      _ ≤ _ := by nlinarith [Nat.choose_le_pow n 3]
  by_cases hn : n=0
  · have hi : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have he := G.sum_degrees_eq_twice_card_edges
    rw [← he]
    simp
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hj := Real.pow_arith_mean_le_arith_mean_pow (univ : Finset V)
    (fun _ => (n:ℝ)⁻¹) (fun v => (G.degree v : ℝ))
    (fun _ _ => (inv_pos.mpr hpos).le) (by simp [n, ne_of_gt hpos])
    (fun _ _ => Nat.cast_nonneg _) 3
  simp only [← Finset.mul_sum] at hj
  have hmass : (∑ v, (G.degree v : ℝ)) = 2*(G.edgeFinset.card:ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hmass] at hj
  have hd : (∑ v, (G.degree v : ℝ)^3) ≤ 216*(n:ℝ)^3+8*n := by exact_mod_cast hcube
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn3 : (n:ℝ) ≤ (n:ℝ)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (show 0 ≤ (n:ℝ)*((n:ℝ)+1) by positivity)]
  have hs : (2*(G.edgeFinset.card:ℝ))^3 ≤ (n:ℝ)^2 * (∑ v, (G.degree v : ℝ)^3) := by
    field_simp [hpos.ne'] at hj
    nlinarith
  have hfinal : (2*(G.edgeFinset.card:ℝ))^3 ≤ 224*(n:ℝ)^5 := calc
    _ ≤ _ := hs
    _ ≤ (n:ℝ)^2*(224*n^3) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := by ring
  exact_mod_cast hfinal

end MO235776
end

-- BoundsSparse
section
open Finset

namespace MO235776

theorem FourRule.common_triple_bound {V : Type*} [Fintype V] [DecidableEq V] {q : V → ℂ} (R : FourRule q)
    [DecidableRel R.graph.Adj] (gp : GeneralDrawing q) (s : Finset V) (hs : s.card = 3) :
    (univ.filter (fun v => ∀ w ∈ s, R.graph.Adj v w)).card ≤ 8 := by
  classical
  let t := univ.filter (fun v => ∀ w ∈ s, R.graph.Adj v w)
  by_contra! hn
  have ht : 9 ≤ t.card := Nat.succ_le_of_lt hn
  let r := (s.equivFinOfCardEq hs).symm.toEmbedding
  let b := (Fin.castLEEmb ht).trans t.equivFin.symm.toEmbedding
  exact R.no_three_nine gp (r.trans (.subtype _)) (b.trans (.subtype _)) (fun i j =>
    ((mem_filter.mp (b j).property).2 _ (r i).property).symm)

theorem FourRule.card_edges_cubed {V : Type*} [Fintype V] {q : V → ℂ} (R : FourRule q)
    [DecidableRel R.graph.Adj] (gp : GeneralDrawing q) :
    R.graph.edgeFinset.card^3 ≤ 28 * (Fintype.card V)^5 := by
  classical
  have h := edges_cube_of_triple_bound R.graph (R.common_triple_bound gp)
  rw [mul_pow] at h
  omega

/-- Uniform little-o in integer form, with a threshold independent of the point set. -/
theorem FourRule.card_edges_subquadratic {V : Type*} [Fintype V] {q : V → ℂ} (R : FourRule q)
    [DecidableRel R.graph.Adj] (gp : GeneralDrawing q) (k : ℕ)
    (hn : 28*k^3 < Fintype.card V) :
    k*R.graph.edgeFinset.card < (Fintype.card V)^2 := by
  have hp : 0 < Fintype.card V := lt_of_le_of_lt (Nat.zero_le _) hn
  by_contra! h
  have hc := calc
    (Fintype.card V)^6 = ((Fintype.card V)^2)^3 := by ring
    _ ≤ (k*R.graph.edgeFinset.card)^3 := Nat.pow_le_pow_left h 3
    _ ≤ k^3 * (28*(Fintype.card V)^5) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (R.card_edges_cubed gp)
    _ = 28*k^3*(Fintype.card V)^5 := by ring
    _ < (Fintype.card V)*(Fintype.card V)^5 := Nat.mul_lt_mul_of_pos_right hn (by positivity)
    _ = (Fintype.card V)^6 := by ring
  exact lt_irrefl _ hc

end MO235776
end

-- BoundsHull
section
open Set
noncomputable section
namespace MO235776

inductive TriangleMeasure | perimeter | twiceArea

def TriangleMeasure.score : TriangleMeasure → ℂ → ℂ → ℂ → ℝ
  | .perimeter, p, a, b => dist p a + dist p b + dist a b
  | .twiceArea, p, a, b => |orient a b p|

/-- Compare the triangle omitting i with the triangle replacing one of its
vertices j by i, keeping the two common vertices k and l. -/
def LargestAt (m : TriangleMeasure) (q : Fin 4 → ℂ) (i : Fin 4) : Prop :=
  ∀ j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    m.score (q i) (q k) (q l) ≤ m.score (q j) (q k) (q l)

private theorem strict_except_convex (f : ℂ → ℝ)
    (h : ∀ x y : ℂ, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r+s=1 →
      f (r • x + s • y) ≤ r*f x+s*f y) (p : ℂ) :
    Convex ℝ {x | f x < f p ∨ x=p} := by
  intro x hx y hy r s hr hs hrs
  change f x < f p ∨ x=p at hx
  change f y < f p ∨ y=p at hy
  change f _ < f p ∨ _ = p
  rcases hr.eq_or_lt with eq|hr'
  · subst r
    simp at hrs
    simpa [hrs] using hy
  rcases hs.eq_or_lt with eq|hs'
  · subst s
    simp at hrs
    simpa [hrs] using hx
  have htop : r*f p+s*f p = f p := by rw [← add_mul, hrs, one_mul]
  have hb := h x y r s hr hs hrs
  rcases hx with hx|rfl <;> rcases hy with hy|rfl
  · exact Or.inl (hb.trans_lt ((add_lt_add (mul_lt_mul_of_pos_left hx hr')
      (mul_lt_mul_of_pos_left hy hs')).trans_eq htop))
  · exact Or.inl (hb.trans_lt ((add_lt_add_left (mul_lt_mul_of_pos_left hx hr') _).trans_eq htop))
  · exact Or.inl (hb.trans_lt ((add_lt_add_right (mul_lt_mul_of_pos_left hy hs') _).trans_eq htop))
  · right
    rw [← add_smul, hrs, one_smul]

private theorem score_mix (m : TriangleMeasure) (a b x y : ℂ) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1) :
    m.score (r • x + s • y) a b ≤ r*m.score x a b+s*m.score y a b := by
  cases m with
  | perimeter =>
    simp only [TriangleMeasure.score]
    linarith [distance_mix hr hs hrs x y a, distance_mix hr hs hrs x y b,
      congrArg (fun t => t * dist a b) hrs]
  | twiceArea =>
    have he : orient a b (r • x+s • y) = r*orient a b x+s*orient a b y := by
      obtain rfl : r=1-s := by linarith
      simp [orient]
      ring
    simp only [TriangleMeasure.score, he]
    simpa only [abs_mul,abs_of_nonneg hr,abs_of_nonneg hs] using
      abs_add_le (r*orient a b x) (s*orient a b y)

private theorem score_ends_lt (m : TriangleMeasure) {a b p : ℂ} (hp : orient a b p ≠ 0) :
    m.score a a b < m.score p a b ∧ m.score b a b < m.score p a b := by
  cases m with
  | twiceArea =>
    have ha : orient a b a=0 := by unfold orient; ring
    have hb : orient a b b=0 := by unfold orient; ring
    simpa [TriangleMeasure.score,ha,hb] using abs_pos.mpr hp
  | perimeter =>
    have h : dist a b < dist a p + dist p b := dist_lt_dist_add_dist_iff.mpr (by
      intro hc
      apply hp
      apply orient_zero_of_collinear
      have he : ({a,b,p} : Set ℂ) = {a,p,b} := by ext; simp; tauto
      rw [he]
      exact hc.collinear)
    simp only [TriangleMeasure.score, dist_self, zero_add, add_zero, dist_comm b a, dist_comm p a]
    exact ⟨by linarith,by linarith⟩

theorem LargestAt.omits_interior {q : Fin 4 → ℂ} (hi : Function.Injective q)
    (gp : GeneralDrawing q) {m : TriangleMeasure} {i j : Fin 4} (hm : LargestAt m q i)
    (hj : q j ∈ convexHull ℝ (q '' ({j} : Set (Fin 4))ᶜ)) : i=j := by
  by_contra hij
  have hex : ∀ i j : Fin 4, i ≠ j → ∃ k l, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      ∀ v : Fin 4, v ≠ j → v=i ∨ v=k ∨ v=l := by decide
  obtain ⟨k,l,hik,hil,hjk,hjl,hkl,hs⟩ := hex i j hij
  let f := fun x => m.score x (q k) (q l)
  have hc := strict_except_convex f (score_mix m (q k) (q l)) (q i)
  obtain ⟨hk,hl⟩ := score_ends_lt m (gp k l i hkl hik.symm hil.symm)
  have hsub : q '' ({j} : Set (Fin 4))ᶜ ⊆ {x | f x < f (q i) ∨ x=q i} := by
    rintro _ ⟨v,hv,rfl⟩
    rcases hs v hv with rfl|rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl hk
    · exact Or.inl hl
  rcases convexHull_min hsub hc hj with h|h
  · exact (hm j k l hij hik hil hjk hjl hkl).not_gt h
  · exact hij (hi h.symm)

private theorem supporting_symm {V : Type*} {q : V → ℂ} {a b : V} (h : supportingEdge q a b) :
    supportingEdge q b a := by
  obtain ⟨L,he,hl⟩ := h
  exact ⟨L,he.symm,fun i hi hj => he ▸ hl i hj hi⟩

private theorem exposed_not_interior {V : Type*} {q : V → ℂ} (hi : Function.Injective q)
    {a b : V} (hne : a ≠ b) (h : supportingEdge q a b) :
    q a ∉ convexHull ℝ (q '' ({a} : Set V)ᶜ) := by
  obtain ⟨L,he,hl⟩ := h
  have hc := strict_except_convex (fun z => -L z)
    (fun x y r s _ _ _ => by simp only [map_add, map_smul, smul_eq_mul]; linarith) (q b)
  have hsub : q '' ({a} : Set V)ᶜ ⊆ {z | -L z < -L (q b) ∨ z=q b} := by
    rintro _ ⟨i,hni,rfl⟩
    by_cases hb : i=b
    · exact Or.inr (congrArg q hb)
    exact Or.inl (neg_lt_neg (he ▸ hl i hni hb))
  intro hm
  rcases convexHull_min hsub hc hm with h|h
  · exact (congrArg Neg.neg he).not_lt h
  · exact hne (hi h)


theorem cut_not_supporting {q : Fin 4 → ℂ} (hi : Function.Injective q) (gp : GeneralDrawing q)
    (m : FourPairing) (hm : ∀ k, FourPairing.weight k q ≤ m.weight q)
    {i : Fin 4} {metric : TriangleMeasure} (ht : LargestAt metric q i) :
    ¬supportingEdge q (m.cut i).1 (m.cut i).2 := by
  have hne : (m.cut i).1 ≠ (m.cut i).2 := by cases m <;> fin_cases i <;> decide
  by_cases he : extremeFour q
  · have hn (p : FourPairing) :
        ¬Collinear ℝ ({q p.first.1,q p.first.2,q p.second.1} : Set ℂ) := by
      intro hc
      exact gp _ _ _ (by cases p <;> decide) (by cases p <;> decide)
        (by cases p <;> decide) (orient_zero_of_collinear hc)
    obtain ⟨z,hx,hy⟩ := maximum_crosses_of_extreme q he hn m hm
    have h₁ : m.second.1 ≠ m.first.1 := by cases m <;> decide
    have h₂ : m.second.1 ≠ m.first.2 := by cases m <;> decide
    have h₃ : m.second.2 ≠ m.first.1 := by cases m <;> decide
    have h₄ : m.second.2 ≠ m.first.2 := by cases m <;> decide
    unfold FourPairing.cut
    split
    · exact crossing_not_supporting h₁ h₂ h₃ h₄ hx.wbtw.mem_segment hy.wbtw.mem_segment
    · exact crossing_not_supporting h₁.symm h₃.symm h₂.symm h₄.symm hy.wbtw.mem_segment hx.wbtw.mem_segment
  · unfold extremeFour at he
    push Not at he
    obtain ⟨j,hj⟩ := he
    have hij := ht.omits_interior hi gp hj
    subst j
    intro hs
    rcases m.cut_incident i with hh|hh
    · exact exposed_not_interior hi hne hs (hh ▸ hj)
    · exact exposed_not_interior hi hne.symm (supporting_symm hs) (hh ▸ hj)

theorem FourRule.retains_supporting {V : Type*} {q : V → ℂ} (R : FourRule q)
    (hi : Function.Injective q) (gp : GeneralDrawing q)
    (ht : ∀ e : Fin 4 ↪ V, ∃ measure, LargestAt measure (q ∘ e) (R.omitted e))
    {a b : V} (hne : a ≠ b) (h : supportingEdge q a b) : R.graph.Adj a b := by
  refine ⟨hne,fun e => ?_⟩
  obtain ⟨measure,hm⟩ := ht e
  have gp' : GeneralDrawing (q ∘ e) := fun _ _ _ h₁ h₂ h₃ =>
    gp _ _ _ (e.injective.ne h₁) (e.injective.ne h₂) (e.injective.ne h₃)
  have hs := cut_not_supporting (hi.comp e.injective) gp' (R.pairing e) (R.maximal e) hm
  have restrict_edge {i j : Fin 4} (h : supportingEdge q (e i) (e j)) :
      supportingEdge (q ∘ e) i j := by
    obtain ⟨L,he,hl⟩ := h
    exact ⟨L,he,fun _ h₁ h₂ => hl _ (e.injective.ne h₁) (e.injective.ne h₂)⟩
  dsimp only
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact hs (restrict_edge h)
  · exact hs (restrict_edge (supporting_symm h))

end MO235776
end
end

-- Entry
section
namespace MO235776
open OMA.S_mo_235776

def matching : Pairing → FourPairing
  | .ab_cd => .ab_cd
  | .ac_bd => .ac_bd
  | .ad_bc => .ad_bc

theorem matching_weight (p : Pairing) (x : Fin 4 → ℂ) :
    (matching p).weight x = p.weight x := by cases p <;> rfl

def forgetTriangle {n : ℕ} {q : Fin n → ℂ} (r : Rule q) : FourRule q where
  pairing f := matching (r.pairing f)
  omitted := r.omitted
  maximal := by
    intro f k
    rw [matching_weight]
    cases k
    · exact r.maximal f .ab_cd
    · exact r.maximal f .ac_bd
    · exact r.maximal f .ad_bc

theorem same_graph {n : ℕ} {q : Fin n → ℂ} (r : Rule q) :
    r.graph = (forgetTriangle r).graph := by
  ext a b
  change (a ≠ b ∧ ∀ f : Fin 4 ↪ Fin n, ¬sameEdge a b (f ((r.pairing f).cut (r.omitted f)).1)
    (f ((r.pairing f).cut (r.omitted f)).2)) ↔ _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro f
  have hcut (p : Pairing) (i : Fin 4) : p.cut i = (matching p).cut i := by cases p <;> rfl
  rw [hcut]
  exact not_congr (or_congr Iff.rfl and_comm)

theorem surviving_edges_cubed {n : ℕ} {q : Fin n → ℂ} (r : Rule q) (gp : GeneralDrawing q) :
    (edgeCount r.graph)^3 ≤ 28 * n^5 := by
  classical
  rw [same_graph]
  unfold edgeCount
  simpa only [Fintype.card_fin] using (forgetTriangle r).card_edges_cubed gp

end MO235776

open MO235776 OMA.S_mo_235776

theorem OMA.solution : type_of% @OMA.S_mo_235776.main := by
  classical
  refine ⟨?_,?_,⟨rhombus_passes,?_,rhombus_short_diagonal⟩,official_three_edge⟩
  · intro n q r
    rw [same_graph]
    constructor
    · unfold edgeCount
      simpa only [Fintype.card_fin] using (forgetTriangle r).card_edges_le
    · intro f z
      exact (forgetTriangle r).noncrossing f
  · intro n q f h hn m hm
    have hnc : ∀ k : FourPairing, ¬Collinear ℝ
        ({q (f k.first.1),q (f k.first.2),q (f k.second.1)} : Set ℂ) := by
      intro k
      cases k
      · exact hn .ab_cd
      · exact hn .ac_bd
      · exact hn .ad_bc
    have hmax : ∀ k : FourPairing, k.weight (q ∘ f) ≤ (matching m).weight (q ∘ f) := by
      intro k
      rw [matching_weight]
      cases k
      · exact hm .ab_cd
      · exact hm .ac_bd
      · exact hm .ad_bc
    have hs := both_edges_safe q f h hnc (matching m) hmax
    cases m <;> exact hs
  · intro m hm
    cases m
    · exact False.elim (hm rfl)
    · exact rhombus_matching .ac_bd (by decide)
    · exact rhombus_matching .ad_bc (by decide)
end

import OMAStatements.S_mo_489362

-- Credit: @Skywardeyes. Proof for Sam Sanders’s question on the complexity of positivity.
section

open scoped Topology ENNReal
open MeasureTheory Set Filter

namespace Logic489

noncomputable def embed (b : ℕ → Bool) : ℝ := (cantorSetHomeomorphNatToBool.symm b).val

theorem embed_ofDigits (b : ℕ → Bool) :
    embed b = Real.ofDigits (fun i => cond (b i) (2 : Fin 3) 0) := rfl

theorem embed_mem (b : ℕ → Bool) : embed b ∈ cantorSet :=
  (cantorSetHomeomorphNatToBool.symm b).property

theorem embed_closedEmbedding : Topology.IsClosedEmbedding embed :=
  isClosed_cantorSet.isClosedEmbedding_subtypeVal.comp
    cantorSetHomeomorphNatToBool.symm.isClosedEmbedding

theorem embed_injective : Function.Injective embed := embed_closedEmbedding.injective

theorem range_embed : range embed = cantorSet := by
  ext x
  exact ⟨fun ⟨b, hb⟩ => hb ▸ embed_mem b, fun hx =>
    ⟨cantorSetHomeomorphNatToBool ⟨x,hx⟩, by simp [embed]⟩⟩

theorem isGδ_embed_iInter (U : ℕ → Set (ℕ → Bool)) (hU : ∀ k, IsOpen (U k)) :
    IsGδ (embed '' (⋂ k, U k)) := by
  choose V hV eqV using fun k => embed_closedEmbedding.isInducing.isOpen_iff.mp (hU k)
  have heq : embed '' (⋂ k, U k) = cantorSet ∩ ⋂ k, V k := by
    rw [← range_embed]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨mem_range_self _, mem_iInter.mpr (fun k => ?_)⟩
      have h := mem_iInter.mp hy k
      rwa [← eqV k] at h
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, mem_iInter.mpr (fun k => by rw [← eqV k]; exact mem_iInter.mp hy k), rfl⟩
  rw [heq]
  exact isClosed_cantorSet.isGδ.inter (IsGδ.iInter_of_isOpen hV)

theorem volume_cantor : volume cantorSet = 0 := by
  have hfin := isCompact_cantorSet.measure_lt_top (μ := volume)
  have half (x : ℝ) : volume (AffineMap.homothety x (1/3 : ℝ) '' cantorSet) =
      ENNReal.ofReal (1/3) * volume cantorSet := by
    rw [Measure.addHaar_image_homothety]
    norm_num
  have h0 : ((fun x : ℝ => x / 3) '' cantorSet) =
      AffineMap.homothety (0 : ℝ) (1/3 : ℝ) '' cantorSet := by
    congr 1
    funext x
    simp [AffineMap.homothety_apply, div_eq_mul_inv, mul_comm]
  have h1 : ((fun x : ℝ => (2+x) / 3) '' cantorSet) =
      AffineMap.homothety (1 : ℝ) (1/3 : ℝ) '' cantorSet := by
    congr 1
    funext x
    simp [AffineMap.homothety_apply]
    ring
  have hh := measure_union_le (μ := (volume : Measure ℝ)) ((· / 3) '' cantorSet) ((fun x => (2 + x) / 3) '' cantorSet)
  rw [← cantorSet_eq_union_halves, h0, h1, half, half] at hh
  have hq : ENNReal.ofReal (1/3) * volume cantorSet ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have H := (ENNReal.toReal_eq_zero_iff (volume cantorSet)).mp
  have h := (ENNReal.toReal_le_toReal hfin.ne (ENNReal.add_ne_top.mpr ⟨hq,hq⟩)).mpr hh
  rw [ENNReal.toReal_add hq hq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h
  exact (H (by linarith [ENNReal.toReal_nonneg (a := volume cantorSet)])).resolve_right hfin.ne

end Logic489
end

section

namespace TreeCoding
open Set

abbrev Bits := ℕ → Bool
abbrev Oracle := List ℕ → Bool

def HasBranch (T : Oracle) : Prop :=
  ∃ a : ℕ → ℕ, ∀ k, T (List.ofFn (fun i : Fin k => a i)) = true

def row (b : Bits) (i a : ℕ) : Prop :=
  b (Nat.pair i a) = true ∧ ∀ j < a, b (Nat.pair i j) = false

def level (T : Oracle) (k : ℕ) : Set Bits :=
  {b | ∃ s : Fin k → ℕ, T (List.ofFn s) = true ∧ ∀ i : Fin k, row b i.val (s i)}

def accepted (T : Oracle) (b : Bits) : Prop := ∀ k, b ∈ level T k

theorem row_unique {b : Bits} {i a c : ℕ} (u : row b i a) (v : row b i c) : a = c := by
  rcases lt_trichotomy a c with h | h | h
  · have := v.2 a h
    simp [u.1] at this
  · exact h
  · have := u.2 c h
    simp [v.1] at this

theorem decode {T : Oracle} {b : Bits} (h : accepted T b) : HasBranch T := by
  have hit (i : ℕ) : ∃ a, row b i a := by
    obtain ⟨s, _, hs⟩ := h (i+1)
    exact ⟨_, hs ⟨i,Nat.lt_succ_self i⟩⟩
  choose a ha using hit
  refine ⟨a, fun k => ?_⟩
  obtain ⟨s, ts, hs⟩ := h k
  have eq : (fun i : Fin k => a i.val) = s := funext fun i => row_unique (ha i) (hs i)
  simpa only [eq] using ts

theorem encode (a : ℕ → ℕ) (T : Oracle) (ht : ∀ k, T (List.ofFn (fun i : Fin k => a i)) = true) :
    accepted T (fun j => decide (a j.unpair.1 = j.unpair.2)) := by
  intro k
  refine ⟨fun i => a i, ht k, fun i => ?_⟩
  constructor
  · simp
  · intro j hj
    simp [Nat.ne_of_gt hj]

theorem isOpen_row (i a : ℕ) : IsOpen {b : Bits | row b i a} := by
  have eq : {b : Bits | row b i a} =
      {b | b (Nat.pair i a) = true} ∩ ⋂ j : Fin a, {b : Bits | b (Nat.pair i j) = false} := by
    ext b
    simp only [row, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · exact fun h => ⟨h.1, fun j => h.2 j j.isLt⟩
    · exact fun h => ⟨h.1, fun j hj => h.2 ⟨j,hj⟩⟩
  rw [eq]
  exact ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply _)).inter
    (isOpen_iInter_of_finite (fun j : Fin a => (isOpen_discrete ({false} : Set Bool)).preimage (continuous_apply (Nat.pair i j))))

theorem isOpen_level (T : Oracle) (k : ℕ) : IsOpen (level T k) := by
  let valid := {s : Fin k → ℕ // T (List.ofFn s) = true}
  have eq : level T k = ⋃ s : valid, ⋂ i : Fin k, {b : Bits | row b i (s.val i)} := by
    ext b
    simp only [level, mem_ofPred_eq, mem_iUnion, mem_iInter]
    exact ⟨fun ⟨s,h,hs⟩ => ⟨⟨s,h⟩,hs⟩, fun ⟨s,h⟩ => ⟨s.val,s.property,h⟩⟩
  rw [eq]
  exact isOpen_iUnion fun s => isOpen_iInter_of_finite fun i => isOpen_row _ _

end TreeCoding
end

section

open Set Filter
open scoped Topology

namespace Logic489

def interleave (a b : ℕ → Bool) (i : ℕ) : Bool :=
  if i % 2 = 0 then a (i / 2) else b (i / 2)

def Good (b : ℕ → Bool) : Prop := ∀ c : Bool, ∀ N : ℕ, ∃ k ≥ N, b k = c

def infBit (b : ℕ → Bool) (j : ℕ) : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, b (Nat.pair (j + 1) k) = true

noncomputable def value (b : ℕ → Bool) : ℝ := by
  classical
  exact if Good b then
    Real.ofDigits (fun j => if infBit b j then (1 : Fin 2) else 0) else 0

theorem value_mem (b : ℕ → Bool) : value b ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold value
  split
  · exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  · simp

theorem good_of_value_pos {b : ℕ → Bool} (hb : 0 < value b) : Good b := by
  classical
  by_contra h
  simp [value, h] at hb

def digitTail (d : ℕ → Fin 2) (i : ℕ) : Bool :=
  if i.unpair.1 = 0 then decide (i.unpair.2 % 2 = 0)
  else decide (d (i.unpair.1 - 1) = 1)

theorem value_of_tail {b : ℕ → Bool} {d : ℕ → Fin 2} {M : ℕ}
    (hb : ∀ i ≥ M, b i = digitTail d i) : value b = Real.ofDigits d := by
  classical
  have bound (j k : ℕ) : k ≤ Nat.pair j k := Nat.right_le_pair j k
  have hg : Good b := by
    intro c N
    cases c with
    | false =>
      let k := 2*(M+N)+1
      refine ⟨Nat.pair 0 k, le_trans (by dsimp [k]; omega) (bound _ _), ?_⟩
      rw [hb _ (le_trans (by dsimp [k]; omega) (bound _ _))]
      simp [digitTail, k]
    | true =>
      let k := 2*(M+N)
      refine ⟨Nat.pair 0 k, le_trans (by dsimp [k]; omega) (bound _ _), ?_⟩
      rw [hb _ (le_trans (by dsimp [k]; omega) (bound _ _))]
      simp [digitTail, k]
  have hc (j : ℕ) : infBit b j ↔ d j = 1 := by
    constructor
    · intro h
      obtain ⟨k, hk, hbk⟩ := h M
      rw [hb _ (hk.trans (bound _ _))] at hbk
      simpa [digitTail] using hbk
    · intro h N
      refine ⟨max N M, le_max_left _ _, ?_⟩
      rw [hb _ ((le_max_right N M).trans (bound _ _))]
      simp [digitTail, h]
  simp only [value, if_pos hg]
  congr 1
  funext j
  rw [hc]
  split <;> rename_i h
  · exact h.symm
  · have h' := (d j).isLt
    apply Fin.ext
    have hn : (d j).val ≠ 1 := by simpa [Fin.ext_iff] using h
    change 0 = (d j).val
    omega

theorem prefix_value {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (b : ℕ → Bool)
    (n : ℕ) (c : Bool) :
    ∃ b' : ℕ → Bool, (∀ i < n, b' i = b i) ∧ b' n = c ∧ value b' = r := by
  obtain ⟨d, _, hd⟩ := (Real.ofDigits_SurjOn (b := 2) (by decide)) hr
  let b' : ℕ → Bool := fun i => if i < n then b i else if i = n then c else digitTail d i
  refine ⟨b', fun i hi => by simp [b', hi], by simp [b'], ?_⟩
  rw [← hd]
  apply value_of_tail (M := n+1)
  intro i hi
  simp [b', show ¬ i < n by omega, show i ≠ n by omega]

private theorem embed_eq_cantor (b : ℕ → Bool) :
    embed b = (2/3 : ℝ) * Cardinal.cantorFunction (1/3 : ℝ) b := by
  rw [embed_ofDigits, Real.ofDigits, Cardinal.cantorFunction, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold Real.ofDigitsTerm Cardinal.cantorFunctionAux
  cases h : b n <;> simp [pow_succ, h]
  ring

theorem embed_lex {u w : ℕ → Bool} {n : ℕ} (h : ∀ i < n, u i = w i)
    (hu : u n = false) (hw : w n = true) : embed u < embed w := by
  rw [embed_eq_cantor, embed_eq_cantor]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact Cardinal.increasing_cantorFunction (by norm_num) (by norm_num) h hu hw

private theorem interleave_lex {a b b' : ℕ → Bool} {k : ℕ}
    (hp : ∀ i < k, b i = b' i) (hb : b k = false) (hb' : b' k = true) :
    embed (interleave a b) < embed (interleave a b') := by
  apply embed_lex (n := 2*k+1)
  · intro i hi
    unfold interleave
    split <;> rename_i h
    · rfl
    · exact hp _ (by omega)
  · simp [interleave, show (2*k+1)/2 = k by omega, hb]
  · simp [interleave, show (2*k+1)/2 = k by omega, hb']

private theorem approach {a b : ℕ → Bool} {t : ℕ → ℕ → Bool}
    (h : ∀ N i, i < N → t N i = b i) :
    Tendsto (fun N => embed (interleave a (t N))) atTop (𝓝 (embed (interleave a b))) := by
  apply embed_closedEmbedding.continuous.continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (i+1)] with N hN
  simp only [interleave]
  split
  · rfl
  · exact (h N _ (by omega)).symm

theorem reach_right (a b : ℕ → Bool) (hb : 0 < value b) {y r : ℝ}
    (hy : embed (interleave a b) < y) (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ b' : ℕ → Bool, embed (interleave a b') ∈ Ioo (embed (interleave a b)) y ∧ value b' = r := by
  choose k hk hbit using (good_of_value_pos hb) false
  choose t hp hflip hv using fun N => prefix_value hr b (k N) true
  have ht := approach (a := a) (b := b) (t := t) (fun N i hi => hp N i (hi.trans_le (hk N)))
  obtain ⟨N,hN⟩ := (ht.eventually_lt_const hy).exists
  exact ⟨t N, ⟨interleave_lex (fun i hi => (hp N i hi).symm) (hbit N) (hflip N), hN⟩, hv N⟩

theorem reach_left (a b : ℕ → Bool) (hb : 0 < value b) {y r : ℝ}
    (hy : y < embed (interleave a b)) (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ b' : ℕ → Bool, embed (interleave a b') ∈ Ioo y (embed (interleave a b)) ∧ value b' = r := by
  choose k hk hbit using (good_of_value_pos hb) true
  choose t hp hflip hv using fun N => prefix_value hr b (k N) false
  have ht := approach (a := a) (b := b) (t := t) (fun N i hi => hp N i (hi.trans_le (hk N)))
  obtain ⟨N,hN⟩ := (ht.eventually_const_lt hy).exists
  exact ⟨t N, ⟨hN, interleave_lex (hp N) (hflip N) (hbit N)⟩, hv N⟩

def evenBits (d : ℕ → Bool) (i : ℕ) : Bool := d (2*i)
def oddBits (d : ℕ → Bool) (i : ℕ) : Bool := d (2*i+1)

@[simp] theorem evenBits_interleave (a b : ℕ → Bool) : evenBits (interleave a b) = a := by
  funext i
  simp [evenBits, interleave]

@[simp] theorem oddBits_interleave (a b : ℕ → Bool) : oddBits (interleave a b) = b := by
  funext i
  simp [oddBits, interleave, show (2*i+1)/2 = i by omega]

@[simp] theorem interleave_parts (d : ℕ → Bool) : interleave (evenBits d) (oddBits d) = d := by
  funext i
  by_cases h : i % 2 = 0
  · simpa [interleave, evenBits, h] using congrArg d (show 2*(i/2) = i by omega)
  · simpa [interleave, oddBits, h] using congrArg d (show 2*(i/2)+1 = i by omega)

noncomputable def branchSignal (E : Set (ℕ → Bool)) (x : ℝ) : ℝ := by
  classical
  exact if hx : x ∈ cantorSet then
    let d := cantorSetHomeomorphNatToBool ⟨x, hx⟩
    if evenBits d ∈ E then value (oddBits d) else 0
  else 0

theorem branchSignal_off (E : Set (ℕ → Bool)) {x : ℝ} (hx : x ∉ cantorSet) :
    branchSignal E x = 0 := by simp [branchSignal, hx]

theorem branchSignal_embed (E : Set (ℕ → Bool)) (d : ℕ → Bool) :
    branchSignal E (embed d) = (by classical exact if evenBits d ∈ E then value (oddBits d) else 0) := by
  classical
  unfold branchSignal
  rw [dif_pos (embed_mem d)]
  have h : cantorSetHomeomorphNatToBool ⟨embed d, embed_mem d⟩ = d :=
    cantorSetHomeomorphNatToBool.apply_symm_apply d
  simp only [h]

theorem branchSignal_interleave {E : Set (ℕ → Bool)} {a : ℕ → Bool} (ha : a ∈ E) (b : ℕ → Bool) :
    branchSignal E (embed (interleave a b)) = value b := by
  classical
  simp [branchSignal_embed, ha]

theorem branchSignal_mem (E : Set (ℕ → Bool)) (x : ℝ) : branchSignal E x ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases hx : x ∈ cantorSet
  · rw [← range_embed] at hx
    obtain ⟨d,rfl⟩ := hx
    rw [branchSignal_embed]
    split
    · exact value_mem _
    · simp
  · simp [branchSignal_off E hx]

theorem branchSignal_positive {E : Set (ℕ → Bool)} {x : ℝ} (hx : 0 < branchSignal E x) :
    ∃ a ∈ E, ∃ b, x = embed (interleave a b) ∧ 0 < value b := by
  classical
  have h : x ∈ range embed := by
    rw [range_embed]
    by_contra h
    simp [branchSignal_off E h] at hx
  obtain ⟨d,rfl⟩ := h
  rw [branchSignal_embed] at hx
  split at hx <;> rename_i ha
  · exact ⟨_, ha, _, by simp, hx⟩
  · simp at hx

theorem branchSignal_detects (E : Set (ℕ → Bool)) :
    (∃ x, branchSignal E x > 1/2) ↔ E.Nonempty := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha,-⟩ := branchSignal_positive (by linarith : 0 < branchSignal E x)
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,-,-,hb⟩ := prefix_value (r := 1) (by simp) (fun _ => false) 0 false
    exact ⟨embed (interleave a b), by rw [branchSignal_interleave ha, hb]; norm_num⟩

theorem branchSignal_darboux (E : Set (ℕ → Bool)) {x y r : ℝ} (hxy : x ≤ y)
    (hr : r ∈ uIcc (branchSignal E x) (branchSignal E y)) :
    ∃ z ∈ Icc x y, branchSignal E z = r := by
  obtain rfl | hxy := hxy.eq_or_lt
  · have heq : r = branchSignal E x := by simpa using hr
    exact ⟨x, ⟨le_rfl, le_rfl⟩, heq.symm⟩
  have hr01 : r ∈ Icc (0 : ℝ) 1 :=
    (uIcc_subset_Icc (branchSignal_mem E x) (branchSignal_mem E y)) hr
  by_cases hx : 0 < branchSignal E x
  · obtain ⟨a,ha,b,rfl,hb⟩ := branchSignal_positive hx
    obtain ⟨b',hpos,hv⟩ := reach_right a b hb hxy hr01
    exact ⟨_, ⟨hpos.1.le,hpos.2.le⟩, (branchSignal_interleave ha _).trans hv⟩
  by_cases hy : 0 < branchSignal E y
  · obtain ⟨a,ha,b,rfl,hb⟩ := branchSignal_positive hy
    obtain ⟨b',hpos,hv⟩ := reach_left a b hb hxy hr01
    exact ⟨_, ⟨hpos.1.le,hpos.2.le⟩, (branchSignal_interleave ha _).trans hv⟩
  have hx0 := le_antisymm (not_lt.mp hx) (branchSignal_mem E x).1
  have hy0 := le_antisymm (not_lt.mp hy) (branchSignal_mem E y).1
  simp [hx0,hy0] at hr
  exact ⟨x, ⟨le_rfl,hxy.le⟩, hx0.trans hr.symm⟩

end Logic489
end

section

open Set Filter MeasureTheory BoxIntegral
open scoped Topology

namespace OMA.P_mo_489362

/-- Classical Riemann integrability on each bounded nondegenerate interval. -/
def locallyRiemann (f : ℝ → ℝ) : Prop :=
  ∀ I : Box Unit, BoxIntegral.Integrable I IntegrationParams.Riemann
    (fun x => f (x ())) BoxAdditiveMap.volume

theorem locallyRiemann_of_cantor_support
    (hnull : (volume : Measure ℝ) cantorSet = 0)
    (f : ℝ → ℝ) (hb : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    (hs : ∀ t, t ∉ cantorSet → f t = 0) : locallyRiemann f := by
  intro I
  refine integrable_of_bounded_and_ae_continuous (ι := Unit) (I := I)
    (f := fun x : Unit → ℝ => f (x ())) IntegrationParams.Riemann ?_ (volume : Measure (Unit → ℝ)) ?_
  · exact ⟨1, fun x _ => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hb _).1] using (hb (x ())).2⟩
  · have hout : ∀ᵐ t : ℝ, t ∉ cantorSet := by
      rw [ae_iff]
      simpa using hnull
    have hpi : ∀ᵐ x : Unit → ℝ, x () ∉ cantorSet :=
      (volume_preserving_piUnique (fun _ : Unit => ℝ)).quasiMeasurePreserving.ae hout
    filter_upwards [hpi] with x hx
    have hnear : ∀ᶠ y in 𝓝 x, y () ∉ cantorSet :=
      (continuous_apply ()).continuousAt (isClosed_cantorSet.isOpen_compl.mem_nhds hx)
    have heq : (fun y : Unit → ℝ => f (y ())) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      hnear.mono (fun y hy => hs _ hy)
    exact continuousAt_const.congr_of_eventuallyEq heq

end OMA.P_mo_489362
end

section
open Filter Topology
namespace Logic489

def mass (s : Finset ℕ) : ℚ := ∑ j ∈ s, ((2 : ℚ) ^ (j+1))⁻¹

theorem digits_lower_cut (P : ℕ → Prop) [DecidablePred P] (q : ℚ) :
    (q : ℝ) < Real.ofDigits (fun i => if P i then (1 : Fin 2) else 0) ↔
    ∃ s : Finset ℕ, q < mass s ∧ ∀ i ∈ s, P i := by
  classical
  let d : ℕ → Fin 2 := fun i => if P i then 1 else 0
  have term (i : ℕ) : Real.ofDigitsTerm d i = if P i then ((2 : ℝ) ^ (i+1))⁻¹ else 0 := by
    by_cases h : P i <;> simp [Real.ofDigitsTerm, d, h]
  have sum_eq (s : Finset ℕ) : (∑ i ∈ s, Real.ofDigitsTerm d i) = (mass (s.filter P) : ℝ) := by
    simp [term, mass, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : P i <;> simp [hi]
  constructor
  · intro h
    have lim : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, Real.ofDigitsTerm d i) atTop
        (𝓝 (Real.ofDigits d)) := Real.summable_ofDigitsTerm.hasSum
    obtain ⟨s, hs⟩ := (lim.eventually_const_lt h).exists
    rw [sum_eq] at hs
    exact ⟨s.filter P, by exact_mod_cast hs, fun i hi => (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨s, hs, hp⟩
    have eq : s.filter P = s := Finset.filter_true_of_mem hp
    have le : ∑ i ∈ s, Real.ofDigitsTerm d i ≤ Real.ofDigits d :=
      Real.summable_ofDigitsTerm.sum_le_tsum _ (fun _ _ => Real.ofDigitsTerm_nonneg)
    rw [sum_eq,eq] at le
    exact lt_of_lt_of_le (by exact_mod_cast hs) le

theorem value_lower_cut (b : ℕ → Bool) (q : ℚ) :
    (q : ℝ) < value b ↔ q < 0 ∨
      (Good b ∧ ∃ s : Finset ℕ, q < mass s ∧ ∀ i ∈ s, infBit b i) := by
  classical
  by_cases hg : Good b
  · rw [value, if_pos hg, digits_lower_cut]
    simp only [hg, true_and]
    constructor
    · exact Or.inr
    · rintro (hn | h)
      · exact ⟨∅,by simpa [mass] using hn, by simp⟩
      · exact h
  · simp [value, hg]
end Logic489
end

section

open Set Filter Metric
open scoped Topology
namespace Logic489

def DoubleLimit (f : ℝ → ℝ) : Prop :=
  ∃ (g : ℕ → ℝ → ℝ) (u : ℕ → ℕ → ℝ → ℝ),
    (∀ n m, Continuous (u n m)) ∧
    (∀ n x, Tendsto (fun m => u n m x) atTop (𝓝 (g n x))) ∧
    ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))

private theorem open_approx (U : Set ℝ) (hU : IsOpen U) :
    ∃ a : ℕ → ℝ → ℝ, (∀ m, Continuous (a m)) ∧
      ∀ x, Tendsto (fun m => a m x) atTop (𝓝 (U.indicator (fun _ => (1:ℝ)) x)) := by
  let r (n : ℕ) : ℝ := 1/(n+1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let a (m : ℕ) (x : ℝ) : ℝ := 1 - (thickenedIndicator (hr m) Uᶜ x : ℝ)
  refine ⟨a, fun m => continuous_const.sub (NNReal.continuous_coe.comp
    (thickenedIndicator (hr m) Uᶜ).continuous), fun x => ?_⟩
  have h := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hr
    tendsto_one_div_add_atTop_nhds_zero_nat Uᶜ) x
  rw [hU.isClosed_compl.closure_eq] at h
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub (NNReal.continuous_coe.continuousAt.tendsto.comp h)
  by_cases hx : x ∈ U <;> simpa [a,hx] using hh

private noncomputable def bitsOf (P : ℕ → Set ℝ) (x : ℝ) (j : ℕ) : Fin 2 := by
  classical exact if x ∈ P j then 1 else 0

theorem digitBaireTwo (P : ℕ → Set ℝ) (hP : ∀ j, IsGδ (P j)) :
    DoubleLimit (fun x => Real.ofDigits (bitsOf P x)) := by
  classical
  choose V hV eV using fun j => (hP j).eq_iInter_nat
  let W (j n : ℕ) : Set ℝ := ⋂ k : Fin n, V j k
  have hW (j n) : IsOpen (W j n) := isOpen_iInter_of_finite (fun k => hV _ k)
  choose a ha la using fun j n => open_approx (W j n) (hW j n)
  let digits (n : ℕ) (x : ℝ) (j : ℕ) : Fin 2 := if j < n ∧ x ∈ W j n then 1 else 0
  let g (n : ℕ) (x : ℝ) := Real.ofDigits (digits n x)
  let u (n m : ℕ) (x : ℝ) := ∑ j ∈ Finset.range n, a j n m x * ((2:ℝ)^(j+1))⁻¹
  refine ⟨g,u,fun n m => continuous_finsetSum _ (fun j _ => (ha j n m).mul continuous_const),?_,?_⟩
  · intro n x
    have hg : g n x = ∑ j ∈ Finset.range n, (W j n).indicator (fun _ => (1 : ℝ)) x * ((2:ℝ)^(j+1))⁻¹ := by
      unfold g
      rw [Real.ofDigits_eq_sum_add_ofDigits (digits n x) n]
      have tail : (fun j => digits n x (j+n)) = fun _ => 0 := by
        funext j
        simp [digits, show ¬j+n<n by omega]
      rw [tail]
      simp only [Real.ofDigits, Real.ofDigitsTerm, Fin.val_zero, Nat.cast_zero, zero_mul,
        tsum_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hx : x ∈ W j n <;> simp [digits,Finset.mem_range.mp hj,hx]
    rw [hg]
    exact tendsto_finsetSum _ (fun j _ => (la j n x).mul_const _)
  · intro x
    apply Real.continuous_ofDigits.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    by_cases h : x ∈ P j
    · have hx := mem_iInter.mp (eV j ▸ h)
      filter_upwards [eventually_ge_atTop (j+1)] with n hn
      have hw : x ∈ W j n := mem_iInter.mpr (fun k => hx k)
      simp [digits,bitsOf,h,hw,show j < n by omega]
    · have hx : ∃ k, x ∉ V j k := by simpa [eV j] using h
      obtain ⟨k,hk⟩ := hx
      filter_upwards [eventually_ge_atTop (k+1)] with n hn
      have hw : x ∉ W j n := fun hw => hk (mem_iInter.mp hw ⟨k,by omega⟩)
      simp [digits,bitsOf,h,hw]

private theorem isGδ_recurrent (m : ℕ → ℕ) (c : Bool) :
    IsGδ {b : ℕ → Bool | ∀ N : ℕ, ∃ k ≥ N, b (m k) = c} := by
  have eq : {b : ℕ → Bool | ∀ N : ℕ, ∃ k ≥ N, b (m k) = c} =
      ⋂ N : ℕ, ⋃ k : {k : ℕ // N ≤ k}, {b : ℕ → Bool | b (m k) = c} := by
    ext b
    simp
  rw [eq]
  apply IsGδ.iInter_of_isOpen
  intro N
  apply isOpen_iUnion
  intro k
  have hf : Continuous (fun b : ℕ → Bool => b (m k.val)) := continuous_apply _
  exact (isOpen_discrete ({c} : Set Bool)).preimage hf

private def digitSet (T : TreeCoding.Oracle) (j : ℕ) : Set (ℕ → Bool) :=
  {d | TreeCoding.accepted T (evenBits d) ∧ Good (oddBits d) ∧ infBit (oddBits d) j}

private theorem digitSet_gdelta (T : TreeCoding.Oracle) (j : ℕ) : IsGδ (digitSet T j) := by
  have he : Continuous evenBits := continuous_pi (fun i => continuous_apply (2*i))
  have hA : IsGδ {d | TreeCoding.accepted T (evenBits d)} := by
    have eq : {b | TreeCoding.accepted T b} = ⋂ k, TreeCoding.level T k := by ext; simp [TreeCoding.accepted]
    exact (eq ▸ IsGδ.iInter_of_isOpen (TreeCoding.isOpen_level T)).preimage he
  have hg : IsGδ {d | Good (oddBits d)} := by
    have eq : {d | Good (oddBits d)} =
        ⋂ c : Bool, {d : ℕ → Bool | ∀ N : ℕ, ∃ k ≥ N, d (2*k+1) = c} := by ext; simp [Good,oddBits]
    rw [eq]
    exact .iInter fun c => isGδ_recurrent _ c
  have hj : IsGδ {d | infBit (oddBits d) j} :=
    isGδ_recurrent (fun k => 2*Nat.pair (j+1) k+1) true
  exact hA.inter (hg.inter hj)

private theorem zero_digit_val : Real.ofDigits (fun _ : ℕ => (0 : Fin 2)) = 0 := by
  simp [Real.ofDigits,Real.ofDigitsTerm]

theorem branchSignal_baire (T : TreeCoding.Oracle) :
    DoubleLimit (branchSignal {b | TreeCoding.accepted T b}) := by
  classical
  let P (j : ℕ) : Set ℝ := embed '' digitSet T j
  have hP (j : ℕ) : IsGδ (P j) := by
    obtain ⟨U,hU,eU⟩ := (digitSet_gdelta T j).eq_iInter_nat
    simpa [P,eU] using isGδ_embed_iInter U hU
  have eq : branchSignal {b | TreeCoding.accepted T b} = fun x => Real.ofDigits (bitsOf P x) := by
    funext x
    by_cases hx : x ∈ cantorSet
    · rw [← range_embed] at hx
      obtain ⟨d,rfl⟩ := hx
      have hd (j : ℕ) : embed d ∈ P j ↔ TreeCoding.accepted T (evenBits d) ∧ Good (oddBits d) ∧ infBit (oddBits d) j :=
        embed_injective.mem_set_image
      have hb : bitsOf P (embed d) = fun j => if TreeCoding.accepted T (evenBits d) ∧ Good (oddBits d) ∧ infBit (oddBits d) j then 1 else 0 := by
        funext j
        simp only [bitsOf, hd]
      rw [branchSignal_embed, hb]
      by_cases ha : TreeCoding.accepted T (evenBits d) <;> by_cases hg : Good (oddBits d) <;>
        simp [ha,hg,value,zero_digit_val]
    · have hn (j : ℕ) : x ∉ P j := fun ⟨d,_,e⟩ => hx (e ▸ embed_mem d)
      have hb : bitsOf P x = fun _ => 0 := by funext j; simp [bitsOf,hn]
      rw [branchSignal_off _ hx,hb,zero_digit_val]
  rw [eq]
  exact digitBaireTwo P hP

end Logic489

end

section

open Set

namespace Logic489

open OMA.S_mo_489362 (endpoint cylinder realBit)

def matchesBits : List Bool → (ℕ → Bool) → Prop
  | [], _ => True
  | h :: t, b => b 0 = h ∧ matchesBits t (fun n => b (n+1))

private theorem lower_bound (s : List Bool) : -(1/2) ≤ endpoint (-1/2) s := by
  induction s with
  | nil => norm_num [endpoint]
  | cons h t ih => cases h <;> simp only [endpoint, Bool.false_eq_true, if_false, if_true] <;> linarith

private theorem upper_bound (s : List Bool) : endpoint (3/2) s ≤ 3/2 := by
  induction s with
  | nil => rfl
  | cons h t ih => cases h <;> simp only [endpoint, Bool.false_eq_true, if_false, if_true] <;> linarith

theorem embed_step (b : ℕ → Bool) :
    embed b = ((if b 0 then 2 else 0) + embed (fun n => b (n+1))) / 3 := by
  simp only [embed_ofDigits]
  rw [Real.ofDigits_eq_sum_add_ofDigits (fun i => cond (b i) (2 : Fin 3) 0) 1]
  cases eqn : b 0 <;> simp [Real.ofDigitsTerm, eqn, div_eq_mul_inv] <;> ring

theorem embed_mem_cylinder_iff (s : List Bool) (b : ℕ → Bool) :
    embed b ∈ cylinder s ↔ matchesBits s b := by
  induction s generalizing b with
  | nil =>
    have hh := cantorSet_subset_unitInterval (embed_mem b)
    simp [cylinder, endpoint, matchesBits]
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  | cons h s ih =>
    have hlo := (Rat.cast_le (K := ℝ)).mpr (lower_bound s)
    have hhi := (Rat.cast_le (K := ℝ)).mpr (upper_bound s)
    push_cast at hlo hhi
    have he := embed_step b
    have ht := cantorSet_subset_unitInterval (embed_mem (fun n => b (n+1)))
    simp only [matchesBits, ← ih, cylinder, mem_Ioo]
    cases h <;> cases e : b 0 <;> simp [e, endpoint] at he ⊢
    all_goals first
      | constructor <;> intro H <;> exact ⟨by linarith [H.1], by linarith [H.2]⟩
      | intro H; linarith [ht.1,ht.2]

def prefixBits : ℕ → (ℕ → Bool) → List Bool
  | 0, _ => []
  | n + 1, b => b 0 :: prefixBits n (fun j => b (j+1))

@[simp] theorem prefixBits_length (n : ℕ) (b : ℕ → Bool) : (prefixBits n b).length = n := by
  induction n generalizing b <;> simp_all [prefixBits]

theorem matchesBits_prefixBits (n : ℕ) (b : ℕ → Bool) : matchesBits (prefixBits n b) b := by
  induction n generalizing b <;> simp_all [prefixBits, matchesBits]

private def extendBits : List Bool → (ℕ → Bool)
  | [] => fun _ => false
  | h :: s => fun n => Nat.casesOn n h (extendBits s)

private theorem matchesBits_extend (s : List Bool) : matchesBits s (extendBits s) := by
  induction s <;> simp_all [extendBits, matchesBits]

private theorem endpoint_sub (a b : ℚ) (s : List Bool) :
    endpoint a s - endpoint b s = (a-b) * (1/3)^s.length := by
  induction s with
  | nil => simp [endpoint]
  | cons h s ih =>
    simp only [endpoint, List.length_cons, pow_succ]
    linarith

/-- The Cantor set has a fixed effective G-delta code: at level n take the union
of the rational intervals for all binary words of length n. -/
theorem mem_cantor_iff_cylinder_covers (x : ℝ) :
    x ∈ cantorSet ↔ ∀ n : ℕ, ∃ s : List Bool, s.length = n ∧ x ∈ cylinder s := by
  constructor
  · rw [← range_embed]
    rintro ⟨b, rfl⟩ n
    exact ⟨prefixBits n b, prefixBits_length n b,
      (embed_mem_cylinder_iff ..).mpr (matchesBits_prefixBits n b)⟩
  · intro hx
    rw [← isClosed_cantorSet.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (1/3 : ℝ)^n < ε/2 :=
      exists_pow_lt_of_lt_one (by positivity) (by norm_num)
    obtain ⟨s, rfl, hs⟩ := hx n
    let y := embed (extendBits s)
    have hy : y ∈ cylinder s := (embed_mem_cylinder_iff ..).mpr (matchesBits_extend s)
    refine ⟨y, embed_mem _, ?_⟩
    have hdiff := congrArg (fun q : ℚ => (q : ℝ)) (endpoint_sub (3/2) (-1/2) s)
    push_cast at hdiff
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1,hs.2,hy.1,hy.2], by linarith [hs.1,hs.2,hy.1,hy.2]⟩


private theorem matchesBits_at {s : List Bool} {b : ℕ → Bool} (h : matchesBits s b)
    (j : ℕ) (hj : j < s.length) : s[j]? = some (b j) := by
  induction s generalizing b j with
  | nil => simp at hj
  | cons c s ih =>
    obtain ⟨hc,hs⟩ := h
    cases j with
    | zero => simp [hc]
    | succ j => exact ih hs j (by simpa using hj)

theorem realBit_embed (b : ℕ → Bool) (j : ℕ) (c : Bool) :
    realBit (embed b) j c ↔ b j = c := by
  constructor
  · rintro ⟨s,hl,hs,hx⟩
    have eq := matchesBits_at ((embed_mem_cylinder_iff _ _).mp hx) j (by omega)
    simpa [hs] using eq.symm
  · rintro rfl
    let s := prefixBits (j+1) b
    have hl : s.length = j+1 := prefixBits_length _ _
    have hm : matchesBits s b := matchesBits_prefixBits _ _
    exact ⟨s,hl,matchesBits_at hm _ (by omega), (embed_mem_cylinder_iff _ _).mpr hm⟩

end Logic489

end

section

open Set
namespace Logic489

open OMA.S_mo_489362 (realAbove realBit cylinder)

theorem realAbove_iff (T : TreeCoding.Oracle) (x : ℝ) (q : ℚ) :
    (q : ℝ) < branchSignal {b | TreeCoding.accepted T b} x ↔ realAbove T x q := by
  classical
  unfold realAbove
  rw [← mem_cantor_iff_cylinder_covers]
  by_cases hx : x ∈ cantorSet
  · rw [← range_embed] at hx
    obtain ⟨d,rfl⟩ := hx
    simp only [realBit_embed, embed_mem, true_and, branchSignal_embed, Set.mem_ofPred_eq]
    change ((q : ℝ) < (if TreeCoding.accepted T (evenBits d) then value (oddBits d) else 0)) ↔
      q < 0 ∨ TreeCoding.accepted T (evenBits d) ∧ Good (oddBits d) ∧
        ∃ s : Finset ℕ, q < mass s ∧ ∀ j ∈ s, infBit (oddBits d) j
    by_cases ha : TreeCoding.accepted T (evenBits d)
    · simp [ha,value_lower_cut]
    · simp [ha]
  · simp [hx,branchSignal_off _ hx]

end Logic489
end


open Logic489 TreeCoding in
theorem OMA.solution : type_of% @OMA.S_mo_489362.main := by
  classical
  let E (T : TreeCoding.Oracle) := {b | TreeCoding.accepted T b}
  refine ⟨fun T => branchSignal (E T), fun T => ?_⟩
  refine ⟨branchSignal_mem _, fun x hx => branchSignal_off _ hx,
    OMA.P_mo_489362.locallyRiemann_of_cantor_support volume_cantor _ (branchSignal_mem _)
      (fun x hx => branchSignal_off _ hx),
    fun _ _ h _ hr => branchSignal_darboux _ h hr, branchSignal_baire T, realAbove_iff T, ?_⟩
  rw [branchSignal_detects]
  exact ⟨fun ⟨_,ha⟩ => TreeCoding.decode ha, fun ⟨a,ha⟩ => ⟨_,TreeCoding.encode a T ha⟩⟩

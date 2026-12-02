import OMAStatements.S_mo_488583
import Mathlib

/-!
# Nearest-neighbor cliques of independent random points

Manfred Weis posed the probability question and clarified the reciprocal interpretation.
https://mathoverflow.net/questions/488583
The original statement, the exponential block lower bound and the suggested interval
argument are due to romechenko in open-math-agents pull request 150345.
https://github.com/lefttosolve2/open-math-agents/pull/150345
The statement is reproduced verbatim in the companion statement file.
Skywardeyes developed this proof and the extensions to both clique interpretations
with OpenAI Codex. The research note gives the mathematical argument and references.

Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/

section
open Set MeasureTheory
open scoped ENNReal
namespace MO488583
noncomputable section

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
variable {u v : ℕ}

/-- The kernel in the factorial-moment formula. Each witness outside the core
must be farther from each member than every other member of the same block. -/
def safeFor (F : Finset (Finset (Fin u))) (x : Fin u → M) : Set M :=
  {z | ∀ C ∈ F, ∀ i ∈ C, ∀ j ∈ C, i≠j → dist (x i) (x j) < dist (x i) z}

def compatible (F : Finset (Finset (Fin u))) (x : Fin u → M) : Prop :=
  ∀ C ∈ F, ∀ i ∈ C, ∀ j ∈ C, i≠j → ∀ l ∉ C, dist (x i) (x j) < dist (x i) (x l)

/-- The blocks are distinguished subsets of the first u labels. -/
def allClosed (F : Finset (Finset (Fin u))) : Set ((Fin u → M) × (Fin v → M)) :=
  {p | ∀ C ∈ F, ∀ i ∈ C, ∀ j ∈ C, i≠j →
      (∀ l ∉ C, dist (p.1 i) (p.1 j) < dist (p.1 i) (p.1 l)) ∧
      (∀ l : Fin v, dist (p.1 i) (p.1 j) < dist (p.1 i) (p.2 l))}

private theorem measurable_forall {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {P : ι → α → Prop} (h : ∀ i, MeasurableSet {x | P i x}) : MeasurableSet {x | ∀ i, P i x} := by
  rw [show {x | ∀ i, P i x} = ⋂ i, {x | P i x} by ext x; simp]
  exact MeasurableSet.iInter h

private theorem measurable_imp {α : Type*} [MeasurableSpace α] {P : α → Prop}
    {c : Prop} (h : c → MeasurableSet {x | P x}) : MeasurableSet {x | c → P x} := by
  by_cases hc : c
  · simpa [hc] using h hc
  · simp [hc]

theorem allClosed_probability (μ : Measure M) [IsProbabilityMeasure μ]
    (F : Finset (Finset (Fin u))) :
    ((Measure.pi (fun _ : Fin u => μ)).prod (Measure.pi (fun _ : Fin v => μ)))
      (allClosed F) =
      ∫⁻ x, (Set.indicator {x : Fin u → M | compatible F x}
        (fun x => (μ (safeFor F x))^v)) x ∂(Measure.pi fun _ : Fin u => μ) := by
  classical
  have hm : MeasurableSet (allClosed (v:=v) (M:=M) F) := by
    unfold allClosed
    apply measurable_forall
    intro C
    apply measurable_imp
    intro _
    apply measurable_forall
    intro i
    apply measurable_imp
    intro _
    apply measurable_forall
    intro j
    apply measurable_imp
    intro _
    apply measurable_imp
    intro _
    apply MeasurableSet.inter
    · apply measurable_forall
      intro l
      apply measurable_imp
      intro _
      exact measurableSet_lt (by fun_prop) (by fun_prop)
    · apply measurable_forall
      intro l
      exact measurableSet_lt (by fun_prop) (by fun_prop)
  rw [Measure.prod_apply hm]
  apply lintegral_congr
  intro x
  by_cases hc : compatible F x
  · have he : Prod.mk x ⁻¹' (allClosed (v:=v) F) = Set.univ.pi (fun _ : Fin v => safeFor F x) := by
      ext y
      change (∀ C∈F, ∀ i∈C, ∀ j∈C, i≠j → _) ↔ ∀ l ∈ (Set.univ : Set (Fin v)), y l ∈ safeFor F x
      constructor
      · intro h l _ C hC i hi j hj hne
        exact (h C hC i hi j hj hne).2 l
      · intro h C hC i hi j hj hne
        exact ⟨hc C hC i hi j hj hne, fun l => h l (Set.mem_univ _) C hC i hi j hj hne⟩
    rw [he,Measure.pi_pi,Set.indicator_of_mem hc]
    simp
  · have he : Prod.mk x ⁻¹' (allClosed (v:=v) F) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y h
      exact hc (fun C hC i hi j hj hne => (h C hC i hi j hj hne).1)
    rw [he, measure_empty,Set.indicator_of_notMem hc]

end
end MO488583
end

section
open Set MeasureTheory
open scoped ENNReal
namespace MO488583
noncomputable section

abbrev RankTable (n : ℕ) := Fin n → Fin n → Fin n → Bool

def rankTable {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M) : RankTable n :=
  fun i j l => decide (dist (x i) (x j) < dist (x i) (x l))

def tableChoice {n : ℕ} (T : RankTable n) (k : ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ (Finset.univ.filter (fun l => l ≠ i ∧ (T i l j = true ∨
    (T i l j = false ∧ T i j l = false ∧ l < j)))).card < k

theorem tableChoice_rankTable {M : Type*} [Dist M] {n : ℕ}
    (x : Fin n → M) (k : ℕ) (i j : Fin n) :
    tableChoice (rankTable x) k i j ↔ OMA.S_mo_488583.chooses x k i j := by
  unfold tableChoice OMA.S_mo_488583.chooses
  suffices he : ∀ l : Fin n, (l ≠ i ∧ ((rankTable x i l j = true) ∨
    (rankTable x i l j = false ∧ rankTable x i j l = false ∧ l < j))) ↔
    (l ≠ i ∧ (dist (x i) (x l) < dist (x i) (x j) ∨
    dist (x i) (x l) = dist (x i) (x j) ∧ l < j)) by
    rw [Finset.filter_congr (fun l _ => he l)]
  intro l
  simp only [rankTable,decide_eq_true_eq,decide_eq_false_iff_not, not_lt]
  constructor <;> rintro ⟨hne,h⟩ <;> refine ⟨hne,?_⟩
  · rcases h with h|⟨h₁,h₂,h₃⟩
    · exact Or.inl h
    · exact Or.inr ⟨le_antisymm h₂ h₁,h₃⟩
  · rcases h with h|⟨h₁,h₂⟩
    · exact Or.inl h
    · exact Or.inr ⟨h₁.ge,h₁.le,h₂⟩

/-- With isolation enabled no edge can cross the block in either direction.
With isolation disabled, every member must choose every other member. -/
def hasBlock {n : ℕ} (isolated : Bool) (k : ℕ) (R : Fin n → Fin n → Prop) : Prop :=
  ∃ S : Finset (Fin n), S.card = k+1 ∧
    if isolated then
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j ∨ R j i) ∧ ∀ i ∈ S, ∀ j ∉ S, ¬(R i j ∨ R j i)
    else ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j

def HasCartel {M : Type*} [Dist M] {n : ℕ} (isolated : Bool) (k : ℕ) (x : Fin n → M) : Prop :=
  hasBlock isolated k (OMA.S_mo_488583.chooses x k)

theorem HasCartel_true {M : Type*} [Dist M] {n : ℕ} (k : ℕ) (x : Fin n → M) :
    HasCartel true k x ↔ OMA.S_mo_488583.HasCliqueComponent x k := by rfl

def accepted {n : ℕ} (isolated : Bool) (k : ℕ) (T : RankTable n) : Prop :=
  hasBlock isolated k (tableChoice T k)

theorem accepts_table_iff {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M) (isolated : Bool) (k : ℕ) :
    accepted isolated k (rankTable x) ↔ HasCartel isolated k x := by
  have he : tableChoice (rankTable x) k = OMA.S_mo_488583.chooses x k := by
    funext i j
    exact propext (tableChoice_rankTable x k i j)
  rw [accepted,he,HasCartel]

theorem hasCartel_stable {n : ℕ} (isolated : Bool) (k : ℕ) (x y : Fin n → ℝ)
    (h : ∀ i j l, j ≠ l → j ≠ i → l ≠ i →
      (|x i-x j| < |x i-x l| ↔ |y i-y j| < |y i-y l|)) :
    HasCartel isolated k x ↔ HasCartel isolated k y := by
  have hR : OMA.S_mo_488583.chooses x k = OMA.S_mo_488583.chooses y k := by
    funext i j
    apply propext
    by_cases e : i=j
    · simp [OMA.S_mo_488583.chooses,e]
    let before (z : Fin n → ℝ) (l : Fin n) : Prop := l ≠ i ∧ (dist (z i) (z l) < dist (z i) (z j) ∨ dist (z i) (z l) = dist (z i) (z j) ∧ l < j)
    classical
    have he : Finset.univ.filter (before x) = Finset.univ.filter (before y) := by
      apply Finset.filter_congr
      intro l _
      by_cases p : l=i
      · simp [before,p]
      by_cases q : l=j
      · simp [before,q]
      have h1 := h i l j q p (Ne.symm e)
      have h2 := h i j l (Ne.symm q) (Ne.symm e) p
      simp only [before,Real.dist_eq]
      grind
    change (i≠j ∧ (Finset.univ.filter (before x)).card < k) ↔ (i≠j ∧ (Finset.univ.filter (before y)).card < k)
    rw [he]
  rw [HasCartel,HasCartel,hR]

section Probability
variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem measurable_rankTable (n : ℕ) : Measurable (rankTable (M:=M) (n:=n)) := by
  classical
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro l
  have hm := measurableSet_lt ((measurable_pi_apply i).dist (measurable_pi_apply j))
    ((measurable_pi_apply i).dist (measurable_pi_apply l) : Measurable (fun x : Fin n → M => dist (x i) (x l)))
  convert ((measurable_const : Measurable (fun _ : Fin n → M => true)).piecewise hm (measurable_const : Measurable (fun _ : Fin n → M => false))) using 1
  funext x
  by_cases q : dist (x i) (x j) < dist (x i) (x l) <;> simp [rankTable,Set.piecewise,q]
  exact Classical.decPred _

theorem measurable_hasCartel (n k : ℕ) (isolated : Bool) :
    MeasurableSet {x : Fin n → M | HasCartel isolated k x} := by
  have he : {x : Fin n → M | HasCartel isolated k x} =
      rankTable ⁻¹' {T : RankTable n | accepted isolated k T} := by
    ext x
    exact (accepts_table_iff x isolated k).symm
  rw [he]
  exact (Set.toFinite _).measurableSet.preimage (measurable_rankTable n)

/-- Single unknown point at index zero. The other m observations are fixed.
A cell records balls centered at old points and distance comparisons centered at the new point. -/
def insertionCell {m : ℕ} (x : Fin m → M) (T : RankTable (m+1)) : Set M :=
  {z : M | ∀ i j l : Fin (m+1), (dist ((Fin.cons z x : Fin (m+1) → M) i) ((Fin.cons z x : Fin (m+1) → M) j) < dist ((Fin.cons z x : Fin (m+1) → M) i) ((Fin.cons z x : Fin (m+1) → M) l)) ↔
    T i j l = true}

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
private theorem cell_eq_fiber {m : ℕ} (x : Fin m → M) (T : RankTable (m+1)) :
    insertionCell x T = (fun z => rankTable (Fin.cons z x)) ⁻¹' {T} := by
  ext z
  change (∀ i j l, _ ↔ T i j l = true) ↔ rankTable (Fin.cons z x) = T
  constructor
  · intro h
    funext i j l
    cases he : T i j l <;> simp_all [rankTable]
  · intro he i j l
    rw [← he]
    simp [rankTable]

open Classical in
/-- Exact probability given an iid law, including atoms and index-tied distances. -/
theorem probability_by_cells (μ : Measure M) [IsProbabilityMeasure μ] (m k : ℕ) (isolated : Bool) :
    (Measure.pi fun _ : Fin (m+1) => μ) {z | HasCartel isolated k z} =
      ∫⁻ x, ∑ T : RankTable (m+1), if accepted isolated k T then μ (insertionCell x T) else 0
        ∂(Measure.pi fun _ : Fin m => μ) := by
  classical
  let E := {z : Fin (m+1) → M | HasCartel isolated k z}
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => M) 0
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0
  have hE : MeasurableSet E := measurable_hasCartel (M:=M) _ k isolated
  have hm : MeasurableSet (e '' E) := e.measurableSet_image.mpr hE
  change (Measure.pi fun _ : Fin (m+1) => μ) E = _
  rw [← e.preimage_image E, he.measure_preimage_equiv, Measure.prod_apply_symm hm]
  apply lintegral_congr
  intro x
  let f := fun z : M => rankTable (Fin.cons z x)
  have mc : Measurable f := by
    apply (measurable_rankTable (m+1)).comp
    apply measurable_pi_lambda
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_id
    · exact measurable_const
  let A : Finset (RankTable (m+1)) := Finset.univ.filter (accepted isolated k)
  have es : (fun z : M => (z,x)) ⁻¹' (e '' E) = ⋃ T ∈ A, f ⁻¹' {T} := by
    ext z
    have hh : e (Fin.cons z x) = (z,x) := by
      apply Prod.ext
      · rfl
      · ext j
        change (Fin.cons z x : Fin (m+1) → M) ((0 : Fin (m+1)).succAbove j) = x j
        simp
    rw [Set.mem_preimage, ←hh, e.injective.mem_set_image]
    simp only [Set.mem_iUnion,Set.mem_preimage,Set.mem_singleton_iff,A,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      exact ⟨f z,(accepts_table_iff (Fin.cons z x) isolated k).2 h,rfl⟩
    · rintro ⟨T,hT,heq⟩
      apply (accepts_table_iff (Fin.cons z x) isolated k).1
      change accepted isolated k (f z)
      rwa [heq]
  rw [es, measure_biUnion_finset]
  · simp [A,Finset.sum_filter,cell_eq_fiber,f]
  · intro T _ U _ h
    exact (Set.disjoint_singleton.mpr h).preimage f
  · intro T _
    exact mc (measurableSet_singleton _)

end Probability
end
end MO488583
end

section
open Finset OMA.S_mo_488583
namespace MO488583
noncomputable section

private theorem inside_choices {M : Type*} [Dist M] {n k : ℕ} (x : Fin n → M)
    {S : Finset (Fin n)} (hs : S.card=k+1) {i j : Fin n} (hi : i∈S)
    (hj : j∈S) (hij : i≠j) (hout : ∀ l ∉ S, ¬ chooses x k i l) : chooses x k i j := by
  classical
  let p (l v : Fin n) : Prop := dist (x i) (x l) < dist (x i) (x v) ∨
    (dist (x i) (x l) = dist (x i) (x v) ∧ l < v)
  let P (v : Fin n) := Finset.univ.filter fun l => l≠i ∧ p l v
  have irrefl (v : Fin n) : ¬p v v := by simp [p]
  have tran {u v w : Fin n} (hu : p u v) (hv : p v w) : p u w := by
    rcases hu with hu|⟨hu,hu'⟩ <;> rcases hv with hv|⟨hv,hv'⟩
    · exact Or.inl (lt_trans hu hv)
    · exact Or.inl (lt_of_lt_of_eq hu hv)
    · exact Or.inl (lt_of_eq_of_lt hu hv)
    · exact Or.inr ⟨hu.trans hv,lt_trans hu' hv'⟩
  have memP (l v : Fin n) : l ∈ P v ↔ l≠i ∧ p l v := by simp [P]
  have strict {u v : Fin n} (hu : u≠i) (hp : p u v) : (P u).card < (P v).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro l hl
      obtain ⟨hne,hb⟩ := (memP l u).mp hl
      exact (memP l v).mpr ⟨hne,tran hb hp⟩
    · intro he
      have h := (memP u v).mpr ⟨hu,hp⟩
      rw [←he] at h
      exact irrefl u ((memP u u).mp h).2
  let Q := (S.erase i).erase j
  have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩
  have hcard : Q.card < k := by
    dsimp [Q]
    rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi,hs]
    have htwo : 1 < S.card := by
      rw [Finset.one_lt_card]
      exact ⟨i,hi,j,hj,hij⟩
    omega
  change i≠j ∧ (P j).card < k
  refine ⟨hij,?_⟩
  by_cases sub : P j ⊆ Q
  · exact lt_of_le_of_lt (Finset.card_le_card sub) hcard
  · have hex : ((P j).filter (fun l => l∉S)).Nonempty := by
      by_contra! hn
      apply sub
      intro l hl
      obtain ⟨hne,hp⟩ := (memP l j).mp hl
      have hs' : l∈S := by
        by_contra h
        have hm : l ∈ (P j).filter (fun l => l∉S) := Finset.mem_filter.mpr ⟨hl,h⟩
        rw [hn] at hm
        exact Finset.notMem_empty _ hm
      exact Finset.mem_erase.mpr ⟨fun e => irrefl j (e ▸ hp),Finset.mem_erase.mpr ⟨hne,hs'⟩⟩
    obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image ((P j).filter (fun l => l∉S))
      (fun l => (P l).card) hex
    obtain ⟨huj,huS⟩ := Finset.mem_filter.mp hu
    obtain ⟨hui,hup⟩ := (memP u j).mp huj
    have hsu : P u ⊆ Q := by
      intro l hl
      obtain ⟨hli,hlp⟩ := (memP l u).mp hl
      have hlj := tran hlp hup
      have hlS : l ∈ S := by
        by_contra h
        exact (strict hli hlp).not_ge (hmin l (Finset.mem_filter.mpr ⟨(memP l j).mpr ⟨hli,hlj⟩,h⟩))
      exact Finset.mem_erase.mpr ⟨fun e => irrefl j (e ▸ hlj),Finset.mem_erase.mpr ⟨hli,hlS⟩⟩
    exact False.elim (hout u huS ⟨Ne.symm hui,lt_of_le_of_lt (Finset.card_le_card hsu) hcard⟩)

theorem component_criterion (M : Type*) [Dist M] (n k : ℕ) (x : Fin n → M) :
    HasCliqueComponent x k ↔ ∃ S : Finset (Fin n), S.card = k + 1 ∧
      (∀ i ∈ S, ∀ j, chooses x k i j ↔ j ∈ S ∧ i ≠ j) ∧
      ∀ j ∉ S, ∀ i ∈ S, ¬ chooses x k j i := by
  constructor
  · rintro ⟨S,hs,_,hc⟩
    refine ⟨S,hs,?_,?_⟩
    · intro i hi j
      constructor
      · intro h
        refine ⟨?_,h.1⟩
        by_contra hh
        exact hc i hi j hh (Or.inl h)
      · rintro ⟨hj,hij⟩
        exact inside_choices x hs hi hj hij fun l hl h => hc i hi l hl (Or.inl h)
    · intro j hj i hi h
      exact hc i hi j hj (Or.inr h)
  · rintro ⟨S,hs,ha,hb⟩
    refine ⟨S,hs,?_,?_⟩
    · intro i hi j hj hij
      exact Or.inl ((ha i hi j).mpr ⟨hj,hij⟩)
    · intro i hi j hj h
      exact h.elim (fun h => hj ((ha i hi j).mp h).1) (hb j hj i hi)

end
end MO488583
end

section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace MO488583

/-- Independent coordinates with Lebesgue probability on the half-open unit interval. -/
def unitLaw : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw, Real.volume_Ico]

def cubeLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => unitLaw)

instance (n : ℕ) : IsProbabilityMeasure (cubeLaw n) := by
  unfold cubeLaw
  infer_instance

def StableEvent {n : ℕ} (E : Set (Fin n → ℝ)) : Prop :=
  ∀ x y, (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
    (dist (x i) (x j) < dist (x i) (x k) ↔ dist (y i) (y j) < dist (y i) (y k))) →
    (x ∈ E ↔ y ∈ E)

def nearTie {n : ℕ} (i j k : Fin n) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x | |dist (x i) (x j) - dist (x i) (x k)| ≤ ε}

theorem measurableSet_nearTie {n : ℕ} (i j k : Fin n) (ε : ℝ) :
    MeasurableSet (nearTie i j k ε) := by
  apply (isClosed_le _ continuous_const).measurableSet
  fun_prop

theorem stable_close {n : ℕ} {E : Set (Fin n → ℝ)} (hE : StableEvent E)
    (x y : Fin n → ℝ) (δ : ℝ) (hxy : ∀ i, dist (x i) (y i) ≤ δ)
    (hg : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → x ∉ nearTie i j k (4*δ)) :
    (x ∈ E ↔ y ∈ E) := by
  apply hE
  intro i j k hij hik hjk
  have h₁ := dist_dist_dist_le (x i) (x j) (y i) (y j)
  have h₂ := dist_dist_dist_le (x i) (x k) (y i) (y k)
  rw [Real.dist_eq, abs_le] at h₁ h₂
  have g := hg i j k hij hik hjk
  change ¬ |dist (x i) (x j) - dist (x i) (x k)| ≤ 4*δ at g
  rw [not_le, lt_abs] at g
  rcases g with g | g <;> constructor <;> intro h <;>
    linarith [h₁.1,h₁.2,h₂.1,h₂.2,hxy i,hxy j,hxy k]

private theorem annulus_measure (a b δ : ℝ) (hδ : 0 ≤ δ) :
    unitLaw {t | |dist a b - dist a t| ≤ δ} ≤ ENNReal.ofReal (4*δ) := by
  have hs : {t | |dist a b - dist a t| ≤ δ} ⊆
      Icc (a-dist a b-δ) (a-dist a b+δ) ∪ Icc (a+dist a b-δ) (a+dist a b+δ) := by
    intro t ht
    change |dist a b - abs (a - t)| ≤ δ at ht
    rw [abs_le] at ht
    by_cases h : t ≤ a
    · left
      rw [abs_of_nonneg (by linarith : 0 ≤ a-t)] at ht
      exact ⟨by linarith [ht.1,ht.2], by linarith [ht.1,ht.2]⟩
    · right
      rw [abs_of_nonpos (by linarith : a-t ≤ 0)] at ht
      exact ⟨by linarith [ht.1,ht.2], by linarith [ht.1,ht.2]⟩
  calc
    _ ≤ volume _ := Measure.restrict_le_self _
    _ ≤ _ := measure_mono hs
    _ ≤ _ := measure_union_le _ _
    _ = _ := by
      rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring

/-- Fixing the first two coordinates leaves at most two intervals in the third. -/
theorem nearTie_measure {n : ℕ} (i j k : Fin n) (hik : i ≠ k) (hjk : j ≠ k)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    cubeLaw n (nearTie i j k δ) ≤ ENNReal.ofReal (4*δ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hik
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hjk
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) k
    let S : Set (ℝ × (Fin m → ℝ)) := {p | |dist (p.2 u) (p.2 v) - dist (p.2 u) p.1| ≤ δ}
    have hs : MeasurableSet S := by
      apply (isClosed_le _ continuous_const).measurableSet
      fun_prop
    have he : MeasurePreserving e (cubeLaw (m+1)) (unitLaw.prod (cubeLaw m)) :=
      measurePreserving_piFinSuccAbove (fun _ => unitLaw) k
    change cubeLaw (m+1) (e ⁻¹' S) ≤ _
    rw [he.measure_preimage hs.nullMeasurableSet, Measure.prod_apply_symm hs]
    calc
      _ ≤ ∫⁻ _ : Fin m → ℝ, ENNReal.ofReal (4*δ) ∂cubeLaw m :=
        lintegral_mono fun z => annulus_measure (z u) (z v) δ hδ
      _ = _ := by simp

def badSet (n : ℕ) (δ : ℝ) : Set (Fin n → ℝ) :=
  ⋃ i : Fin n, ⋃ j : Fin n, ⋃ k : Fin n,
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then nearTie i j k δ else ∅

theorem badSet_measure (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    cubeLaw n (badSet n δ) ≤ n^3 * ENNReal.ofReal (4*δ) := by
  classical
  unfold badSet
  calc
    _ ≤ ∑' i : Fin n, ∑' j : Fin n, ∑' k : Fin n, ENNReal.ofReal (4*δ) := by
      refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_)
      refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_)
      refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => ?_)
      split_ifs with h
      · exact nearTie_measure i j k h.2.1 h.2.2 δ hδ
      · simp
    _ = _ := by simp [pow_succ, mul_assoc]

def cubeBox (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Ico 0 1)

def bin {M : ℕ} (q : Fin M) : Set ℝ := Ico ((q : ℝ)/M) (((q : ℝ)+1)/M)

def gridCell {n M : ℕ} (q : Fin n → Fin M) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun i => bin (q i))

def midpoint {n M : ℕ} (q : Fin n → Fin M) (i : Fin n) : ℝ :=
  ((q i : ℝ) + 1/2)/M

theorem cell_measurable {n M : ℕ} (q : Fin n → Fin M) : MeasurableSet (gridCell q) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)

theorem bin_unit {M : ℕ} (hM : 0 < M) (q : Fin M) : bin q ⊆ Ico 0 1 := by
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := hx
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hq : (q : ℝ)+1 ≤ M := by exact_mod_cast q.isLt
  exact ⟨(by positivity : (0:ℝ) ≤ (q:ℝ)/M).trans hx₁,
    hx₂.trans_le ((div_le_one hm).2 hq)⟩

theorem cell_measure {n M : ℕ} (hM : 0 < M) (q : Fin n → Fin M) :
    (cubeLaw n).real (gridCell q) = (1/(M:ℝ))^n := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hbin (j : Fin M) : unitLaw (bin j) = ENNReal.ofReal (1/(M:ℝ)) := by
    rw [unitLaw, Measure.restrict_apply (show MeasurableSet (bin j) from measurableSet_Ico), inter_eq_left.mpr (bin_unit hM j),
        bin, Real.volume_Ico]
    congr 1
    ring
  simp [Measure.real, cubeLaw, gridCell, Measure.pi_pi, hbin]

private theorem bin_index {M : ℕ} (hM : 0 < M) {q : Fin M} {x : ℝ} (h : x ∈ bin q) :
    ⌊x*(M:ℝ)⌋₊ = (q : ℕ) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  exact Nat.floor_eq_iff (by have := (bin_unit hM q h).1; positivity) |>.2
    ⟨(div_le_iff₀ hm).1 h.1, (lt_div_iff₀ hm).1 h.2⟩

private theorem cell_index {n M : ℕ} (hM : 0 < M) {a b : Fin n → Fin M}
    {x : Fin n → ℝ} (ha : x ∈ gridCell a) (hb : x ∈ gridCell b) : a = b := by
  funext i
  exact Fin.ext ((bin_index hM (ha i trivial)).symm.trans (bin_index hM (hb i trivial)))

theorem exists_cell {n M : ℕ} (hM : 0 < M) {x : Fin n → ℝ} (hx : x ∈ cubeBox n) :
    ∃ q : Fin n → Fin M, x ∈ gridCell q := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hx₀ (i : Fin n) := (hx i trivial).1
  have hx₁ (i : Fin n) := (hx i trivial).2
  let q (i : Fin n) : Fin M := ⟨⌊x i * (M:ℝ)⌋₊,
    (Nat.floor_lt (mul_nonneg (hx₀ i) hm.le)).mpr (by nlinarith [hx₁ i])⟩
  refine ⟨q, fun i _ => ⟨(div_le_iff₀ hm).2 ?_, (lt_div_iff₀ hm).2 ?_⟩⟩
  · exact Nat.floor_le (mul_nonneg (hx₀ i) hm.le)
  · exact Nat.lt_floor_add_one _

theorem cell_close {n M : ℕ} (hM : 0 < M) {q : Fin n → Fin M} {x : Fin n → ℝ}
    (hx : x ∈ gridCell q) (i : Fin n) : dist (x i) (midpoint q i) ≤ 1/(M:ℝ) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have h₁ := (div_le_iff₀ hm).1 (hx i trivial).1
  have h₂ := (lt_div_iff₀ hm).1 (hx i trivial).2
  rw [Real.dist_eq, abs_le, midpoint]
  constructor <;> field_simp <;> nlinarith

def goodGrids {n M : ℕ} (E : Set (Fin n → ℝ)) : Finset (Fin n → Fin M) := by
  classical
  exact Finset.univ.filter (fun q => midpoint q ∈ E)

def gridRegion {n M : ℕ} (E : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ⋃ q ∈ goodGrids (M:=M) E, gridCell q

theorem gridRegion_measure {n M : ℕ} (hM : 0 < M) (E : Set (Fin n → ℝ)) :
    (cubeLaw n).real (gridRegion (M:=M) E) =
      ((goodGrids (M:=M) E).card : ℝ) * (1/(M:ℝ))^n := by
  classical
  unfold gridRegion
  rw [measureReal_biUnion_finset]
  · simp [cell_measure hM]
  · intro a ha b hb hne
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => hne (cell_index hM h₁ h₂)
  · exact fun q _ => cell_measurable q

private theorem cubeBox_ae (n : ℕ) : ∀ᵐ x ∂cubeLaw n, x ∈ cubeBox n := by
  apply (mem_ae_iff_prob_eq_one (MeasurableSet.pi Set.countable_univ
    (fun _ _ => measurableSet_Ico))).2
  simp [cubeLaw, Measure.pi_pi, unitLaw, Measure.restrict_apply,
    measurableSet_Ico, Real.volume_Ico]

private theorem grid_eq_off_bad {n M : ℕ} (hM : 0 < M) {E : Set (Fin n → ℝ)}
    (hE : StableEvent E) {x : Fin n → ℝ} (hx : x ∈ cubeBox n)
    (hg : x ∉ badSet n (4*(1/(M:ℝ)))) :
    (x ∈ E ↔ x ∈ gridRegion (M:=M) E) := by
  classical
  obtain ⟨q, hq⟩ := exists_cell hM hx
  have he := stable_close hE x (midpoint q) (1/(M:ℝ)) (cell_close hM hq) (by
    intro i j k hij hik hjk hb
    apply hg
    simp only [badSet, mem_iUnion]
    exact ⟨i,j,k, by simpa [hij,hik,hjk] using hb⟩)
  rw [he]
  constructor
  · intro h
    exact mem_iUnion₂.mpr ⟨q, by simp [goodGrids,h],hq⟩
  · intro h
    obtain ⟨b,hb,hbx⟩ := mem_iUnion₂.mp h
    have hh := cell_index hM hq hbx
    subst b
    simpa [goodGrids] using hb

private theorem measureReal_le_bad {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (S T B : Set α) (h : ∀ᵐ a ∂μ, a ∈ S → a ∈ T ∨ a ∈ B) :
    μ.real S ≤ μ.real T + μ.real B := by
  refine le_trans ?_ (measureReal_union_le T B)
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- The exact finite midpoint count approximates the independent continuous probability. -/
theorem midpoint_error {n M : ℕ} (hM : 0 < M) {E : Set (Fin n → ℝ)} (hE : StableEvent E) :
    |((goodGrids (M:=M) E).card : ℝ) * (1/(M:ℝ))^n - (cubeLaw n).real E| ≤
      16*(n:ℝ)^3 / (M:ℝ) := by
  let B := badSet n (4*(1/(M:ℝ)))
  let T := gridRegion (M:=M) E
  have compat : ∀ᵐ x ∂cubeLaw n, x ∉ B → (x ∈ E ↔ x ∈ T) :=
    (cubeBox_ae n).mono fun _ hx => grid_eq_off_bad hM hE hx
  have h₁ := measureReal_le_bad (cubeLaw n) E T B (compat.mono fun x hx h => by
    by_cases hb : x ∈ B
    · exact Or.inr hb
    · exact Or.inl ((hx hb).mp h))
  have h₂ := measureReal_le_bad (cubeLaw n) T E B (compat.mono fun x hx h => by
    by_cases hb : x ∈ B
    · exact Or.inr hb
    · exact Or.inl ((hx hb).mpr h))
  have hB := ENNReal.toReal_mono (by finiteness)
    (badSet_measure n (4*(1/(M:ℝ))) (by positivity))
  change (cubeLaw n).real B ≤ _ at hB
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 4*(4*(1/(M:ℝ))))] at hB
  rw [← gridRegion_measure hM, abs_le]
  change -(16*(n:ℝ)^3/(M:ℝ)) ≤ (cubeLaw n).real T - (cubeLaw n).real E ∧
    (cubeLaw n).real T - (cubeLaw n).real E ≤ 16*(n:ℝ)^3/(M:ℝ)
  rw [show (n:ℝ)^3 * (4*(4*(1/(M:ℝ)))) = 16*(n:ℝ)^3/(M:ℝ) by ring] at hB
  constructor <;> linarith

theorem midpoint_limit {n : ℕ} {E : Set (Fin n → ℝ)} (hE : StableEvent E) :
    Tendsto (fun m : ℕ => ((goodGrids (M:=m+1) E).card : ℝ) *
      (1 / ((m : ℝ)+1))^n) atTop (𝓝 ((cubeLaw n).real E)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
    (g := fun m : ℕ => 16*(n:ℝ)^3 * (1/((m:ℝ)+1))) ?_
  · simpa [Real.dist_eq, div_eq_mul_inv] using midpoint_error (Nat.zero_lt_succ m) hE
  · have ht : Tendsto (fun m : ℕ => 16*(n:ℝ)^3 * (1/((m:ℝ)+1))) atTop (𝓝 (16*(n:ℝ)^3*0)) :=
        (tendsto_const_nhds (x:=16*(n:ℝ)^3)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at ht
    exact ht

/-- Grid distance comparisons use integer arithmetic on the bin indices. -/
theorem midpoint_dist_lt_iff {n M : ℕ} (hM : 0 < M) (q : Fin n → Fin M) (i j k : Fin n) :
    dist (midpoint q i) (midpoint q j) < dist (midpoint q i) (midpoint q k) ↔
      |(q i : ℤ) - (q j : ℤ)| < |(q i : ℤ) - (q k : ℤ)| := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have h (u v : Fin n) : dist (midpoint q u) (midpoint q v) =
      ((|(q u : ℤ)-(q v : ℤ)| : ℤ) : ℝ)/(M:ℝ) := by
    push_cast
    rw [Real.dist_eq, midpoint, midpoint, ← sub_div, abs_div, abs_of_pos hm]
    ring_nf
  rw [h, h, div_lt_div_iff_of_pos_right hm]
  exact_mod_cast Iff.rfl

end MO488583
end
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace MO488583
noncomputable section

theorem stable_cartel (n k : ℕ) (isolated : Bool) : StableEvent {x : Fin n → ℝ | HasCartel isolated k x} := by
  intro x y h
  apply hasCartel_stable
  intro i j l hjl hji hli
  simpa [Real.dist_eq] using h i j l (Ne.symm hji) (Ne.symm hli) hjl

theorem cubeLaw_official (n : ℕ) : cubeLaw n = OMA.S_mo_488583.unitSamples n := by
  have he : unitLaw = volume.restrict (Icc (0:ℝ) 1) :=
    Measure.restrict_congr_set Ico_ae_eq_Icc
  simp [cubeLaw,OMA.S_mo_488583.unitSamples,he]

theorem finite_grid_error (n k : ℕ) (isolated : Bool) {m : ℕ} (hm : 0 < m) :
    |((goodGrids (M:=m) {x : Fin n → ℝ | HasCartel isolated k x}).card : ℝ) * (1/(m:ℝ))^n -
      (OMA.S_mo_488583.unitSamples n).real {x | HasCartel isolated k x}| ≤ 16*(n:ℝ)^3/(m:ℝ) := by
  simpa [←cubeLaw_official] using midpoint_error hm (stable_cartel n k isolated)

theorem finite_grid_probability (n k : ℕ) (isolated : Bool) :
    Tendsto (fun m : ℕ => ((goodGrids (M:=m+1) {x : Fin n → ℝ | HasCartel isolated k x}).card : ℝ) *
      (1/((m:ℝ)+1))^n) atTop (𝓝 ((OMA.S_mo_488583.unitSamples n).real {x | HasCartel isolated k x})) := by
  simpa [←cubeLaw_official] using midpoint_limit (stable_cartel n k isolated)

theorem official_probability_grid (n k : ℕ) :
    Tendsto (fun m : ℕ => ((goodGrids (M:=m+1) {x : Fin n → ℝ | HasCartel true k x}).card : ℝ) *
      (1/((m:ℝ)+1))^n) atTop (𝓝 (OMA.S_mo_488583.probability n k)) := by
  exact finite_grid_probability n k true

end
end MO488583
end

section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace MO488583.Gaps
noncomputable section

abbrev unitExp : Measure ℝ := expMeasure 1
local instance : IsProbabilityMeasure unitExp := isProbabilityMeasure_expMeasure zero_lt_one

def span {k : ℕ} (x : Fin k → ℝ) : ℝ := ∑ i, max 0 (x i)

theorem span_nonneg {k : ℕ} (x : Fin k → ℝ) : 0 ≤ span x :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem span_continuous (k : ℕ) : Continuous (@span k) := by
  unfold span
  fun_prop

theorem unit_tail {x : ℝ} (hx : 0 ≤ x) :
    unitExp (Ioi x) = ENNReal.ofReal (Real.exp (-x)) := by
  have h := cdf_expMeasure_eq (r := 1) zero_lt_one x
  rw [if_pos hx, one_mul, cdf_eq_real] at h
  have hreal : unitExp.real (Ioi x) = Real.exp (-x) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, h]
    have h1 : unitExp.real univ = 1 := by simp [measureReal_def]
    rw [h1]
    ring
  rw [← hreal, ofReal_measureReal]

theorem laplace_unit {a : ℝ} (ha : 0 ≤ a) :
    ∫ x, Real.exp (-a * max 0 x) ∂unitExp = (1 + a)⁻¹ := by
  let density := fun x => (exponentialPDFReal 1 x).toNNReal
  have hD : unitExp = volume.withDensity (fun x => (density x : ℝ≥0∞)) := rfl
  rw [hD, integral_withDensity_eq_integral_smul (f := density) (by
    exact (measurable_exponentialPDFReal 1).real_toNNReal)]
  have hfun : (fun x : ℝ => density x • Real.exp (-a * max 0 x)) =
      (Ici 0).indicator (fun x => Real.exp ((-(1+a))*x)) := by
    funext x
    by_cases hx : 0 ≤ x
    · have hmem : x ∈ Ici (0:ℝ) := hx
      rw [indicator_of_mem hmem]
      change ((exponentialPDFReal 1 x).toNNReal : ℝ) * _ = _
      rw [Real.coe_toNNReal _ (exponentialPDFReal_nonneg zero_lt_one x)]
      simp only [exponentialPDFReal, gammaPDFReal, if_pos hx, Real.one_rpow, Real.Gamma_one,
        div_one, sub_self, Real.rpow_zero, mul_one, one_mul, max_eq_right hx, ← Real.exp_add]
      congr 1
      ring
    · simp [density, exponentialPDFReal, gammaPDFReal, hx]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (by linarith)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

theorem laplace_span (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x, Real.exp (-a * span x) ∂(Measure.pi fun _ : Fin k => unitExp)
      = ((1+a)⁻¹)^k := by
  simp_rw [span, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin k) (z : ℝ) => Real.exp (-a * max 0 z))]
  simp only [laplace_unit ha, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Integrate out independent external exponential gaps when the thresholds depend on the
remaining measurable coordinates. -/
theorem barrier_probability {X : Type*} [MeasurableSpace X] (μ : Measure X) (d : ℕ)
    (w : Fin d → X → ℝ) (hm : ∀ j, Measurable (w j)) (hp : ∀ j x, 0 ≤ w j x) :
    (μ.prod (Measure.pi fun _ : Fin d => unitExp)).real
        {p : X × (Fin d → ℝ) | ∀ j, w j p.1 < p.2 j} =
      ∫ x, Real.exp (-(∑ j, w j x)) ∂μ := by
  have hset : MeasurableSet {p : X × (Fin d → ℝ) | ∀ j, w j p.1 < p.2 j} := by
    rw [show {p : X × (Fin d → ℝ) | ∀ j, w j p.1 < p.2 j} =
      ⋂ j, {p : X × (Fin d → ℝ) | w j p.1 < p.2 j} by ext; simp]
    exact MeasurableSet.iInter fun j => measurableSet_lt ((hm j).comp measurable_fst)
      ((measurable_pi_apply _).comp measurable_snd)
  rw [Measure.real, Measure.prod_apply hset]
  have hsec (x : X) :
      Prod.mk x ⁻¹' {p : X × (Fin d → ℝ) | ∀ j, w j p.1 < p.2 j} =
        Set.pi univ (fun j => Ioi (w j x)) := by ext z; simp
  simp_rw [hsec, Measure.pi_pi, unit_tail (hp _ _)]
  simp_rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← Real.exp_sum, Finset.sum_neg_distrib]
  symm
  apply integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  exact (Real.measurable_exp.comp ((Finset.measurable_sum _ fun j _ => hm j).neg)).aestronglyMeasurable

theorem mutual_block_probability (k d : ℕ) :
    ((Measure.pi fun _ : Fin k => unitExp).prod (Measure.pi fun _ : Fin d => unitExp)).real
        {p : (Fin k → ℝ) × (Fin d → ℝ) | ∀ j, span p.1 < p.2 j} =
      (((1:ℝ) + d)⁻¹)^k := by
  rw [barrier_probability _ _ (fun _ => @span k) (fun _ => (span_continuous k).measurable)
    (fun _ => span_nonneg)]
  simpa [neg_mul] using laplace_span k (a := (d : ℝ)) (by positivity)

abbrev spanLaw (k : ℕ) := Measure.pi fun _ : Fin k => unitExp

def shield (k : ℕ) (j : Fin 2) (x : Fin 3 → Fin k → ℝ) : ℝ :=
  max (span (x 0)) (span (x j.succ))

def isolatedProbability (k : ℕ) : ℝ :=
  ((Measure.pi fun _ : Fin 3 => spanLaw k).prod (spanLaw 2)).real
    {p : (Fin 3 → Fin k → ℝ) × (Fin 2 → ℝ) | ∀ j, shield k j p.1 < p.2 j}

theorem isolated_block_probability (k : ℕ) :
    isolatedProbability k = ∫ x, Real.exp (-(max (span (x 0)) (span (x 1)) +
        max (span (x 0)) (span (x 2)))) ∂(Measure.pi fun _ : Fin 3 => spanLaw k) := by
  unfold isolatedProbability
  rw [barrier_probability _ _ (shield k) (fun j =>
    ((span_continuous k).comp (continuous_apply 0) |>.max
      ((span_continuous k).comp (continuous_apply j.succ))).measurable)
    (fun _ x => (span_nonneg (x 0)).trans (le_max_left _ _))]
  simp [Fin.sum_univ_two, shield]

theorem endpoint_isolated_probability (k : ℕ) :
    ((Measure.pi fun _ : Fin 2 => spanLaw k).prod (spanLaw 1)).real
        {p : (Fin 2 → Fin k → ℝ) × (Fin 1 → ℝ) |
          ∀ j, max (span (p.1 0)) (span (p.1 1)) < p.2 j} =
      ∫ x, Real.exp (-max (span (x 0)) (span (x 1)))
        ∂(Measure.pi fun _ : Fin 2 => spanLaw k) := by
  rw [barrier_probability (Measure.pi fun _ : Fin 2 => spanLaw k) 1
    (fun (_ : Fin 1) (x : Fin 2 → Fin k → ℝ) => max (span (x 0)) (span (x 1)))
    (fun _ => ((span_continuous k).comp (continuous_apply 0) |>.max
      ((span_continuous k).comp (continuous_apply 1))).measurable)
    (fun _ x => (span_nonneg (x 0)).trans (le_max_left _ _))]
  simp

theorem isolated_upper (k : ℕ) : isolatedProbability k ≤ ((27:ℝ)/125)^k := by
  let μ := Measure.pi fun _ : Fin 3 => spanLaw k
  let f (x : Fin 3 → Fin k → ℝ) := Real.exp (-(max (span (x 0)) (span (x 1)) +
      max (span (x 0)) (span (x 2))))
  let g (x : Fin 3 → Fin k → ℝ) := ∏ j, Real.exp (-(2/3:ℝ) * span (x j))
  have hfg (x) : f x ≤ g x := by
    simp only [f, g, ← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp, Fin.sum_univ_three]
    have h₁ := le_max_left (span (x 0)) (span (x 1))
    have h₂ := le_max_right (span (x 0)) (span (x 1))
    have h₃ := le_max_left (span (x 0)) (span (x 2))
    have h₄ := le_max_right (span (x 0)) (span (x 2))
    linarith
  have hg (x) : g x ≤ 1 := by
    apply Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le)
    intro j _
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (span_nonneg _)
  have hf0 (x) : 0 ≤ f x := (Real.exp_pos _).le
  have hg0 (x) : 0 ≤ g x := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hfc : Continuous f := by unfold f span; fun_prop
  have hgc : Continuous g := by unfold g span; fun_prop
  have hint {u : (Fin 3 → Fin k → ℝ) → ℝ} (hu : Continuous u) (h0 : ∀ x, 0 ≤ u x)
      (h1 : ∀ x, u x ≤ 1) : Integrable u μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' hu.aestronglyMeasurable
    exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using h1 x
  rw [isolated_block_probability]
  calc
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ :=
      integral_mono (hint hfc hf0 fun x => (hfg x).trans (hg x)) (hint hgc hg0 hg) hfg
    _ = ((27:ℝ)/125)^k := by
      unfold g μ
      rw [integral_fintype_prod_eq_prod (fun (_ : Fin 3) (z : Fin k → ℝ) =>
        Real.exp (-(2/3:ℝ) * span z))]
      simp only [spanLaw, laplace_span _ (show (0:ℝ) ≤ 2/3 by norm_num),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num

end
end MO488583.Gaps
end

section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Pointwise BigOperators

namespace MO488583.Gaps
noncomputable section

local instance : IsProbabilityMeasure unitExp := isProbabilityMeasure_expMeasure zero_lt_one

theorem unit_pos_ae : ∀ᵐ t ∂unitExp, 0 < t := by
  apply (mem_ae_iff_prob_eq_one measurableSet_Ioi).2
  simp [unit_tail (le_refl (0:ℝ))]

theorem unit_moment (n : ℕ) :
    ∫⁻ t, ENNReal.ofReal (t^n) ∂unitExp = n.factorial := by
  change (∫⁻ t, ENNReal.ofReal (t^n) ∂volume.withDensity (gammaPDF 1 1)) = _
  have hg (a r : ℝ) : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ (hg 1 1).aemeasurable
    (g := fun t : ℝ => ENNReal.ofReal (t^n)) (by fun_prop)]
  have hf : ∀ t : ℝ, gammaPDF 1 1 t * ENNReal.ofReal (t^n) =
      (n.factorial : ℝ≥0∞) * gammaPDF (n+1) 1 t := by
    intro t
    by_cases ht : 0 ≤ t
    · simp only [gammaPDF, gammaPDFReal, if_pos ht, Real.one_rpow, Real.Gamma_one,
        div_one, sub_self, Real.rpow_zero, mul_one, one_mul, Real.Gamma_nat_eq_factorial,
        add_sub_cancel_right, Real.rpow_natCast]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      field_simp
    · simp [gammaPDF_of_neg (lt_of_not_ge ht)]
  simp_rw [Pi.mul_apply, hf]
  rw [lintegral_const_mul _ (hg _ _),
    lintegral_gammaPDF_eq_one (by positivity) zero_lt_one, mul_one]

/-- Radial integration over an arbitrary measurable positive-scaling cone. -/
theorem radial_volume {n : ℕ} (i : Fin n) (E : Set (Fin n → ℝ))
    (hm : MeasurableSet E) (hp : ∀ x ∈ E, 0 ≤ x i)
    (hc : ∀ (t : ℝ), 0 < t → ∀ x, (t • x ∈ E ↔ x ∈ E)) :
    ∫⁻ x in E, ENNReal.ofReal (Real.exp (-(x i))) =
      (n.factorial : ℝ≥0∞) * volume (E ∩ {x | x i < 1}) := by
  let B (t : ℝ) := E ∩ {x | x i < t}
  have hom (t : ℝ) (ht : 0 < t) : B t = t • B 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨t⁻¹ • x, ⟨((hc _ (inv_pos.mpr ht)) x).2 hx.1, ?_⟩,
        smul_inv_smul₀ ht.ne' _⟩
      change t⁻¹ * x i < 1
      rw [inv_mul_lt_iff₀ ht, mul_one]
      exact hx.2
    · rintro ⟨y, hy, rfl⟩
      refine ⟨((hc _ ht) y).2 hy.1, ?_⟩
      change t * y i < t
      simpa using (mul_lt_mul_of_pos_left hy.2 ht)
  let W : Set ((Fin n → ℝ) × ℝ) := {z | z.1 i < z.2}
  have hW : MeasurableSet W :=
    measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) measurable_snd
  calc
    _ = ((volume.restrict E).prod unitExp) W := by
      rw [Measure.prod_apply hW]
      apply setLIntegral_congr_fun hm
      intro x hx
      exact (unit_tail (hp _ hx)).symm
    _ = ∫⁻ t, volume (B t) ∂unitExp := by
      rw [Measure.prod_apply_symm hW]
      apply lintegral_congr
      intro t
      change (volume.restrict E) {x | x i < t} = _
      rw [Measure.restrict_apply (measurableSet_lt (measurable_pi_apply _) measurable_const),
        inter_comm]
    _ = ∫⁻ t, ENNReal.ofReal (t^n) * volume (B 1) ∂unitExp := by
      apply lintegral_congr_ae
      filter_upwards [unit_pos_ae] with t ht
      rw [hom t ht, Measure.addHaar_smul_of_nonneg volume ht.le]
      simp
    _ = _ := by
      rw [lintegral_mul_const _ (by fun_prop), unit_moment]

end
end MO488583.Gaps
end

section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Matrix

namespace MO488583.Gaps
noncomputable section

def arrival {n : ℕ} (g : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j ∈ Finset.Iic i, g j

theorem arrival_continuous (n : ℕ) : Continuous (@arrival n) := by
  unfold arrival
  fun_prop

private def prefixMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ≤ i then 1 else 0

private theorem prefix_det (n : ℕ) : (prefixMatrix n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [prefixMatrix]
  · intro i j h
    exact if_neg (not_le_of_gt h)

theorem arrival_preserves (n : ℕ) :
    MeasurePreserving (@arrival n) volume volume := by
  refine ⟨(arrival_continuous n).measurable, ?_⟩
  have he : (@arrival n) = Matrix.toLin' (prefixMatrix n) := by
    funext x i
    change ∑ j ∈ Finset.Iic i, x j = ∑ j, (if j ≤ i then (1:ℝ) else 0) * x j
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr
    ext
    simp
  rw [he, Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [prefix_det]; norm_num)]
  simp [prefix_det]

theorem arrival_succ {m : ℕ} (g : Fin (m+1) → ℝ) (i : Fin m) :
    arrival g i.succ = arrival g i.castSucc + g i.succ := by
  have hs : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  have hn : i.succ ∉ Finset.Iic i.castSucc := by
    simp only [Finset.mem_Iic, Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
  rw [arrival, hs, Finset.sum_insert hn, arrival, add_comm]

theorem arrival_zero {m : ℕ} (g : Fin (m+1) → ℝ) : arrival g 0 = g 0 := by
  simp [arrival, show Finset.Iic (0 : Fin (m+1)) = {0} by ext j; simp]

theorem arrival_last {m : ℕ} (g : Fin (m+1) → ℝ) :
    arrival g (Fin.last m) = ∑ i, g i := by
  simp [arrival, show Finset.Iic (Fin.last m) = Finset.univ by ext i; simp [Fin.le_last]]

theorem arrival_cone_iff {m : ℕ} (g : Fin (m+1) → ℝ) :
    (∀ i, 0 ≤ g i) ↔ Monotone (arrival g) ∧ ∀ i, 0 ≤ arrival g i := by
  constructor
  · intro hg
    refine ⟨fun i j hij => Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hij)
      (fun z _ _ => hg z), fun i => Finset.sum_nonneg fun z _ => hg z⟩
  · rintro ⟨hmono,hpos⟩ i
    refine Fin.cases (by simpa [arrival_zero] using hpos 0) (fun j => ?_) i
    have h := hmono (Fin.castSucc_le_succ j)
    rw [arrival_succ] at h
    linarith

end
end MO488583.Gaps
end

section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace MO488583.Gaps
noncomputable section

private theorem separated {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hm : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ t, f i t ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ x : ℝ × (Fin n → ℝ), f 0 x.1 * ∏ i, f i.succ (x.2 i)
          ∂((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) := by
        rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _)]
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = _ := by
        have htail : Measurable (fun x : Fin n → ℝ => ∏ i, f i.succ (x i)) :=
          Finset.measurable_prod _ (fun j _ => (hm j.succ).comp (measurable_pi_apply j))
        rw [lintegral_prod_mul (hm 0).aemeasurable htail.aemeasurable,
          ih _ (fun i => f i.succ) (fun i => hm _), Fin.prod_univ_succ]

theorem spanLaw_density (n : ℕ) : spanLaw n =
    volume.withDensity (fun x : Fin n → ℝ => ∏ i, gammaPDF 1 1 (x i)) := by
  let : IsProbabilityMeasure unitExp := isProbabilityMeasure_expMeasure zero_lt_one
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ∏ i, gammaPDF 1 1 (x i) ∂(Measure.pi fun _ : Fin n =>
    (volume : Measure ℝ)).restrict (univ.pi s)) = _
  have hpdf : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [Measure.restrict_pi_pi, separated _ (fun _ => gammaPDF 1 1) (fun _ => hpdf)]
  apply Finset.prod_congr rfl
  intro i _
  exact (withDensity_apply (gammaPDF 1 1) (hs i)).symm

theorem density_on_orthant {n : ℕ} (g : Fin n → ℝ) :
    (∏ i, gammaPDF 1 1 (g i)) =
      if ∀ i, 0 ≤ g i then ENNReal.ofReal (Real.exp (-(∑ i, g i))) else 0 := by
  split_ifs with h
  · simp_rw [gammaPDF, gammaPDFReal, if_pos (h _), Real.one_rpow, Real.Gamma_one,
      div_one, sub_self, Real.rpow_zero, mul_one, one_mul, ← Finset.sum_neg_distrib,
      Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  · obtain ⟨i, hi⟩ : ∃ i, g i < 0 := by simpa using h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (gammaPDF_of_neg hi)

end
end MO488583.Gaps
end

section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Pointwise

namespace MO488583.Gaps
noncomputable section

def chamber {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | Monotone x ∧ (∀ i, 0 ≤ x i) ∧ x ∈ P}

theorem measurable_chamber {n : ℕ} {P : Set (Fin n → ℝ)} (hm : MeasurableSet P) :
    MeasurableSet (chamber P) := by
  have hM : MeasurableSet {x : Fin n → ℝ | Monotone x} := by
    have h : {x : Fin n → ℝ | Monotone x} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {x | x i ≤ x j} := by ext; simp [Monotone]
    rw [h]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
      fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  apply hM.inter
  apply MeasurableSet.inter _ hm
  change MeasurableSet {x : Fin n → ℝ | ∀ i, 0 ≤ x i}
  rw [show {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} by ext; simp]
  exact MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_pi_apply _)

/-- Push forward product exponential densities through the unit-determinant cumulative-sum map. -/
theorem arrival_density {m : ℕ} {P : Set (Fin (m+1) → ℝ)} (hm : MeasurableSet P) :
    spanLaw (m+1) (arrival ⁻¹' P) =
      ∫⁻ x in chamber P, ENNReal.ofReal (Real.exp (-(x (Fin.last m)))) := by
  let F (x : Fin (m+1) → ℝ) := ENNReal.ofReal (Real.exp (-(x (Fin.last m))))
  have hE := measurable_chamber hm
  have hpre := hm.preimage (arrival_continuous _).measurable
  rw [spanLaw_density, withDensity_apply _ hpre, ← lintegral_indicator hpre,
    ← lintegral_indicator hE]
  change _ = ∫⁻ x, (chamber P).indicator F x
  rw [← (arrival_preserves _).lintegral_comp ((by fun_prop : Measurable F).indicator hE)]
  apply lintegral_congr
  intro g
  by_cases hp : arrival g ∈ P
  · rw [indicator_of_mem (show g ∈ arrival ⁻¹' P from hp), density_on_orthant]
    split_ifs with hg
    · obtain ⟨h₁,h₂⟩ := (arrival_cone_iff _).1 hg
      rw [indicator_of_mem (show arrival g ∈ chamber P from ⟨h₁,h₂,hp⟩)]
      simp [F, arrival_last]
    · apply Eq.symm
      apply indicator_of_notMem
      exact fun h => hg ((arrival_cone_iff _).2 ⟨h.1,h.2.1⟩)
  · rw [indicator_of_notMem (show g ∉ arrival ⁻¹' P from hp),
      indicator_of_notMem (show arrival g ∉ chamber P from fun h => hp h.2.2)]

/-- Homogeneous events have the order-statistics simplex law without an explicit radial
normalization. The first gap translates all points. -/
theorem arrival_homogeneous {m : ℕ} {P : Set (Fin (m+1) → ℝ)} (hm : MeasurableSet P)
    (hc : ∀ t : ℝ, 0 < t → ∀ x, (t • x ∈ P ↔ x ∈ P)) :
    spanLaw (m+1) (arrival ⁻¹' P) =
      ((m+1).factorial : ℝ≥0∞) * volume (chamber P ∩ {x | x (Fin.last m) < 1}) := by
  rw [arrival_density hm]
  apply radial_volume _ _ (measurable_chamber hm) (fun x hx => hx.2.1 _)
  intro t ht x
  constructor
  · rintro ⟨hM,hN,hP⟩
    refine ⟨fun i j hij => (mul_le_mul_iff_right₀ ht).1 (hM hij), fun i => ?_, (hc t ht x).1 hP⟩
    exact nonneg_of_mul_nonneg_right (hN i) ht
  · rintro ⟨hM,hN,hP⟩
    exact ⟨fun i j hij => mul_le_mul_of_nonneg_left (hM hij) ht.le,
      fun i => mul_nonneg ht.le (hN i), (hc t ht x).2 hP⟩

end
end MO488583.Gaps
end

section
open Set Filter MeasureTheory
open scoped ENNReal Function
noncomputable section
namespace MO488583

theorem unitSamples_eq_cubeLaw (n : ℕ) : OMA.S_mo_488583.unitSamples n = cubeLaw n := by
  unfold OMA.S_mo_488583.unitSamples cubeLaw unitLaw
  rw [Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := 1))]

theorem ae_near_distinct {n : ℕ} :
    ∀ᵐ x ∂cubeLaw n, ∀ i j l : Fin n, i ≠ l → j ≠ l →
      dist (x i) (x j) ≠ dist (x i) (x l) := by
  simp only [ae_all_iff]
  intro i j l hil hjl
  have h := nearTie_measure i j l hil hjl 0 (le_refl _)
  have hn : cubeLaw n (nearTie i j l 0) = 0 := by simpa using h
  filter_upwards [compl_mem_ae_iff.mpr hn] with x hx
  intro he
  apply hx
  simp [nearTie,he]

theorem ae_coords_injective (n : ℕ) : ∀ᵐ x ∂cubeLaw n, Function.Injective x := by
  filter_upwards [ae_near_distinct (n:=n)] with x hx
  intro i j hij
  by_contra h
  exact hx i i j h h (by rw [hij])

private theorem sorted_measurable (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | Monotone x} := by
  change MeasurableSet {x : Fin n → ℝ | ∀ i j : Fin n, i ≤ j → x i ≤ x j}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

private theorem strict_chamber_meas {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Fin n → ℝ | StrictMono (x ∘ σ)} := by
  change MeasurableSet {x : Fin n → ℝ | ∀ i j : Fin n, i < j → x (σ i) < x (σ j)}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

private theorem cube_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ => x ∘ σ) (cubeLaw n) (cubeLaw n) := by
  have h := measurePreserving_piCongrLeft (α:=fun _ : Fin n => ℝ) (fun _ => unitLaw) σ.symm
  convert h using 1
  funext x i
  have eq := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin n => ℝ) σ.symm x (σ i)
  simpa using eq.symm
  all_goals rfl

theorem cubeLaw_sorted_factor {n : ℕ} (P : Set (Fin n → ℝ)) (hm : MeasurableSet P)
    (hperm : ∀ σ : Equiv.Perm (Fin n), ∀ᵐ x ∂cubeLaw n, x ∈ P ↔ x ∘ σ ∈ P) :
    cubeLaw n P = n.factorial * cubeLaw n (P ∩ {x | Monotone x}) := by
  classical
  let A := fun σ : Equiv.Perm (Fin n) => P ∩ {x : Fin n → ℝ | StrictMono (x ∘ σ)}
  let T := P ∩ {x : Fin n → ℝ | StrictMono x}
  have hT : MeasurableSet T := hm.inter (strict_chamber_meas (Equiv.refl _))
  have hcov : P =ᵐ[cubeLaw n] ⋃ σ, A σ := by
    filter_upwards [ae_coords_injective n] with x hx
    apply propext
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨Tuple.sort x, hp,
        (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)⟩
    · intro hp
      obtain ⟨σ,hσ⟩ := mem_iUnion.mp hp
      exact hσ.1
  have hd : Pairwise (Disjoint on A) := by
    intro σ τ hne
    apply disjoint_left.mpr
    intro x hx hy
    have hσ := hx.2
    have hτ := hy.2
    have hi : Function.Injective x := by
      intro i j h
      exact σ.symm.injective (hσ.injective (by simpa [Function.comp_def] using h))
    have e := (Tuple.comp_sort_eq_comp_iff_monotone.mpr hσ.monotone).trans
      (Tuple.comp_sort_eq_comp_iff_monotone.mpr hτ.monotone).symm
    apply hne
    apply Equiv.ext
    intro i
    exact hi (congrFun e i)
  have hmass (σ : Equiv.Perm (Fin n)) : cubeLaw n (A σ) = cubeLaw n T := by
    rw [← (cube_relabel σ).measure_preimage hT.nullMeasurableSet]
    apply measure_congr
    filter_upwards [hperm σ] with x hx
    apply propext
    exact and_congr_left fun _ => hx
  have hweak : cubeLaw n T = cubeLaw n (P ∩ {x | Monotone x}) := by
    apply measure_congr
    filter_upwards [ae_coords_injective n] with x hx
    exact propext (and_congr_right fun _ => ⟨StrictMono.monotone, fun h => h.strictMono_of_injective hx⟩)
  calc
    _ = cubeLaw n (⋃ σ, A σ) := measure_congr hcov
    _ = ∑' σ, cubeLaw n (A σ) := measure_iUnion hd fun σ => hm.inter (strict_chamber_meas σ)
    _ = _ := by simp [hmass,hweak,Fintype.card_perm]

theorem unitSample_eq_factorial_volume_sorted {m : ℕ} (P : Set (Fin (m+1) → ℝ))
    (hm : MeasurableSet P) (hperm : ∀ σ : Equiv.Perm (Fin (m+1)),
      ∀ᵐ x ∂cubeLaw (m+1), x ∈ P ↔ x ∘ σ ∈ P) :
    OMA.S_mo_488583.unitSamples (m+1) P = (m+1).factorial *
      volume ({x | Monotone x ∧ (∀ i, 0 ≤ x i) ∧ x ∈ P} ∩ {x | x (Fin.last m) < 1}) := by
  rw [unitSamples_eq_cubeLaw,cubeLaw_sorted_factor P hm hperm]
  congr 1
  change (Measure.pi fun _ : Fin (m+1) => (volume : Measure ℝ).restrict (Ico 0 1)) _ = _
  rw [← Measure.restrict_pi_pi, Measure.restrict_apply (hm.inter (sorted_measurable _))]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ico]
  constructor
  · rintro ⟨⟨hp,hs⟩,hc⟩
    exact ⟨⟨hs, fun i => (hc i).1, hp⟩,(hc _).2⟩
  · rintro ⟨⟨hs,h0,hp⟩,h1⟩
    exact ⟨⟨hp,hs⟩,fun i => ⟨h0 i,(hs (Fin.le_last i)).trans_lt h1⟩⟩

private theorem chooses_count_distinct {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (i j : Fin n)
    (h : ∀ a b c : Fin n, a ≠ c → b ≠ c → dist (x a) (x b) ≠ dist (x a) (x c)) :
    OMA.S_mo_488583.chooses x k i j ↔ i ≠ j ∧
      (Finset.univ.filter (fun l => l ≠ i ∧ dist (x i) (x l) < dist (x i) (x j))).card < k := by
  classical
  by_cases e : i=j
  · simp [OMA.S_mo_488583.chooses,e]
  unfold OMA.S_mo_488583.chooses
  suffices he : ∀ l : Fin n, l ≠ i ∧ (dist (x i) (x l) < dist (x i) (x j) ∨
      dist (x i) (x l) = dist (x i) (x j) ∧ l < j) ↔ l ≠ i ∧ dist (x i) (x l) < dist (x i) (x j) by
    rw [Finset.filter_congr (fun l _ => he l)]
  intro l
  by_cases e' : l=j
  · simp [e']
  · simp [h i l j e e']

private theorem choices_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (h : ∀ a b c : Fin n, a ≠ c → b ≠ c → dist (x a) (x b) ≠ dist (x a) (x c))
    (k : ℕ) (i j : Fin n) :
    OMA.S_mo_488583.chooses (x ∘ σ) k i j ↔ OMA.S_mo_488583.chooses x k (σ i) (σ j) := by
  classical
  have h' : ∀ a b c : Fin n, a ≠ c → b ≠ c →
      dist ((x ∘ σ) a) ((x ∘ σ) b) ≠ dist ((x ∘ σ) a) ((x ∘ σ) c) :=
    fun a b c hac hbc => h _ _ _ (σ.injective.ne hac) (σ.injective.ne hbc)
  rw [chooses_count_distinct _ _ _ _ h',chooses_count_distinct _ _ _ _ h]
  let S := Finset.univ.filter (fun l => l ≠ i ∧ dist (x (σ i)) (x (σ l)) < dist (x (σ i)) (x (σ j)))
  let T := Finset.univ.filter (fun l => l ≠ σ i ∧ dist (x (σ i)) (x l) < dist (x (σ i)) (x (σ j)))
  have he : S.map σ.toEmbedding = T := by
    ext l
    obtain ⟨l,rfl⟩ := σ.surjective l
    simp [S,T]
  have hc : S.card = T.card := by rw [← he, Finset.card_map]
  change (i ≠ j ∧ S.card < k) ↔ (σ i ≠ σ j ∧ T.card < k)
  simp [hc]

private theorem block_relabel_forward {n k : ℕ} (σ : Equiv.Perm (Fin n)) (iso : Bool)
    (R : Fin n → Fin n → Prop) :
    hasBlock iso k (fun i j => R (σ i) (σ j)) → hasBlock iso k R := by
  classical
  rintro ⟨S,hc,hs⟩
  refine ⟨S.map σ.toEmbedding,by simpa using hc,?_⟩
  cases iso
  · simp only [Bool.false_eq_true, if_false] at hs ⊢
    intro i hi j hj hne
    obtain ⟨i,hsi,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,hsj,rfl⟩ := Finset.mem_map.mp hj
    exact hs _ hsi _ hsj (fun eq => hne (congrArg _ eq))
  · simp only [if_true] at hs ⊢
    constructor
    · intro i hi j hj hne
      obtain ⟨i,hsi,rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨j,hsj,rfl⟩ := Finset.mem_map.mp hj
      exact hs.1 _ hsi _ hsj (fun eq => hne (congrArg _ eq))
    · intro i hi j hj
      obtain ⟨i,hsi,rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨j,rfl⟩ := σ.surjective j
      exact hs.2 _ hsi _ (fun h => hj (Finset.mem_map.mpr ⟨_,h,rfl⟩))

theorem ae_hasCartel_relabel {n : ℕ} (iso : Bool) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ x ∂cubeLaw n, HasCartel iso k x ↔ HasCartel iso k (x ∘ σ) := by
  filter_upwards [ae_near_distinct (n:=n)] with x hx
  have r : OMA.S_mo_488583.chooses (x ∘ σ) k =
      fun i j => OMA.S_mo_488583.chooses x k (σ i) (σ j) := by
    funext i j
    exact propext (choices_relabel σ x hx k i j)
  unfold HasCartel
  rw [r]
  constructor
  · intro hp
    apply block_relabel_forward σ.symm
    simpa using hp
  · exact block_relabel_forward σ iso _

theorem cartel_sorted_volume (m k : ℕ) (iso : Bool) :
    OMA.S_mo_488583.unitSamples (m+1) {x | HasCartel iso k x} = (m+1).factorial *
      volume ({x : Fin (m+1) → ℝ | Monotone x ∧ (∀ i, 0 ≤ x i) ∧ HasCartel iso k x} ∩ {x | x (Fin.last m) < 1}) :=
  unitSample_eq_factorial_volume_sorted _ (measurable_hasCartel _ _ _) (ae_hasCartel_relabel iso k)

end MO488583
end
end

section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Pointwise

namespace MO488583
noncomputable section

theorem cartel_dilate {n : ℕ} (iso : Bool) (k : ℕ) (t : ℝ) (ht : 0 < t) (x : Fin n → ℝ) :
    HasCartel iso k (t • x) ↔ HasCartel iso k x := by
  have he : rankTable (t • x) = rankTable x := by
    funext i j l
    simp only [rankTable, Pi.smul_apply, smul_eq_mul, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos ht, mul_lt_mul_iff_right₀ ht]
  rw [← accepts_table_iff, ← accepts_table_iff, he]

/-- Compute either original nearest-neighbor event for iid interval-uniform points using
unnormalized independent unit exponential increments. -/
theorem uniform_cartel_eq_arrival (m k : ℕ) (iso : Bool) :
    OMA.S_mo_488583.unitSamples (m+1) {x | HasCartel iso k x} =
      Gaps.spanLaw (m+1) {g | HasCartel iso k (Gaps.arrival g)} := by
  rw [cartel_sorted_volume]
  symm
  exact Gaps.arrival_homogeneous (measurable_hasCartel _ _ _) (cartel_dilate iso k)

end
end MO488583
end

section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace MO488583.AtomicExample

private def point (b : Bool) : ℝ := if b then 1 else 0
private def bitsTable (x : Fin 4 → Bool) : RankTable 4 :=
  fun i j l => (x i == x j) && !(x i == x l)

private theorem bitsTable_eq (x : Fin 4 → Bool) :
    bitsTable x = rankTable (fun i => point (x i)) := by
  funext i j l
  cases hi : x i <;> cases hj : x j <;> cases hl : x l <;>
    norm_num [bitsTable,rankTable,point,Real.dist_eq,hi,hj,hl]

private instance (T : RankTable 4) (k : ℕ) (i j : Fin 4) :
    Decidable (tableChoice T k i j) := by unfold tableChoice; infer_instance

private instance (iso : Bool) (k : ℕ) (x : Fin 4 → Bool) :
    Decidable (accepted iso k (bitsTable x)) := by
  unfold accepted hasBlock
  cases iso <;> dsimp <;> infer_instance

private def good (iso : Bool) (k : ℕ) (x : Fin 4 → Bool) : Bool :=
  decide (accepted iso k (bitsTable x))

private theorem good_iff (iso : Bool) (k : ℕ) (x : Fin 4 → Bool) :
    good iso k x = true ↔ HasCartel iso k (fun i => point (x i)) := by
  change decide (accepted iso k (bitsTable x)) = true ↔ _
  rw [decide_eq_true_eq, bitsTable_eq, accepts_table_iff]

private def successful (iso : Bool) (k : ℕ) : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun x => good iso k x)

private theorem count_as_probability (iso : Bool) (k : ℕ) :
    (Measure.pi fun _ : Fin 4 => uniformOn (univ : Set Bool))
        {x | HasCartel iso k (fun i => point (x i))} =
      ((successful iso k).card : ℝ≥0∞) / 16 := by
  have he : {x : Fin 4 → Bool | HasCartel iso k (fun i => point (x i))} = ↑(successful iso k) := by
    ext x
    simp [successful, good_iff]
  rw [he, ← uniformOn_pi, Set.pi_univ, ← Finset.coe_univ, uniformOn_apply_finset]
  simp

/-- With equally likely atoms at zero and one, both tie-resolved probabilities can be
computed by a sixteen-point sample space with the official neighbor rule. -/
theorem fair_bits :
    (Measure.pi fun _ : Fin 4 => uniformOn (univ : Set Bool))
      {x | HasCartel true 1 (fun i => point (x i))} = 3/8 ∧
    (Measure.pi fun _ : Fin 4 => uniformOn (univ : Set Bool))
      {x | HasCartel false 2 (fun i => point (x i))} = 5/8 := by
  simp only [count_as_probability]
  have h1 : (successful true 1).card = 6 := by decide
  have h2 : (successful false 2).card = 10 := by decide
  rw [h1,h2]
  constructor <;> apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;> norm_num

noncomputable def fairLaw : Measure ℝ := (uniformOn (univ : Set Bool)).map point
noncomputable def constantLaw : Measure ℝ :=
  (uniformOn (univ : Set Bool)).map (fun _ : Bool => (0:ℝ))

private theorem real_bits_transport (p : Bool → ℝ) (k : ℕ) (iso : Bool) :
    (Measure.pi fun _ : Fin 4 => (uniformOn (univ : Set Bool)).map p)
      {z | HasCartel iso k z} =
    (Measure.pi fun _ : Fin 4 => uniformOn (univ : Set Bool))
      {x | HasCartel iso k (fun i => p (x i))} := by
  have hp : Measurable p := Measurable.of_discrete
  rw [← Measure.pi_map_pi (μ := fun _ : Fin 4 => uniformOn (univ : Set Bool))
    (f := fun _ => p) (fun _ => hp.aemeasurable)]
  apply Measure.map_apply _ (measurable_hasCartel 4 k iso)
  exact measurable_pi_lambda _ fun i => hp.comp (measurable_pi_apply i)

theorem probability_depends_on_law :
    (Measure.pi fun _ : Fin 4 => fairLaw) {x | HasCartel true 1 x} = 3/8 ∧
    (Measure.pi fun _ : Fin 4 => constantLaw) {x | HasCartel true 1 x} = 0 ∧
    (Measure.pi fun _ : Fin 4 => fairLaw) {x | HasCartel false 2 x} = 5/8 ∧
    (Measure.pi fun _ : Fin 4 => constantLaw) {x | HasCartel false 2 x} = 1 := by
  unfold fairLaw constantLaw
  simp only [real_bits_transport]
  have hn : ¬HasCartel true 1 (fun _ : Fin 4 => (0:ℝ)) := by
    have h : ¬(good true 1 (fun _ => false) = true) := by decide
    simpa [point] using mt (good_iff true 1 (fun _ => false)).2 h
  have hy : HasCartel false 2 (fun _ : Fin 4 => (0:ℝ)) := by
    have h : good false 2 (fun _ => false) = true := by decide
    simpa [point] using (good_iff false 2 (fun _ => false)).1 h
  let : IsProbabilityMeasure (uniformOn (univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  exact ⟨fair_bits.1, by simp only [hn, setOf_false, measure_empty], fair_bits.2,
    by simp only [hy, setOf_true, measure_univ]⟩

end MO488583.AtomicExample
end

section
open Set Filter MeasureTheory Real OMA.S_mo_488583
open scoped Topology
namespace MO488583
noncomputable section

theorem prob_le_one (n k : ℕ) : probability n k ≤ 1 := by
  change (unitSamples n).real {x | HasCliqueComponent x k} ≤ 1
  rw [← cubeLaw_official]
  exact measureReal_le_one

theorem prob_tends_one_from_lower
    (hlower : ∀ n k : ℕ, 0 < k →
      1 - (1 - blockProbability k) ^ (n / (3*(k+1))) ≤ probability n k)
    {k : ℕ} (hk : 0 < k) : Tendsto (fun n => probability n k) atTop (𝓝 1) := by
  have he : 0 < 1-Real.exp (-1) := by rw [sub_pos, Real.exp_lt_one_iff]; norm_num
  have hprob : 0 < blockProbability k := by
    unfold blockProbability
    positivity
  have hbound : blockProbability k ≤ 1 := by
    apply (mul_le_mul (pow_le_one₀ he.le (by linarith [Real.exp_pos (-1)]))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity) : -(2*(k:ℝ))≤0)) (Real.exp_pos _).le zero_le_one).trans
    norm_num
  have hdiv : Tendsto (fun n : ℕ => n/(3*(k+1))) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b*(3*(k+1)))] with n hn
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr hn
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hbound)
    (by linarith : 1-blockProbability k < 1)).comp hdiv
  have hl : Tendsto (fun n : ℕ => 1-(1-blockProbability k)^(n/(3*(k+1)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x:=(1:ℝ))).sub hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => hlower n k hk) (fun n => prob_le_one n k)

end
end MO488583
end

section
open Finset
open OMA.S_mo_488583
namespace MO488583

/-- A shield with at least k witnesses closer than the target rules out the target,
regardless of how equal distances are resolved. -/
theorem refuses_of_shield {n k : ℕ} (x : Fin n → ℝ) (i j : Fin n)
    (S : Finset (Fin n)) (hS : S.card = k+1)
    (hcloser : ∀ u ∈ S, u ≠ i → dist (x i) (x u) < dist (x i) (x j)) :
    ¬ chooses x k i j := by
  classical
  rintro ⟨_,h⟩
  let D := Finset.univ.filter fun l => l ≠ i ∧ (dist (x i) (x l) < dist (x i) (x j) ∨
    dist (x i) (x l) = dist (x i) (x j) ∧ l < j)
  change D.card < k at h
  have hsub : S.erase i ⊆ D := by
    intro u hu
    have ⟨hne,hu'⟩ := Finset.mem_erase.mp hu
    exact Finset.mem_filter.mpr ⟨mem_univ _,hne,Or.inl (hcloser u hu' hne)⟩
  have hs := Finset.card_le_card hsub
  have he := Finset.pred_card_le_card_erase (s:=S) (a:=i)
  omega

theorem chooses_of_strict_block {n k : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n))
    (hS : S.card = k+1) {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hsep : ∀ v ∉ S, dist (x i) (x j) < dist (x i) (x v)) : chooses x k i j := by
  classical
  refine ⟨hij, ?_⟩
  let D := Finset.univ.filter fun l => l ≠ i ∧ (dist (x i) (x l) < dist (x i) (x j) ∨
    dist (x i) (x l) = dist (x i) (x j) ∧ l < j)
  change D.card < k
  have hsub : D ⊆ (S.erase i).erase j := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_erase.mpr ⟨hv'.1,?_⟩⟩
    · rintro rfl
      rcases hv'.2 with h | ⟨_,h⟩ <;> exact lt_irrefl _ h
    · by_contra h
      have hv₂ := hsep v h
      rcases hv'.2 with h' | ⟨h',_⟩ <;> linarith
  have hc := Finset.card_le_card hsub
  have he := Finset.card_erase_add_one hi
  have he' := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩)
  omega

def chunk {n : ℕ} (a k : ℕ) (ha : a+k<n) : Finset (Fin n) :=
  Finset.univ.map ⟨fun t : Fin (k+1) => ⟨a+t.val, by omega⟩,
    by intro t u h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega⟩

@[simp] theorem card_chunk {n a k : ℕ} (ha : a+k<n) : (chunk a k ha).card = k+1 := by
  simp [chunk]

theorem mem_chunk {n a k : ℕ} (ha : a+k<n) (i : Fin n) :
    i ∈ chunk a k ha ↔ a ≤ i.val ∧ i.val ≤ a+k := by
  constructor
  · intro h
    obtain ⟨t,_,e⟩ := Finset.mem_map.mp h
    have he := congrArg Fin.val e
    change a+t.val = i.val at he
    omega
  · rintro ⟨h₁,h₂⟩
    apply Finset.mem_map.mpr
    refine ⟨⟨i.val-a,by omega⟩,mem_univ _, Fin.ext ?_⟩
    change a+(i.val-a)=i.val
    omega

/-- A finite cardinality version of the interior block and its protecting neighbours. -/
theorem component_of_shields {n k : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n))
    (hS : S.card = k+1)
    (hout : ∀ i ∈ S, ∀ j ∈ S, ∀ v ∉ S, dist (x i) (x j) < dist (x i) (x v))
    (hin : ∀ v ∉ S, ∀ i ∈ S, ∃ B : Finset (Fin n), B.card = k+1 ∧
      ∀ u ∈ B, u ≠ v → dist (x v) (x u) < dist (x v) (x i)) :
    HasCliqueComponent x k := by
  refine ⟨S,hS,?_,?_⟩
  · intro i hi j hj hne
    exact Or.inl (chooses_of_strict_block x S hS hi hj hne (hout i hi j hj))
  · intro i hi v hv
    obtain ⟨B,hB,hc⟩ := hin v hv i hi
    exact not_or.mpr ⟨refuses_of_shield x i v S hS (fun u hu _ => hout i hi u hu v hv),
      refuses_of_shield x v i B hB hc⟩

/-- Any left-hand vertex, including one far outside the displayed window, sees
every vertex of the left shield before every vertex of the centre. -/
private theorem left_shield {v u i L U C : ℝ} (hv : v ≤ U) (h₁ : L ≤ u)
    (h₂ : u ≤ U) (hi : C ≤ i) (hgap : U-L < C-U) (_hLU : L ≤ U) :
    dist v u < dist v i := by
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (show v-i ≤ 0 by linarith), abs_lt]
  constructor <;> linarith

private theorem right_shield {v u i L U C : ℝ} (hv : L ≤ v) (h₁ : L ≤ u)
    (h₂ : u ≤ U) (hi : i ≤ C) (hgap : U-L < L-C) (_hLU : L ≤ U) :
    dist v u < dist v i := by
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (show 0 ≤ v-i by linarith), abs_lt]
  constructor <;> linarith

/-- Three groups of k+1 points protected by two wide gaps. The sample may have
arbitrarily many points on either side and labels of tied distances may be arbitrary. -/
theorem three_group_component {n k : ℕ} (x : Fin n → ℝ) (A S B : Finset (Fin n))
    (hA : A.card=k+1) (hS : S.card=k+1) (hB : B.card=k+1)
    (a b c d e f : ℝ) (hab : a ≤ b) (hef : e ≤ f)
    (ha : ∀ i ∈ A, a ≤ x i ∧ x i ≤ b)
    (hc : ∀ i ∈ S, c ≤ x i ∧ x i ≤ d)
    (he : ∀ i ∈ B, e ≤ x i ∧ x i ≤ f)
    (outside : ∀ i ∉ S, x i ≤ b ∨ e ≤ x i)
    (hl : max (b-a) (d-c) < c-b) (hr : max (d-c) (f-e) < e-d) :
    HasCliqueComponent x k := by
  apply component_of_shields x S hS
  · intro i hi j hj v hv
    obtain ⟨hi₁,hi₂⟩ := hc i hi
    obtain ⟨hj₁,hj₂⟩ := hc j hj
    rcases outside v hv with h|h
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (show 0 ≤ x i-x v by
        linarith [(max_lt_iff.mp hl).2]), abs_lt]
      constructor <;> linarith [(max_lt_iff.mp hl).2]
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (show x i-x v ≤ 0 by
        linarith [(max_lt_iff.mp hr).1]), abs_lt]
      constructor <;> linarith [(max_lt_iff.mp hr).1]
  · intro v hv i hi
    rcases outside v hv with h|h
    · exact ⟨A,hA, fun u hu _ => left_shield h (ha u hu).1 (ha u hu).2
        (hc i hi).1 (max_lt_iff.mp hl).1 hab⟩
    · exact ⟨B,hB, fun u hu _ => right_shield h (he u hu).1 (he u hu).2
        (hc i hi).2 (max_lt_iff.mp hr).2 hef⟩

theorem sorted_block {n k a : ℕ} (hz : a+3*k+2<n) (x : Fin n → ℝ) (hx : Monotone x)
    (hl : max (x ⟨a+k,by omega⟩-x ⟨a,by omega⟩)
        (x ⟨a+2*k+1,by omega⟩-x ⟨a+k+1,by omega⟩)
      < x ⟨a+k+1,by omega⟩-x ⟨a+k,by omega⟩)
    (hr : max (x ⟨a+2*k+1,by omega⟩-x ⟨a+k+1,by omega⟩)
        (x ⟨a+3*k+2,hz⟩-x ⟨a+2*k+2,by omega⟩)
      < x ⟨a+2*k+2,by omega⟩-x ⟨a+2*k+1,by omega⟩) : HasCliqueComponent x k := by
  apply three_group_component x (chunk a k (by omega)) (chunk (a+k+1) k (by omega))
    (chunk (a+2*k+2) k (by omega)) (card_chunk _) (card_chunk _) (card_chunk _)
    (x ⟨a,by omega⟩) (x ⟨a+k,by omega⟩) (x ⟨a+k+1,by omega⟩)
    (x ⟨a+2*k+1,by omega⟩) (x ⟨a+2*k+2,by omega⟩) (x ⟨a+3*k+2,hz⟩)
    (hx (by change a≤a+k; omega)) (hx (by change a+2*k+2≤a+3*k+2; omega))
    _ _ _ _ hl hr
  · intro i h
    have h' := (mem_chunk _ i).1 h
    exact ⟨hx (by apply Fin.le_def.mpr; dsimp; omega),hx (by apply Fin.le_def.mpr; dsimp; omega)⟩
  · intro i h
    have h' := (mem_chunk _ i).1 h
    exact ⟨hx (by apply Fin.le_def.mpr; dsimp; omega),hx (by apply Fin.le_def.mpr; dsimp; omega)⟩
  · intro i h
    have h' := (mem_chunk _ i).1 h
    exact ⟨hx (by apply Fin.le_def.mpr; dsimp; omega),hx (by apply Fin.le_def.mpr; dsimp; omega)⟩
  · intro i h
    rw [mem_chunk] at h
    have h' : i.val ≤ a+k ∨ a+2*k+2 ≤ i.val := by omega
    exact h'.imp (fun t => hx (Fin.le_def.mpr t)) (fun t => hx (Fin.le_def.mpr t))

end MO488583
end

section
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
namespace MO488583.BlockLaw

open MO488583.Gaps OMA.S_mo_488583
local instance : IsProbabilityMeasure unitExp := isProbabilityMeasure_expMeasure zero_lt_one
abbrev Slot (k : ℕ) := Fin 3 × Fin (k+1)
abbrev length (k : ℕ) := 3*(k+1)
abbrev groups (n k : ℕ) := n / length k
abbrev insideLaw (k : ℕ) := Measure.pi fun _ : Slot k => unitExp

def slotIndex {n k : ℕ} (b : Fin (groups n k)) (p : Slot k) : Fin n :=
  ⟨b.val * length k + (p.1.val * (k+1) + p.2.val), by
    have hc := Nat.mul_div_le n (length k)
    have hb : (b.val+1)*length k ≤ (n/length k)*length k :=
      Nat.mul_le_mul_right _ b.isLt
    have hp : (p.1.val+1)*(k+1) ≤ 3*(k+1) := Nat.mul_le_mul_right _ p.1.isLt
    have hs := p.2.isLt
    simp only [Nat.add_mul,Nat.one_mul] at hb hp
    rw [Nat.mul_comm (length k)] at hc
    change p.1.val*(k+1)+(k+1) ≤ length k at hp
    omega⟩

lemma index_injective (n k : ℕ) :
    Function.Injective (fun p : (_ : Fin (groups n k)) × Slot k => slotIndex p.1 p.2) := by
  rintro ⟨b,⟨r,s⟩⟩ ⟨b',⟨r',s'⟩⟩ h
  have hv := congrArg Fin.val h
  change b.val * (3*(k+1)) + (r.val*(k+1)+s.val) =
    b'.val * (3*(k+1)) + (r'.val*(k+1)+s'.val) at hv
  have hh : (b.val*3+r.val)*(k+1)+s.val = (b'.val*3+r'.val)*(k+1)+s'.val := by
    simp only [Nat.add_mul,Nat.mul_assoc] at *
    omega
  have hq : b.val*3 + r.val = b'.val*3 + r'.val := by
    apply le_antisymm <;> by_contra! hn
    · have zz := Nat.mul_le_mul_right (k+1) (show b'.val*3+r'.val+1 ≤ b.val*3+r.val by omega)
      rw [Nat.add_mul,Nat.one_mul] at zz
      omega
    · have zz := Nat.mul_le_mul_right (k+1) (show b.val*3+r.val+1 ≤ b'.val*3+r'.val by omega)
      rw [Nat.add_mul,Nat.one_mul] at zz
      omega
  rw [hq] at hh
  have hr : s.val=s'.val := by omega
  have e₁ : b=b' := Fin.ext (by omega)
  have e₂ : r=r' := Fin.ext (by omega)
  have e₃ : s=s' := Fin.ext hr
  subst b'; subst r'; subst s'; rfl

def extract {n k : ℕ} (g : Fin n → ℝ) (b : Fin (groups n k)) (p : Slot k) : ℝ :=
  g (slotIndex b p)

theorem extract_preserving (n k : ℕ) : MeasurePreserving (@extract n k) (spanLaw n)
    (Measure.pi fun _ : Fin (groups n k) => insideLaw k) := by
  let I := Fin (groups n k)
  let U := (b : I) × Slot k
  let X (p : U) (g : Fin n → ℝ) : ℝ := extract g p.1 p.2
  have hInd : iIndepFun (fun i : Fin n => fun g : Fin n → ℝ => g i) (spanLaw n) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hI : iIndepFun X (spanLaw n) := hInd.precomp (index_injective n k)
  have he : MeasurePreserving (fun g p => X p g) (spanLaw n) (Measure.pi fun _ : U => unitExp) := by
    refine ⟨measurable_pi_iff.mpr (fun p => measurable_pi_apply _),?_⟩
    apply (hI.map_fun_eq_pi_map (fun p => (measurable_pi_apply _).aemeasurable)).trans
    congr 1
    funext p
    exact (measurePreserving_eval (fun _ : Fin n => unitExp) (slotIndex p.1 p.2)).map_eq
  let e := MeasurableEquiv.piCurry (fun (_ : I) (_ : Slot k) => ℝ)
  have hc : MeasurePreserving e (Measure.pi fun _ : U => unitExp)
      (Measure.pi fun _ : I => insideLaw k) := by
    refine ⟨e.measurable,?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_piCurry (fun (_ : I) (_ : Slot k) => unitExp))
  exact hc.comp he

def slotSet (k : ℕ) (s : Slot k) : Set ℝ :=
  if s.2 = 0 then (if s.1 = 0 then univ else Ioi (k:ℝ)) else Iic 1

def blockBox (k : ℕ) : Set (Slot k → ℝ) := univ.pi (slotSet k)

lemma slot_measurable (k : ℕ) (s : Slot k) : MeasurableSet (slotSet k s) := by
  unfold slotSet
  split_ifs <;> measurability

lemma block_measurable (k : ℕ) : MeasurableSet (blockBox k) :=
  MeasurableSet.univ_pi (slot_measurable k)

theorem blockBox_measure (k : ℕ) :
    (insideLaw k).real (blockBox k) = blockProbability k := by
  have hsmall : unitExp.real (Iic 1) = 1-Real.exp (-1) := by
    have h := cdf_expMeasure_eq (r:=1) zero_lt_one (1:ℝ)
    simpa [cdf_eq_real] using h
  have hlarge : unitExp.real (Ioi (k:ℝ)) = Real.exp (-(k:ℝ)) := by
    simp [Measure.real,unit_tail (Nat.cast_nonneg k), Real.exp_nonneg]
  have hreal : (insideLaw k).real (blockBox k) = ∏ s : Slot k, unitExp.real (slotSet k s) := by
    simp [Measure.real, blockBox, Measure.pi_pi, ENNReal.toReal_prod]
  rw [hreal, Fintype.prod_prod_type]
  have row (r : Fin 3) : (∏ s : Fin (k+1), unitExp.real (slotSet k (r,s))) =
      (if r=0 then 1 else Real.exp (-(k:ℝ))) * (1-Real.exp (-1))^k := by
    rw [Fin.prod_univ_succ]
    split_ifs with h <;> simp [slotSet, h, hsmall, hlarge]
  simp_rw [row]
  rw [Fin.prod_univ_three, blockProbability, mul_comm 3 k, pow_mul]
  simp [show -(2*(k:ℝ)) = -(k:ℝ) + -(k:ℝ) by ring, Real.exp_add]
  ring

def someBlock {n k : ℕ} : Set (Fin n → ℝ) :=
  {g | ∃ b : Fin (groups n k), extract g b ∈ blockBox k}

theorem someBlock_measure (n k : ℕ) :
    (spanLaw n).real (someBlock (n:=n) (k:=k)) =
      1 - (1-blockProbability k)^(groups n k) := by
  let Y := Fin (groups n k) → Slot k → ℝ
  let F : Set Y := Set.univ.pi fun _ => (blockBox k)ᶜ
  have hF : MeasurableSet F := MeasurableSet.univ_pi fun _ => (block_measurable k).compl
  have hset : someBlock (n:=n) (k:=k) = ((@extract n k) ⁻¹' F)ᶜ := by
    ext g
    simp [someBlock,F]
  have hpre : MeasurableSet ((@extract n k) ⁻¹' F) :=
    hF.preimage (extract_preserving n k).measurable
  have hp := (extract_preserving n k).measure_preimage hF.nullMeasurableSet
  have hc : (insideLaw k).real ((blockBox k)ᶜ) = 1 - blockProbability k := by
    rw [measureReal_compl (block_measurable k), blockBox_measure, probReal_univ]
  rw [hset, measureReal_compl hpre, probReal_univ, Measure.real, hp]
  change 1 - (Measure.pi (fun _ : Fin (groups n k) => insideLaw k) F).toReal = _
  change ((insideLaw k) ((blockBox k)ᶜ)).toReal = _ at hc
  simp [F, Measure.pi_pi,hc]

end MO488583.BlockLaw
end
end

section
open Finset Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section
namespace MO488583.BlockLaw
open MO488583.Gaps OMA.S_mo_488583
local instance : IsProbabilityMeasure unitExp := isProbabilityMeasure_expMeasure zero_lt_one

private theorem arrival_diff {n : ℕ} (g : Fin n → ℝ) {u v : Fin n} (huv : u≤v) :
    arrival g v - arrival g u = ∑ j ∈ Finset.Ioc u v, g j := by
  rw [arrival,arrival, ← Finset.sum_sdiff_eq_sub (Finset.Iic_subset_Iic.mpr huv)]
  congr 1
  ext j
  simp [not_le, and_comm]

private theorem arrival_gap {n : ℕ} (g : Fin n → ℝ) {u v : Fin n} (h : u.val+1=v.val) :
    arrival g v - arrival g u = g v := by
  rw [arrival_diff g (Fin.le_def.mpr (by omega))]
  have he : Finset.Ioc u v = {v} := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_singleton, Fin.lt_def, Fin.le_def, Fin.ext_iff]
    omega
  simp [he]

private theorem row_width {n k : ℕ} (g : Fin n → ℝ) (b : Fin (groups n k))
    (h : extract g b ∈ blockBox k) (r : Fin 3) :
    arrival g (slotIndex b (r,Fin.last k)) - arrival g (slotIndex b (r,0)) ≤ k := by
  let u := slotIndex b (r,0)
  let v := slotIndex b (r,Fin.last k)
  have hbase : u.val = b.val*length k + r.val*(k+1) := by simp [u,slotIndex]
  have hlast : v.val = u.val+k := by simp [v,slotIndex,hbase,Nat.add_assoc]
  have huv : u ≤ v := Fin.le_def.mpr (by omega)
  change arrival g v - arrival g u ≤ (k:ℝ)
  rw [arrival_diff g huv]
  calc
    _ ≤ ∑ _ ∈ Finset.Ioc u v, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have ⟨hl,hh⟩ := Finset.mem_Ioc.mp hi
      have hl' := Fin.lt_def.mp hl
      have hh' := Fin.le_def.mp hh
      let s : Fin (k+1) := ⟨i.val-u.val,by omega⟩
      have hs : s ≠ 0 := by
        intro hz
        have hv := congrArg Fin.val hz
        change i.val-u.val=0 at hv
        omega
      have he : slotIndex b (r,s) = i := by
        apply Fin.ext
        change b.val*length k + (r.val*(k+1)+(i.val-u.val)) = i.val
        omega
      have hg := h (r,s) trivial
      simpa [slotSet,hs,extract,he] using hg
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one,Fin.card_Ioc]
      exact_mod_cast (show v.val-u.val=k by omega)

theorem block_implies_component {n k : ℕ} (g : Fin n → ℝ) (hpos : ∀ i, 0 ≤ g i)
    (b : Fin (groups n k)) (hb : extract g b ∈ blockBox k) :
    HasCliqueComponent (arrival g) k := by
  let a := b.val*length k
  have hslot (r : Fin 3) (s : Fin (k+1)) :
      (slotIndex b (r,s)).val = a + r.val*(k+1)+s.val := by
    dsimp [slotIndex,a]
    omega
  have hz := (slotIndex b ((2:Fin 3),Fin.last k)).isLt
  rw [hslot] at hz
  simp only [Fin.val_last] at hz
  have hz' : a+3*k+2<n := by change a+2*(k+1)+k<n at hz; omega
  have hmono : Monotone (arrival g) := fun i j hij =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hij) (fun z _ _ => hpos z)
  have slotEq (r : Fin 3) (s : Fin (k+1)) (v : ℕ) (ht : v<n)
      (hv : a+r.val*(k+1)+s.val=v) : slotIndex b (r,s) = ⟨v,ht⟩ :=
    Fin.ext ((hslot r s).trans hv)
  have h₀ := row_width g b hb 0
  have h₁ := row_width g b hb 1
  have h₂ := row_width g b hb 2
  have ht₁ : (k:ℝ) < g (slotIndex b (1,0)) := by
    simpa [slotSet,extract] using hb ((1:Fin 3),(0:Fin (k+1))) trivial
  have ht₂ : (k:ℝ) < g (slotIndex b (2,0)) := by
    simpa [slotSet,extract] using hb ((2:Fin 3),(0:Fin (k+1))) trivial
  have gap₁ := arrival_gap g (u:=slotIndex b (0,Fin.last k)) (v:=slotIndex b (1,0)) (by
    simp [slotIndex]; ring)
  have gap₂ := arrival_gap g (u:=slotIndex b (1,Fin.last k)) (v:=slotIndex b (2,0)) (by
    simp [slotIndex]; ring)
  have p₀ := slotEq (0:Fin 3) 0 a (by omega) (by simp)
  have p₁ := slotEq (0:Fin 3) (Fin.last k) (a+k) (by omega) (by simp)
  have p₂ := slotEq (1:Fin 3) 0 (a+k+1) (by omega) (by simp; omega)
  have p₃ := slotEq (1:Fin 3) (Fin.last k) (a+2*k+1) (by omega) (by simp; omega)
  have p₄ := slotEq (2:Fin 3) 0 (a+2*k+2) (by omega) (by simp; omega)
  have p₅ := slotEq (2:Fin 3) (Fin.last k) (a+3*k+2) hz' (by simp; omega)
  apply MO488583.sorted_block hz' (arrival g) hmono
  · rw [← p₁,← p₀,← p₃,← p₂,gap₁]
    exact max_lt_iff.mpr ⟨h₀.trans_lt ht₁,h₁.trans_lt ht₁⟩
  · rw [← p₃,← p₂,← p₅,← p₄,gap₂]
    exact max_lt_iff.mpr ⟨h₁.trans_lt ht₂,h₂.trans_lt ht₂⟩

theorem arrival_lower (n k : ℕ) :
    1-(1-blockProbability k)^(n/(3*(k+1))) ≤
      (spanLaw n).real {g | HasCliqueComponent (arrival g) k} := by
  rw [← someBlock_measure]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have hpositive : ∀ᵐ g ∂spanLaw n, ∀ i, 0 < g i := by
    have hp : Set.univ.pi (fun _ : Fin n => Set.Ioi (0:ℝ)) ∈ ae (spanLaw n) := by
      apply (mem_ae_iff_prob_eq_one (MeasurableSet.univ_pi (fun _ : Fin n => measurableSet_Ioi))).2
      simp [spanLaw,Measure.pi_pi,unit_tail le_rfl]
    have hh : ∀ᵐ g ∂spanLaw n, g ∈ Set.univ.pi (fun _ : Fin n => Set.Ioi (0:ℝ)) := hp
    exact hh.mono fun _ hg i => hg i trivial
  exact hpositive.mono fun g hg h => by
    obtain ⟨b,hb⟩ := h
    exact block_implies_component g (fun i => (hg i).le) b hb

end MO488583.BlockLaw
end
end

section
open Set Filter MeasureTheory OMA.S_mo_488583
open scoped Topology
namespace MO488583

theorem finite_isolated_lower (n k : ℕ) (hk : 0 < k) :
    1 - (1 - blockProbability k) ^ (n / (3 * (k+1))) ≤ probability n k := by
  cases n with
  | zero =>
    simp only [Nat.zero_div, pow_zero, sub_self]
    exact ENNReal.toReal_nonneg
  | succ m =>
    have he := congrArg ENNReal.toReal (uniform_cartel_eq_arrival m k true)
    have hb := BlockLaw.arrival_lower (m+1) k
    change _ ≤ (unitSamples (m+1) {x | HasCartel true k x}).toReal
    rw [he]
    exact hb

end MO488583

theorem OMA.solution : type_of% @OMA.S_mo_488583.main :=
  ⟨MO488583.component_criterion,MO488583.finite_isolated_lower,
    fun _ hk => MO488583.prob_tends_one_from_lower MO488583.finite_isolated_lower hk⟩
end

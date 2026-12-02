import OMAStatements.S_mo_194345
import Mathlib

/-!
# Computing the joint induced-triple census of labelled simple graphs

Question: Brendan McKay, https://mathoverflow.net/questions/194345 .
Original complement-symmetry statement: @zarnab222-dev.
Counting recurrence and formal proof: Skywardeyes with OpenAI Codex.

The multivariate coefficient theorem treats all four induced triple types.
The bivariate coefficient theorem recovers McKay's `count` from the original statement.
Two-sided relabelling and a finite bound on the encodings justify reusing recurrence states.
The final `OMA.solution` proves McKay's previously observed complement identity.

Background: Harvey and Wood, https://arxiv.org/abs/1210.8205 ;
Flener et al., https://doi.org/10.1007/3-540-46135-3_31 .
-/

section
namespace Census194

abbrev Row (m : ℕ) := Fin m → Bool

def tail {s : ℕ} (b : Row (s + 1)) : Row s := fun j => b j.succ

def tripleIndex (a b c : Bool) : Fin 4 :=
  ⟨a.toNat + b.toNat + c.toNat, by cases a <;> cases b <;> cases c <;> decide⟩

variable {R : Type*} [CommSemiring R]

def edgeWeight {s : ℕ} (x : R) (q : Row s) : R :=
  ∏ j, if q j then x else 1

def rowWeight {s : ℕ} (y : Fin 4 → R) (q : Row s) (b : Row (s + 1)) : R :=
  ∏ j, y (tripleIndex (b 0) (b j.succ) (q j))

noncomputable def ordered (x : R) (y : Fin 4 → R) : (m : ℕ) → List (Row m) → R
  | 0, _ => 1
  | s + 1, old => ∑ q : Row s, edgeWeight x q * (old.map (rowWeight y q)).prod *
      ordered x y s (q :: old.map tail)

noncomputable def census (x : R) (y : Fin 4 → R) : (m : ℕ) → Multiset (Row m) → R
  | 0, _ => 1
  | s + 1, old => ∑ q : Row s, edgeWeight x q * (old.map (rowWeight y q)).prod *
      census x y s (q ::ₘ old.map tail)

theorem ordered_eq_census (x : R) (y : Fin 4 → R) (m : ℕ) (old : List (Row m)) :
    ordered x y m old = census x y m (old : Multiset (Row m)) := by
  induction m with
  | zero => rfl
  | succ s ih =>
    simp only [ordered, census, Multiset.map_coe, Multiset.prod_coe]
    apply Finset.sum_congr rfl
    intro q _
    rw [ih]
    rfl

end Census194
end

section
namespace Census194

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev Triple (n : ℕ) := {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}
abbrev Adj (n : ℕ) := Edge n → Bool

def edgeFirst {n : ℕ} (j : Fin n) : Edge (n+1) := ⟨(0,j.succ),j.succ_pos⟩
def edgeLift {n : ℕ} (e : Edge n) : Edge (n+1) :=
  ⟨(e.1.1.succ,e.1.2.succ),Fin.succ_lt_succ_iff.mpr e.2⟩
def tripleFirst {n : ℕ} (e : Edge n) : Triple (n+1) :=
  ⟨(0,e.1.1.succ,e.1.2.succ),e.1.1.succ_pos,Fin.succ_lt_succ_iff.mpr e.2⟩
def tripleLift {n : ℕ} (t : Triple n) : Triple (n+1) :=
  ⟨(t.1.1.succ,t.1.2.1.succ,t.1.2.2.succ),
    Fin.succ_lt_succ_iff.mpr t.2.1,Fin.succ_lt_succ_iff.mpr t.2.2⟩

def edgeSplitFn {n : ℕ} : Fin n ⊕ Edge n → Edge (n+1) := Sum.elim edgeFirst edgeLift
def tripleSplitFn {n : ℕ} : Edge n ⊕ Triple n → Triple (n+1) := Sum.elim tripleFirst tripleLift

theorem edgeSplit_bijective (n : ℕ) : Function.Bijective (@edgeSplitFn n) := by
  constructor
  · intro a b h
    rcases a with i | ⟨⟨i,j⟩,hij⟩ <;> rcases b with k | ⟨⟨k,l⟩,hkl⟩ <;>
      simpa [edgeSplitFn,edgeFirst,edgeLift,Prod.ext_iff, Ne.symm (Fin.succ_ne_zero _)] using h
  · rintro ⟨⟨i,j⟩,hij⟩
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => exact ⟨.inl j,rfl⟩
      | succ i => exact ⟨.inr ⟨(i,j),Fin.succ_lt_succ_iff.mp hij⟩,rfl⟩

theorem tripleSplit_bijective (n : ℕ) : Function.Bijective (@tripleSplitFn n) := by
  constructor
  · intro a b h
    rcases a with ⟨⟨i,j⟩,hij⟩ | ⟨⟨i,j,k⟩,hijk⟩ <;>
      rcases b with ⟨⟨u,v⟩,huv⟩ | ⟨⟨u,v,w⟩,huvw⟩ <;>
      simpa [tripleSplitFn,tripleFirst,tripleLift,Prod.ext_iff, Ne.symm (Fin.succ_ne_zero _)] using h
  · rintro ⟨⟨i,j,k⟩,hij,hjk⟩
    cases k using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hjk).elim
    | succ k =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => exact ⟨.inl ⟨(j,k),Fin.succ_lt_succ_iff.mp hjk⟩,rfl⟩
        | succ i =>
          exact ⟨.inr ⟨(i,j,k),Fin.succ_lt_succ_iff.mp hij,
            Fin.succ_lt_succ_iff.mp hjk⟩,rfl⟩

noncomputable def edgeSplit (n : ℕ) := Equiv.ofBijective _ (edgeSplit_bijective n)
noncomputable def tripleSplit (n : ℕ) := Equiv.ofBijective _ (tripleSplit_bijective n)

theorem prod_edges {M : Type*} [CommMonoid M] {n : ℕ} (g : Edge (n+1) → M) :
    ∏ e, g e = (∏ j, g (edgeFirst j)) * ∏ e, g (edgeLift e) := by
  rw [← (edgeSplit n).prod_comp g, Fintype.prod_sum_type]
  rfl

theorem prod_triples {M : Type*} [CommMonoid M] {n : ℕ} (g : Triple (n+1) → M) :
    ∏ t, g t = (∏ e, g (tripleFirst e)) * ∏ t, g (tripleLift t) := by
  rw [← (tripleSplit n).prod_comp g, Fintype.prod_sum_type]
  rfl

end Census194
end

section
namespace Census194

def headRow {n : ℕ} (A : Adj (n+1)) : Row n := fun j => A (edgeFirst j)
def inducedTail {n : ℕ} (A : Adj (n+1)) : Adj n := fun e => A (edgeLift e)

/-- The decisions in one row and the undecided induced graph are independent. -/
noncomputable def adjSplit (n : ℕ) : Adj (n+1) ≃ Row n × Adj n where
  toFun A := (headRow A,inducedTail A)
  invFun b := fun e => Sum.elim b.1 b.2 ((edgeSplit n).symm e)
  left_inv A := by
    funext e
    obtain ⟨u,rfl⟩ := (edgeSplit n).surjective e
    change Sum.elim (headRow A) (inducedTail A) ((edgeSplit n).symm ((edgeSplit n) u)) = _
    rw [Equiv.symm_apply_apply]
    cases u <;> rfl
  right_inv b := by
    apply Prod.ext <;> funext j
    · change Sum.elim b.1 b.2 ((edgeSplit n).symm (edgeSplit n (.inl j))) = _
      rw [Equiv.symm_apply_apply]; rfl
    · change Sum.elim b.1 b.2 ((edgeSplit n).symm (edgeSplit n (.inr j))) = _
      rw [Equiv.symm_apply_apply]; rfl

def shortLeft {n : ℕ} (t : Triple n) : Edge n := ⟨(t.1.1,t.1.2.1),t.2.1⟩
def longEdge {n : ℕ} (t : Triple n) : Edge n := ⟨(t.1.1,t.1.2.2),lt_trans t.2.1 t.2.2⟩
def shortRight {n : ℕ} (t : Triple n) : Edge n := ⟨(t.1.2.1,t.1.2.2),t.2.2⟩
def inducedIndex {n : ℕ} (A : Adj n) (t : Triple n) : Fin 4 :=
  tripleIndex (A (shortLeft t)) (A (longEdge t)) (A (shortRight t))

variable {R : Type*} [CommSemiring R]

/-- Ordinary product indexed by all distinct increasing pairs and triples of vertex labels. -/
def graphWeight {n : ℕ} (x : R) (y : Fin 4 → R) (A : Adj n) : R :=
  (∏ e, if A e then x else 1) * ∏ t, y (inducedIndex A t)

def boundaryWeight {n : ℕ} (y : Fin 4 → R) (A : Adj n) (b : Row n) : R :=
  ∏ e : Edge n, y (tripleIndex (b e.1.1) (b e.1.2) (A e))

def remainingWeight {n : ℕ} (x : R) (y : Fin 4 → R) (A : Adj n)
    (old : List (Row n)) : R :=
  graphWeight x y A * (old.map (boundaryWeight y A)).prod

theorem graphWeight_succ {n : ℕ} (x : R) (y : Fin 4 → R) (A : Adj (n+1)) :
    graphWeight x y A = edgeWeight x (headRow A) *
      boundaryWeight y (inducedTail A) (headRow A) * graphWeight x y (inducedTail A) := by
  unfold graphWeight
  rw [prod_edges, prod_triples]
  unfold edgeWeight boundaryWeight inducedIndex
  ac_rfl

theorem boundaryWeight_succ {n : ℕ} (y : Fin 4 → R) (A : Adj (n+1)) (b : Row (n+1)) :
    boundaryWeight y A b = rowWeight y (headRow A) b *
      boundaryWeight y (inducedTail A) (tail b) := by
  unfold boundaryWeight
  rw [prod_edges]
  rfl

theorem oldWeight_succ {n : ℕ} (y : Fin 4 → R) (A : Adj (n+1)) (old : List (Row (n+1))) :
    (old.map (boundaryWeight y A)).prod = (old.map (rowWeight y (headRow A))).prod *
      ((old.map tail).map (boundaryWeight y (inducedTail A))).prod := by
  induction old with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, boundaryWeight_succ, ih]
    ac_rfl

theorem remainingWeight_succ {n : ℕ} (x : R) (y : Fin 4 → R)
    (A : Adj (n+1)) (old : List (Row (n+1))) :
    remainingWeight x y A old = edgeWeight x (headRow A) *
      (old.map (rowWeight y (headRow A))).prod *
      remainingWeight x y (inducedTail A) (headRow A :: old.map tail) := by
  simp only [remainingWeight, graphWeight_succ, oldWeight_succ, List.map_cons, List.prod_cons]
  ac_rfl

theorem ordered_eq_sum (x : R) (y : Fin 4 → R) (n : ℕ) (old : List (Row n)) :
    ordered x y n old = ∑ A : Adj n, remainingWeight x y A old := by
  induction n with
  | zero =>
    simp [ordered, remainingWeight, graphWeight]
    induction old with
    | nil => rfl
    | cons b l ih => simpa [boundaryWeight] using ih
  | succ n ih =>
    simp only [ordered, remainingWeight_succ, ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    exact ((adjSplit n).sum_comp _).symm

theorem census_eq_graph_sum (x : R) (y : Fin 4 → R) (n : ℕ) :
    census x y n 0 = ∑ A : Adj n, graphWeight x y A := by
  calc
    census x y n 0 = ordered x y n [] := (ordered_eq_census x y n []).symm
    _ = _ := by simpa [remainingWeight] using ordered_eq_sum x y n []

end Census194
end

section
namespace Census194

abbrev VertexSet (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

def edgeSet {n : ℕ} (e : Edge n) : Finset (Fin n) := {e.1.1, e.1.2}
def tripleSet {n : ℕ} (t : Triple n) : Finset (Fin n) := {t.1.1, t.1.2.1, t.1.2.2}

private theorem pair_key_unique {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (h : ({a,b} : Finset _) = {c,d}) : a = c ∧ b = d := by
  have h' := Finset.ext_iff.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h'
  have ha := h' a
  have hb := h' b
  have hc := h' c
  have hd := h' d
  grind

private theorem triple_key_unique {n : ℕ} {a b c d e f : Fin n}
    (hab : a < b) (hbc : b < c) (hde : d < e) (hef : e < f)
    (h : ({a,b,c} : Finset _) = {d,e,f}) : a = d ∧ b = e ∧ c = f := by
  have h' := Finset.ext_iff.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h'
  have ha := h' a
  have hb := h' b
  have hc := h' c
  have hd := h' d
  have he := h' e
  have hf := h' f
  grind

def edgeAsSet {n : ℕ} (e : Edge n) : VertexSet n 2 :=
  ⟨edgeSet e, by simp [edgeSet, ne_of_lt e.2]⟩

def tripleAsSet {n : ℕ} (t : Triple n) : VertexSet n 3 :=
  ⟨tripleSet t, by simp [tripleSet, ne_of_lt t.2.1, ne_of_lt t.2.2,
    ne_of_lt (lt_trans t.2.1 t.2.2)]⟩

noncomputable def edgeSetEquiv (n : ℕ) : Edge n ≃ VertexSet n 2 :=
  Equiv.ofBijective edgeAsSet (by
    constructor
    · rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ h
      rcases pair_key_unique hab hcd (congrArg Subtype.val h) with ⟨rfl,rfl⟩
      rfl
    · rintro ⟨s,hs⟩
      let f := s.orderEmbOfFin hs
      refine ⟨⟨(f 0, f 1), f.strictMono (by decide)⟩, Subtype.ext ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [edgeAsSet, edgeSet, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> apply Finset.orderEmbOfFin_mem
      · simp [edgeAsSet, edgeSet, hs, ne_of_lt (f.strictMono (show (0 : Fin 2) < 1 by decide))])

noncomputable def tripleSetEquiv (n : ℕ) : Triple n ≃ VertexSet n 3 :=
  Equiv.ofBijective tripleAsSet (by
    constructor
    · rintro ⟨⟨a,b,c⟩,hab,hbc⟩ ⟨⟨d,e,f⟩,hde,hef⟩ h
      rcases triple_key_unique hab hbc hde hef (congrArg Subtype.val h) with ⟨rfl,rfl,rfl⟩
      rfl
    · rintro ⟨s,hs⟩
      let f := s.orderEmbOfFin hs
      have h01 := f.strictMono (show (0 : Fin 3) < 1 by decide)
      have h12 := f.strictMono (show (1 : Fin 3) < 2 by decide)
      refine ⟨⟨(f 0, f 1, f 2),h01,h12⟩, Subtype.ext ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [tripleAsSet, tripleSet, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> apply Finset.orderEmbOfFin_mem
      · simp [tripleAsSet, tripleSet, hs, ne_of_lt h01, ne_of_lt h12, ne_of_lt (lt_trans h01 h12)])

def permuteVSet {n k : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (VertexSet n k) where
  toFun s := ⟨s.1.map p.toEmbedding, by simp [s.2]⟩
  invFun s := ⟨s.1.map p.symm.toEmbedding, by simp [s.2]⟩
  left_inv s := by apply Subtype.ext; ext; simp
  right_inv s := by apply Subtype.ext; ext; simp

noncomputable def permuteEdge {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) :=
  (edgeSetEquiv n).trans ((permuteVSet p).trans (edgeSetEquiv n).symm)

noncomputable def permuteTriple {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Triple n) :=
  (tripleSetEquiv n).trans ((permuteVSet p).trans (tripleSetEquiv n).symm)

theorem edgeSet_perm {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) :
    edgeSet (permuteEdge p e) = (edgeSet e).map p.toEmbedding :=
  congrArg Subtype.val ((edgeSetEquiv n).apply_symm_apply ((permuteVSet p) ((edgeSetEquiv n) e)))

theorem tripleSet_perm {n : ℕ} (p : Equiv.Perm (Fin n)) (t : Triple n) :
    tripleSet (permuteTriple p t) = (tripleSet t).map p.toEmbedding :=
  congrArg Subtype.val ((tripleSetEquiv n).apply_symm_apply ((permuteVSet p) ((tripleSetEquiv n) t)))

private theorem pair_in_triple {n : ℕ} (e : Edge n) (t : Triple n) :
    edgeSet e ⊆ tripleSet t ↔ e = shortLeft t ∨ e = longEdge t ∨ e = shortRight t := by
  rcases e with ⟨⟨a,b⟩,hab⟩
  rcases t with ⟨⟨i,j,k⟩,hij,hjk⟩
  change ({a,b} : Finset _) ⊆ {i,j,k} ↔ _
  simp only [shortLeft, longEdge, shortRight, Subtype.mk.injEq, Prod.mk.injEq]
  constructor
  · intro h
    have ha := h (Finset.mem_insert_self a {b})
    have hb := h (show b ∈ ({a,b} : Finset (Fin n)) by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    grind
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> intro u hu <;>
      simp_all [Finset.mem_insert,Finset.mem_singleton] <;> tauto

private theorem induced_as_sum {n : ℕ} (A : Adj n) (t : Triple n) :
    (inducedIndex A t).val = ∑ e : Edge n, if edgeSet e ⊆ tripleSet t then (A e).toNat else 0 := by
  classical
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (fun e : Edge n => edgeSet e ⊆ tripleSet t) =
      {shortLeft t, longEdge t, shortRight t} := by
    ext e
    simp [pair_in_triple]
  have hl : shortLeft t ≠ longEdge t := by
    intro h; exact (ne_of_lt t.2.2) (congrArg (fun e : Edge n => e.1.2) h)
  have hr : shortLeft t ≠ shortRight t := by
    intro h; exact (ne_of_lt t.2.1) (congrArg (fun e : Edge n => e.1.1) h)
  have hm : longEdge t ≠ shortRight t := by
    intro h; exact (ne_of_lt t.2.1) (congrArg (fun e : Edge n => e.1.1) h)
  rw [hs]
  simp [inducedIndex, tripleIndex, hl, hr, hm, Nat.add_assoc]

noncomputable def permuteAdj {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Adj n) :=
  (permuteEdge p).arrowCongr (Equiv.refl Bool)

theorem permuteAdj_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (A : Adj n) (e : Edge n) :
    permuteAdj p A (permuteEdge p e) = A e := by simp [permuteAdj]

theorem induced_relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (A : Adj n) (t : Triple n) :
    inducedIndex (permuteAdj p A) (permuteTriple p t) = inducedIndex A t := by
  apply Fin.ext
  rw [induced_as_sum, induced_as_sum, ← Equiv.sum_comp (permuteEdge p) (fun e =>
    if edgeSet e ⊆ tripleSet (permuteTriple p t) then ((permuteAdj p A) e).toNat else 0)]
  simp_rw [edgeSet_perm, tripleSet_perm, Finset.map_subset_map, permuteAdj_apply]

variable {R : Type*} [CommSemiring R]

theorem graphWeight_relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (x : R) (y : Fin 4 → R)
    (A : Adj n) : graphWeight x y (permuteAdj p A) = graphWeight x y A := by
  unfold graphWeight
  rw [← Equiv.prod_comp (permuteEdge p) (fun e => if permuteAdj p A e then x else 1),
    ← Equiv.prod_comp (permuteTriple p) (fun t => y (inducedIndex (permuteAdj p A) t))]
  simp_rw [permuteAdj_apply, induced_relabel]

def renameRow {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Row n) : Row n := b ∘ p.symm

private theorem bits_on_pair {n : ℕ} (b : Row n) (e : Edge n) :
    ∑ v ∈ edgeSet e, (b v).toNat = (b e.1.1).toNat + (b e.1.2).toNat := by
  simp [edgeSet, ne_of_lt e.2]

theorem boundaryWeight_relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (y : Fin 4 → R)
    (A : Adj n) (b : Row n) : boundaryWeight y (permuteAdj p A) (renameRow p b) =
      boundaryWeight y A b := by
  unfold boundaryWeight
  rw [← Equiv.prod_comp (permuteEdge p) (fun e => y (tripleIndex ((renameRow p b) e.1.1)
    ((renameRow p b) e.1.2) ((permuteAdj p A) e)))]
  apply Finset.prod_congr rfl
  intro e _
  congr 1
  apply Fin.ext
  simp only [tripleIndex, permuteAdj_apply, ← bits_on_pair (renameRow p b), ← bits_on_pair b]
  rw [edgeSet_perm]
  simp [renameRow]

theorem remainingWeight_relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (x : R) (y : Fin 4 → R)
    (A : Adj n) (old : List (Row n)) :
    remainingWeight x y (permuteAdj p A) (old.map (renameRow p)) = remainingWeight x y A old := by
  unfold remainingWeight
  rw [graphWeight_relabel]
  congr 1
  simp [List.map_map, Function.comp_def, boundaryWeight_relabel]

theorem ordered_relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (x : R) (y : Fin 4 → R)
    (old : List (Row n)) : ordered x y n (old.map (renameRow p)) = ordered x y n old := by
  rw [ordered_eq_sum, ordered_eq_sum, ← Equiv.sum_comp (permuteAdj p) (fun A =>
    remainingWeight x y A (old.map (renameRow p)))]
  simp_rw [remainingWeight_relabel]

theorem census_relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (x : R) (y : Fin 4 → R)
    (old : Multiset (Row n)) : census x y n (old.map (renameRow p)) = census x y n old := by
  induction old using Quot.inductionOn with
  | h l =>
    change census x y n (l.map (renameRow p) : Multiset (Row n)) = census x y n (l : Multiset (Row n))
    simpa only [← ordered_eq_census] using ordered_relabel p x y l

end Census194
end

section
namespace Census194

def asGraph {n : ℕ} (A : Adj n) : SimpleGraph (Fin n) where
  Adj u v := (∃ h : u < v, A ⟨(u,v),h⟩ = true) ∨ (∃ h : v < u, A ⟨(v,u),h⟩ = true)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun v => by simp⟩

@[simp] theorem asGraph_adj_of_lt {n : ℕ} (A : Adj n) (i j : Fin n) (h : i < j) :
    (asGraph A).Adj i j ↔ A ⟨(i,j),h⟩ = true := by simp [asGraph,h,not_lt.mpr h.le]

noncomputable def encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Adj n :=
  fun e => @decide (G.Adj e.1.1 e.1.2) (Classical.propDecidable _)

noncomputable def graphEquiv (n : ℕ) : Adj n ≃ SimpleGraph (Fin n) where
  toFun := asGraph
  invFun := encodeGraph
  left_inv A := by
    classical
    funext e
    simp [encodeGraph, asGraph_adj_of_lt A _ _ e.2]
  right_inv G := by
    classical
    ext u v
    rcases lt_trichotomy u v with h | rfl | h
    · simp [asGraph_adj_of_lt _ _ _ h, encodeGraph]
    · simp
    · rw [(asGraph _).adj_comm, G.adj_comm]
      simp [asGraph_adj_of_lt _ _ _ h, encodeGraph]

def edgeCount {n : ℕ} (A : Adj n) : ℕ :=
  (Finset.univ.filter (fun e => A e = true)).card
def tripleCount {n : ℕ} (A : Adj n) (i : Fin 4) : ℕ :=
  (Finset.univ.filter (fun t => inducedIndex A t = i)).card

theorem graphWeight_powers {R : Type*} [CommSemiring R] {n : ℕ} (x : R) (y : Fin 4 → R)
    (A : Adj n) :
    graphWeight x y A = x ^ edgeCount A * ∏ i, y i ^ tripleCount A i := by
  unfold graphWeight edgeCount tripleCount
  congr 1
  · rw [← Finset.prod_filter]; simp
  · simpa using (Finset.prod_fiberwise' Finset.univ (inducedIndex A) y).symm

noncomputable def degrees {m : ℕ} (f : Fin m → ℕ) : Fin m →₀ ℕ :=
  Finsupp.indicator Finset.univ (fun i _ => f i)

@[simp] theorem degrees_apply {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    degrees f i = f i := by simp [degrees, Finsupp.indicator]

def censusCounts {n : ℕ} (A : Adj n) : Fin 5 → ℕ := Fin.cases (edgeCount A) (tripleCount A)

noncomputable def censusPolynomial (n : ℕ) : MvPolynomial (Fin 5) ℕ :=
  census (MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ) n 0

theorem graphWeight_monomial {n : ℕ} (A : Adj n) :
    graphWeight (MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ) A =
      MvPolynomial.monomial (degrees (censusCounts A)) (1 : ℕ) := by
  rw [graphWeight_powers]
  convert MvPolynomial.prod_X_pow (R := ℕ) (censusCounts A) Finset.univ using 1
  · rw [Fin.prod_univ_succ]; rfl
  · rfl

theorem censusPolynomial_coeff (n : ℕ) (v : Fin 5 → ℕ) :
    MvPolynomial.coeff (degrees v) (censusPolynomial n) =
      (Finset.univ.filter (fun A : Adj n => censusCounts A = v)).card := by
  classical
  have hd (f g : Fin 5 → ℕ) : degrees f = degrees g ↔ f = g := by
    constructor
    · intro h; funext i; simpa using DFunLike.congr_fun h i
    · rintro rfl; rfl
  rw [censusPolynomial, census_eq_graph_sum, MvPolynomial.coeff_sum]
  simp only [graphWeight_monomial, MvPolynomial.coeff_monomial, hd]
  simp

def oddCount {n : ℕ} (A : Adj n) : ℕ := tripleCount A 1 + tripleCount A 3

def oddVariable {R : Type*} [CommSemiring R] (z : R) (i : Fin 4) : R :=
  if i = 1 ∨ i = 3 then z else 1

theorem oddWeight_powers {R : Type*} [CommSemiring R] {n : ℕ} (x z : R) (A : Adj n) :
    graphWeight x (oddVariable z) A = x ^ edgeCount A * z ^ oddCount A := by
  rw [graphWeight_powers, Fin.prod_univ_four, oddCount, pow_add]
  simp [oddVariable, show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide]

noncomputable def oddPolynomial (n : ℕ) : MvPolynomial (Fin 2) ℕ :=
  census (MvPolynomial.X 0) (oddVariable (MvPolynomial.X 1)) n 0

noncomputable def biDegree (e t : ℕ) : Fin 2 →₀ ℕ := degrees ![e,t]

theorem oddPolynomial_coeff (n e t : ℕ) :
    MvPolynomial.coeff (biDegree e t) (oddPolynomial n) =
      (Finset.univ.filter (fun A : Adj n => edgeCount A = e ∧ oddCount A = t)).card := by
  classical
  have mon (A : Adj n) : graphWeight (MvPolynomial.X 0)
      (oddVariable (MvPolynomial.X 1)) A =
      MvPolynomial.monomial (biDegree (edgeCount A) (oddCount A)) (1 : ℕ) := by
    rw [oddWeight_powers]
    convert MvPolynomial.prod_X_pow (R := ℕ) ![edgeCount A,oddCount A] Finset.univ using 1
    · rw [Fin.prod_univ_two]; rfl
    · rfl
  have heq (a b : ℕ) : biDegree a b = biDegree e t ↔ a = e ∧ b = t := by
    constructor
    · intro h
      exact ⟨by simpa [biDegree] using DFunLike.congr_fun h 0,
        by simpa [biDegree] using DFunLike.congr_fun h 1⟩
    · rintro ⟨rfl,rfl⟩; rfl
  rw [oddPolynomial, census_eq_graph_sum, MvPolynomial.coeff_sum]
  simp only [mon, MvPolynomial.coeff_monomial, heq]
  simp

end Census194
end

section
namespace Census194

open OMA.S_mo_194345

private theorem filter_count_equiv {α β : Type*} [Fintype α] [DecidableEq β] (s : Finset β)
    (e : α ≃ ↥s) (p : α → Prop) [DecidablePred p] (q : β → Prop) [DecidablePred q]
    (pq : ∀ a, p a ↔ q (e a)) :
    (Finset.univ.filter p).card = (s.filter q).card := by
  apply Finset.card_bij (fun a _ => (e a).1)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨(e a).2,(pq a).mp (Finset.mem_filter.mp ha).2⟩
  · intro a _ b _ h
    exact e.injective (Subtype.ext h)
  · intro b hb
    obtain ⟨bs,bq⟩ := Finset.mem_filter.mp hb
    obtain ⟨a,ha⟩ := e.surjective ⟨b,bs⟩
    have h := congrArg Subtype.val ha
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(pq a).mpr (h ▸ bq)⟩,h⟩

def setToPowerset {n k : ℕ} : VertexSet n k ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard k) where
  toFun s := ⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,s.2⟩⟩
  invFun s := ⟨s,(Finset.mem_powersetCard.mp s.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def cliquePair {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v

private theorem inner_eq_cliqueFiltered {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    inner G s = @Finset.card _ (@Finset.filter _ (cliquePair G)
      (fun _ => Classical.propDecidable _) (s.powersetCard 2)) := by
  classical
  unfold OMA.S_mo_194345.inner
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, cliquePair]

private theorem cliquePair_iff {n : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin n} (h : i < j) :
    cliquePair G {i,j} ↔ G.Adj i j := by
  constructor
  · intro hc
    exact hc i (by simp) j (by simp) h.ne
  · intro hij u hu v hv huv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact hij
    · exact hij.symm
    · exact (huv rfl).elim

theorem edgeCount_canonical {n : ℕ} (A : Adj n) : edgeCount A = numEdges (asGraph A) := by
  classical
  rw [numEdges,inner_eq_cliqueFiltered]
  apply filter_count_equiv _ ((edgeSetEquiv n).trans setToPowerset) (fun e => A e = true)
    (cliquePair (asGraph A))
  intro e
  change A e = true ↔ cliquePair (asGraph A) {e.1.1,e.1.2}
  rw [cliquePair_iff _ e.2, asGraph_adj_of_lt _ _ _ e.2]

private theorem powerset_triple {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    ({i,j,k} : Finset (Fin n)).powersetCard 2 = {{i,j},{i,k},{j,k}} := by
  classical
  ext s
  simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hs,hcard⟩
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
    have ha := hs (Finset.mem_insert_self a {b})
    have hb := hs (show b ∈ ({a,b} : Finset _) by simp)
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp_all [Finset.pair_comm]
  · rintro (rfl | rfl | rfl) <;> simp [hij.ne,hjk.ne,(lt_trans hij hjk).ne]

theorem inner_canonical {n : ℕ} (A : Adj n) (t : Triple n) :
    inner (asGraph A) (tripleSet t) = (inducedIndex A t).val := by
  classical
  rcases t with ⟨⟨i,j,k⟩,hij,hjk⟩
  let a := (⟨(i,j),hij⟩ : Edge n)
  let b := (⟨(i,k),hij.trans hjk⟩ : Edge n)
  let c := (⟨(j,k),hjk⟩ : Edge n)
  rw [inner_eq_cliqueFiltered]
  change ((({i,j,k} : Finset _).powersetCard 2).filter (cliquePair (asGraph A))).card =
    (tripleIndex (A a) (A b) (A c)).val
  rw [powerset_triple hij hjk, Finset.card_filter]
  have h₁ : ({i,j} : Finset (Fin n)) ≠ {i,k} := by
    intro h
    have h' : j ∈ ({i,k} : Finset _) := h ▸ (by simp : j ∈ ({i,j} : Finset _))
    simp [Ne.symm hij.ne,hjk.ne] at h'
  have h₂ : ({i,j} : Finset (Fin n)) ≠ {j,k} := by
    intro h
    have h' : i ∈ ({j,k} : Finset _) := h ▸ (by simp : i ∈ ({i,j} : Finset _))
    simp [hij.ne,(hij.trans hjk).ne] at h'
  have h₃ : ({i,k} : Finset (Fin n)) ≠ {j,k} := by
    intro h
    have h' : i ∈ ({j,k} : Finset _) := h ▸ (by simp : i ∈ ({i,k} : Finset _))
    simp [hij.ne,(hij.trans hjk).ne] at h'
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton, h₁,h₂,h₃,or_self,
    not_false_eq_true,Finset.sum_singleton,cliquePair_iff _ hij,cliquePair_iff _ hjk,
    cliquePair_iff _ (hij.trans hjk),asGraph_adj_of_lt _ _ _ hij,asGraph_adj_of_lt _ _ _ hjk,
    asGraph_adj_of_lt _ _ _ (hij.trans hjk)]
  change (if A a = true then 1 else 0) + ((if A b = true then 1 else 0) +
    (if A c = true then 1 else 0)) = _
  cases A a <;> cases A b <;> cases A c <;> rfl

theorem oddCount_canonical {n : ℕ} (A : Adj n) : oddCount A = oddTriples (asGraph A) := by
  classical
  let T := Finset.univ (α := Triple n)
  have combine : oddCount A = (T.filter (fun t => inducedIndex A t = 1 ∨ inducedIndex A t = 3)).card := by
    change (T.filter _).card + (T.filter _).card = _
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    refine Finset.disjoint_filter.mpr ?_
    intro t _ h
    rw [h]; decide
  rw [combine]
  apply filter_count_equiv _ ((tripleSetEquiv n).trans setToPowerset) _ (fun s => Odd (inner (asGraph A) s))
  intro t
  change _ ↔ Odd (inner (asGraph A) (tripleSet t))
  rw [inner_canonical]
  generalize inducedIndex A t = z
  fin_cases z <;> decide

theorem oddPolynomial_coeff_canonical (n e t : ℕ) :
    MvPolynomial.coeff (biDegree e t) (oddPolynomial n) = count n e t := by
  classical
  rw [oddPolynomial_coeff]
  let eu : SimpleGraph (Fin n) ≃ ↥(Finset.univ : Finset (SimpleGraph (Fin n))) :=
    ⟨fun G => ⟨G,Finset.mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  apply filter_count_equiv _ ((graphEquiv n).trans eu) _ (fun G => numEdges G = e ∧ oddTriples G = t)
  intro A
  change _ ↔ numEdges (asGraph A) = e ∧ oddTriples (asGraph A) = t
  rw [edgeCount_canonical,oddCount_canonical]

open Classical in
noncomputable def typeCount {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin 4) : ℕ :=
  ((Finset.univ.powersetCard 3).filter (fun s => inner G s = i.val)).card

theorem tripleCount_canonical {n : ℕ} (A : Adj n) (i : Fin 4) :
    tripleCount A i = typeCount (asGraph A) i := by
  classical
  apply filter_count_equiv _ ((tripleSetEquiv n).trans setToPowerset)
    (fun t => inducedIndex A t = i) (fun s => inner (asGraph A) s = i.val)
  intro t
  change inducedIndex A t = i ↔ inner (asGraph A) (tripleSet t) = i.val
  rw [inner_canonical,Fin.ext_iff]

noncomputable def fullProfile {n : ℕ} (G : SimpleGraph (Fin n)) : Fin 5 → ℕ :=
  Fin.cases (numEdges G) (typeCount G)

open Classical in
theorem censusPolynomial_coeff_canonical (n : ℕ) (v : Fin 5 → ℕ) :
    MvPolynomial.coeff (degrees v) (censusPolynomial n) =
      (Finset.univ.filter (fun G : SimpleGraph (Fin n) => fullProfile G = v)).card := by
  rw [censusPolynomial_coeff]
  let eu : SimpleGraph (Fin n) ≃ ↥(Finset.univ : Finset (SimpleGraph (Fin n))) :=
    ⟨fun G => ⟨G,Finset.mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  apply filter_count_equiv _ ((graphEquiv n).trans eu) _ (fun G => fullProfile G = v)
  intro A
  change censusCounts A = v ↔ fullProfile (asGraph A) = v
  have h : censusCounts A = fullProfile (asGraph A) := by
    funext i
    cases i using Fin.cases with
    | zero => exact edgeCount_canonical A
    | succ i => exact tripleCount_canonical A i
  rw [h]

end Census194
end

section
namespace Census194

/-- One transition chooses a new row and uses an unordered collection of old rows. -/
abbrev Bag (r s : ℕ) := (Fin s → Bool) × Sym (Fin (s + 1) → Bool) r

def bagCount (r s : ℕ) : ℕ := 2 ^ s * (2 ^ (s + 1) + r - 1).choose r

theorem card_bag (r s : ℕ) : Nat.card (Bag r s) = bagCount r s := by
  classical
  simp [Bag, bagCount, Nat.card_eq_fintype_card, Fintype.card_prod, Sym.card_sym_eq_choose]

/-- Splitting each letter into a prefix from an alphabet of size q and a suffix
from an alphabet of size a costs at most a^r possible suffix records. -/
theorem choose_split (q a r : ℕ) (ha : 1 ≤ a) :
    (q * a + r - 1).choose r ≤ (q + r - 1).choose r * a ^ r := by
  have h : (q * a).ascFactorial r ≤ q.ascFactorial r * a ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, pow_succ]
      have hh : q * a + r ≤ (q + r) * a := by nlinarith
      calc
        _ ≤ ((q + r) * a) * (q.ascFactorial r * a ^ r) := Nat.mul_le_mul hh ih
        _ = _ := by ring
  rw [Nat.ascFactorial_eq_factorial_mul_choose',
    Nat.ascFactorial_eq_factorial_mul_choose', Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)

/-- An explicit finite upper bound simultaneous in both row dimensions, including
the last steps where fewer than log₂ n bits remain. -/
theorem bagCount_bound (r s : ℕ) :
    let n := r + s + 1
    bagCount r s ≤ 2 ^ (3 * n + (n - Nat.log 2 n) ^ 2 / 4) := by
  let n := r + s + 1
  let k := Nat.log 2 n
  let b := min k (s + 1)
  let d := s + 1 - b
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hb : 2 ^ b ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left _ _)).trans (Nat.pow_log_le_self 2 hn)
  have hsum : b + d = s + 1 := by dsimp [b,d]; omega
  have split := choose_split (2 ^ b) (2 ^ d) r (Nat.one_le_pow _ _ (by decide))
  rw [← pow_add, hsum, ← pow_mul] at split
  have hprod : d * r ≤ (n - k) ^ 2 / 4 := by
    by_cases h : k ≤ s + 1
    · have hh : n - k = r + d := by dsimp [n,d,b]; omega
      rw [hh, Nat.le_div_iff_mul_le (by decide)]
      nlinarith [sq_nonneg ((r : ℤ) - (d : ℤ))]
    · have hd : d = 0 := by dsimp [d,b]; omega
      simp [hd]
  have ht : s + ((2 ^ b + r - 1) + d * r) ≤ 3 * n + (n - k) ^ 2 / 4 := by
    dsimp [n] at hb hprod ⊢
    omega
  calc
    bagCount r s ≤ 2 ^ s * ((2 ^ b + r - 1).choose r * 2 ^ (d * r)) :=
      Nat.mul_le_mul_left _ split
    _ ≤ 2 ^ s * (2 ^ (2 ^ b + r - 1) * 2 ^ (d * r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
    _ = 2 ^ (s + ((2 ^ b + r - 1) + d * r)) := by rw [pow_add, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ht

/-- The five fields record the two pivot stars, the anchor rectangle, the two
multisets of anchor profiles, and the remaining rectangle. -/
abbrev AnchorBag (r s b c : ℕ) :=
  (Fin (r + s) → Bool) × (Fin (b * c) → Bool) ×
    Sym (Fin c → Bool) (r - b) × Sym (Fin b → Bool) (s - c) ×
    (Fin ((r - b) * (s - c)) → Bool)

def anchorCount (r s b c : ℕ) : ℕ :=
  2 ^ (r + s) * (2 ^ (b * c) * ((2 ^ c + (r - b) - 1).choose (r - b) *
    ((2 ^ b + (s - c) - 1).choose (s - c) * 2 ^ ((r - b) * (s - c)))))

theorem card_anchorBag (r s b c : ℕ) : Nat.card (AnchorBag r s b c) = anchorCount r s b c := by
  classical
  simp [AnchorBag, anchorCount, Nat.card_eq_fintype_card, Fintype.card_prod,
    Sym.card_sym_eq_choose]

theorem anchorCount_bound (r s : ℕ) :
    let n := r + s + 1
    let k := Nat.log 2 n
    anchorCount r s (min k r) (min k s) ≤
      2 ^ (4 * n + k ^ 2 + (n - 2 * k) ^ 2 / 4) := by
  let n := r + s + 1
  let k := Nat.log 2 n
  let b := min k r
  let c := min k s
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hk : 2 ^ k ≤ n := Nat.pow_log_le_self _ hn
  have hb : 2 ^ b ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left _ _)).trans hk
  have hc : 2 ^ c ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left _ _)).trans hk
  have hbc : b * c ≤ k ^ 2 := by
    simpa [pow_two] using (Nat.mul_le_mul (min_le_left k r) (min_le_left k s))
  have hrect : (r - b) * (s - c) ≤ (n - 2 * k) ^ 2 / 4 := by
    by_cases h : k ≤ r ∧ k ≤ s
    · have e : n - 2 * k = (r-b) + (s-c) + 1 := by dsimp [n,b,c]; omega
      rw [e, Nat.le_div_iff_mul_le (by decide)]
      nlinarith [sq_nonneg (((r-b : ℕ) : ℤ) - ((s-c : ℕ) : ℤ))]
    · have e : r-b = 0 ∨ s-c = 0 := by dsimp [b,c]; omega
      rcases e with e | e <;> simp [e]
  have hex : r + s + (b*c + ((2^c+(r-b)-1) + ((2^b+(s-c)-1) + (r-b)*(s-c))))
      ≤ 4*n + k^2 + (n-2*k)^2/4 := by
    dsimp [n] at hb hc hrect ⊢
    omega
  unfold anchorCount
  change 2^(r+s) * (2^(b*c) * ((2^c+(r-b)-1).choose (r-b) *
    ((2^b+(s-c)-1).choose (s-c) * 2^((r-b)*(s-c))))) ≤ _
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)))))
  simpa only [← pow_add] using (Nat.pow_le_pow_right (by decide : 0 < 2) hex)

private theorem sq_log_bound (k : ℕ) : k^2 ≤ 2 * 2^k := by
  by_cases h : k < 3
  · interval_cases k <;> decide
  · have h3 : 3 ≤ k := by omega
    induction k, h3 using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ (2 : ℕ) k]
      nlinarith [ih (by omega), Nat.mul_le_mul_right k hk]

/-- Fourth powers avoid fractions in the exponent. In logarithmic terms this is
log₂(count) ≤ n²/4 − n floor(log₂ n) + 8n, simultaneously at all stages. -/
theorem anchorCount_log_saving (r s : ℕ) :
    let n := r + s + 1
    let k := Nat.log 2 n
    (anchorCount r s (min k r) (min k s))^4 * 2^(4*n*k) ≤ 2^(n^2+32*n) := by
  let n := r+s+1
  let k := Nat.log 2 n
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hk : 2 ^ k ≤ n := Nat.pow_log_le_self _ hn
  have hsq : k^2 ≤ 2*n := (sq_log_bound k).trans (Nat.mul_le_mul_left 2 hk)
  have hsmall (j : ℕ) : 2*j ≤ 2^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      cases j with
      | zero => decide
      | succ j =>
        rw [pow_succ (2 : ℕ)]
        omega
  have h2k := (hsmall k).trans hk
  have e : n-2*k+2*k = n := by omega
  have hdiv := Nat.div_mul_le_self ((n-2*k)^2) 4
  have he : (4*n + k^2 + (n-2*k)^2/4)*4+4*n*k ≤ n^2+32*n := by
    nlinarith [congrArg (fun x : ℕ => x^2) e]
  calc
    _ ≤ (2^(4*n+k^2+(n-2*k)^2/4))^4 * 2^(4*n*k) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (anchorCount_bound r s) _)
    _ = 2^((4*n+k^2+(n-2*k)^2/4)*4+4*n*k) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

/-- If representatives cover every binary rectangle after relabeling its rows
and columns, a single representative accounts for at most r!s! rectangles.
This bounds the number of representatives, not the time of arbitrary algorithms. -/
theorem representative_count_lower (r s : ℕ) {C : Type*} [Finite C]
    (decode : C × Equiv.Perm (Fin r) × Equiv.Perm (Fin s) → (Fin r → Fin s → Bool))
    (covers : Function.Surjective decode) :
    2^(r*s) ≤ Nat.card C * (r.factorial * s.factorial) := by
  classical
  let := Fintype.ofFinite C
  have h := Fintype.card_le_of_surjective decode covers
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, ← pow_mul,
    Nat.mul_comm s r] using h

end Census194
end

section
namespace Census194.Anchor

private def pack {n : ℕ} {α : Type*} (f : Fin n → α) : Sym α n :=
  ⟨(List.ofFn f : Multiset α), by simp⟩

private def unpack {n : ℕ} {α : Type*} [LinearOrder α] (w : Sym α n) (i : Fin n) : α :=
  (w.val.sort (· ≤ ·))[i.val]'(by simp [Multiset.length_sort])

private theorem unpack_pack {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) (i : Fin n) :
    unpack (pack f) i = f (Tuple.sort f i) := by
  have p : ((pack f).val.sort (· ≤ ·)).Perm (List.ofFn f) :=
    List.mergeSort_perm _ _
  have e := (p.trans ((Tuple.sort f).ofFn_comp_perm f).symm).eq_of_pairwise'
    (Multiset.pairwise_sort (pack f).val (· ≤ ·)) (Tuple.monotone_sort f).sortedLE_ofFn.pairwise
  have getEq {u v : List α} (h : u = v) (j : ℕ) (hj : j < u.length) :
      u[j] = v[j]'(h ▸ hj) := by subst v; rfl
  exact (getEq e i.val (by simp [Multiset.length_sort])).trans (by simp)

private noncomputable instance profileOrder (k : ℕ) : LinearOrder (Fin k → Bool) :=
  inferInstanceAs (LinearOrder (Lex (Fin k → Bool)))

/-- The first component of the sum labels the anchors and remains fixed. -/
def split {b r : ℕ} (hb : b ≤ r) : Fin b ⊕ Fin (r-b) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

abbrev MatrixBits (r s : ℕ) := Fin r → Fin s → Bool
abbrev Input (r s : ℕ) := (Fin r → Bool) × (Fin s → Bool) × MatrixBits r s

def relabel {r s : ℕ} (u : Equiv.Perm (Fin r)) (v : Equiv.Perm (Fin s)) (x : Input r s) :
    Input r s := (x.1 ∘ u, x.2.1 ∘ v, fun i j => x.2.2 (u i) (v j))

private noncomputable def quadrant {r s b c : ℕ} (a : AnchorBag r s b c) :
    Fin b ⊕ Fin (r-b) → Fin c ⊕ Fin (s-c) → Bool
  | .inl i, .inl j => a.2.1 (finProdFinEquiv (i,j))
  | .inl i, .inr j => unpack a.2.2.2.1 j i
  | .inr i, .inl j => unpack a.2.2.1 i j
  | .inr i, .inr j => a.2.2.2.2 (finProdFinEquiv (i,j))

/-- Decode all entries, including the incident edges of the new vertex. -/
noncomputable def decode {r s b c : ℕ} (hb : b ≤ r) (hc : c ≤ s) (a : AnchorBag r s b c) :
    Input r s :=
  (fun i => a.1 (finSumFinEquiv (Sum.inl i)),
   fun j => a.1 (finSumFinEquiv (Sum.inr j)),
   fun i j => quadrant a ((split hb).symm i) ((split hc).symm j))

/-- Every matrix and its two incident rows are recovered after independently
permuting the nonanchor rows and columns. Repeated profiles are allowed. -/
noncomputable def normalize {r s b c : ℕ} (hb : b ≤ r) (hc : c ≤ s) (x : Input r s) :
    Σ' (a : AnchorBag r s b c) (u : Equiv.Perm (Fin r)) (v : Equiv.Perm (Fin s)),
      decode hb hc a = relabel u v x := by
  let e := split hb
  let f := split hc
  let M := fun i j => x.2.2 (e i) (f j)
  let row : Fin (r-b) → Fin c → Bool := fun i j => M (.inr i) (.inl j)
  let col : Fin (s-c) → Fin b → Bool := fun j i => M (.inl i) (.inr j)
  let u := (Equiv.refl (Fin b)).sumCongr (Tuple.sort row)
  let v := (Equiv.refl (Fin c)).sumCongr (Tuple.sort col)
  let U := (e.symm.trans u).trans e
  let V := (f.symm.trans v).trans f
  let pivot := fun t : Fin (r+s) =>
    Sum.elim (x.1 ∘ U) (x.2.1 ∘ V) (finSumFinEquiv.symm t)
  let top := fun t : Fin (b*c) => M (.inl (finProdFinEquiv.symm t).1) (.inl (finProdFinEquiv.symm t).2)
  let core := fun t : Fin ((r-b)*(s-c)) =>
    M (.inr (Tuple.sort row (finProdFinEquiv.symm t).1))
      (.inr (Tuple.sort col (finProdFinEquiv.symm t).2))
  refine ⟨(pivot,top,pack row,pack col,core), U,V, ?_⟩
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun i => funext fun j => ?_))
  · change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (.inl i))) = _
    simp [relabel]
  · change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (.inr j))) = _
    simp [relabel]
  · obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := f.surjective j
    change quadrant _ (e.symm (e i)) (f.symm (f j)) = M (u (e.symm (e i))) (v (f.symm (f j)))
    simp only [Equiv.symm_apply_apply]
    have fst {t z : ℕ} (i : Fin t) (j : Fin z) : (finProdFinEquiv (i,j)).divNat = i :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j))
    have snd {t z : ℕ} (i : Fin t) (j : Fin z) : (finProdFinEquiv (i,j)).modNat = j :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,j))
    cases i <;> cases j <;> simp [quadrant,top,core,u,v,unpack_pack,row,col,M,fst,snd]

theorem covers {r s b c : ℕ} (hb : b ≤ r) (hc : c ≤ s) (x : Input r s) :
    ∃ (a : AnchorBag r s b c) (u : Equiv.Perm (Fin r)) (v : Equiv.Perm (Fin s)),
      decode hb hc a = relabel u v x := by
  obtain ⟨a,u,v,h⟩ := normalize hb hc x
  exact ⟨a,u,v,h⟩

/-- The actual five-field key obtained by the two independently sorted profiles. -/
noncomputable def key {r s b c : ℕ} (hb : b ≤ r) (hc : c ≤ s) (x : Input r s) : AnchorBag r s b c :=
  (normalize hb hc x).1

theorem value_decode_key {r s b c : ℕ} (hb : b ≤ r) (hc : c ≤ s)
    {T : Type*} (value : Input r s → T)
    (symm : ∀ u v x, value (relabel u v x) = value x) (x : Input r s) :
    value (decode hb hc (key hb hc x)) = value x := by
  rw [key, (normalize hb hc x).2.2.2, symm]

theorem invariant_range_bound {r s b c : ℕ} (hb : b ≤ r) (hc : c ≤ s)
    {T : Type*} (value : Input r s → T)
    (symm : ∀ u v x, value (relabel u v x) = value x) :
    (Set.range value).ncard ≤ anchorCount r s b c := by
  classical
  have subset : Set.range value ⊆ Set.range (value ∘ decode hb hc) := by
    rintro y ⟨x,rfl⟩
    obtain ⟨a,u,v,h⟩ := covers hb hc x
    exact ⟨a, by rw [Function.comp_apply, h, symm]⟩
  calc
    _ ≤ (Set.range (value ∘ decode hb hc)).ncard := Set.ncard_le_ncard subset
    _ ≤ Nat.card (AnchorBag r s b c) := Finite.card_range_le _
    _ = _ := card_anchorBag _ _ _ _

end Census194.Anchor
end

section
namespace Census194.Anchor

variable {R : Type*} [CommSemiring R]

/-- The actual summand in the graph recurrence: all pivot edges lead to the
right, one product accounts for triples crossing the pivot, and the remaining
factor is the census on the smaller vertex set. -/
noncomputable def transition {r s : ℕ} (x : R) (y : Fin 4 → R) (d : Input r s) : R :=
  edgeWeight x d.2.1 *
    (∏ i, ∏ j, y (tripleIndex (d.1 i) (d.2.2 i j) (d.2.1 j))) *
    census x y s (d.2.1 ::ₘ (List.ofFn d.2.2 : Multiset (Row s)))

theorem transition_relabel {r s : ℕ} (x : R) (y : Fin 4 → R)
    (u : Equiv.Perm (Fin r)) (v : Equiv.Perm (Fin s)) (d : Input r s) :
    transition x y (relabel u v d) = transition x y d := by
  let f : Fin r → Row s := fun i => renameRow v.symm (d.2.2 i)
  have hp : (List.ofFn (f ∘ u) : Multiset (Row s)) = (List.ofFn f : Multiset (Row s)) :=
    Quotient.sound (u.ofFn_comp_perm f)
  have hm : (List.ofFn f : Multiset (Row s)) =
      (List.ofFn d.2.2 : Multiset (Row s)).map (renameRow v.symm) := by
    simp [f, List.map_ofFn, Function.comp_def]
  have next : census x y s ((d.2.1 ∘ v) ::ₘ (List.ofFn (f ∘ u) : Multiset (Row s))) =
      census x y s (d.2.1 ::ₘ (List.ofFn d.2.2 : Multiset (Row s))) := by
    rw [hp, hm]
    simpa only [Multiset.map_cons, renameRow, Equiv.symm_symm] using
      census_relabel v.symm x y (d.2.1 ::ₘ (List.ofFn d.2.2 : Multiset (Row s)))
  have edges : edgeWeight x (d.2.1 ∘ v) = edgeWeight x d.2.1 :=
    Equiv.prod_comp v (fun j => if d.2.1 j then x else 1)
  let g := fun i j => y (tripleIndex (d.1 i) (d.2.2 i j) (d.2.1 j))
  have triples : (∏ i, ∏ j, g (u i) (v j)) = ∏ i, ∏ j, g i j := by
    calc
      _ = ∏ i, ∏ j, g (u i) j := Finset.prod_congr rfl (fun i _ => Equiv.prod_comp v (g (u i)))
      _ = _ := Equiv.prod_comp u (fun i => ∏ j, g i j)
  change edgeWeight x (d.2.1 ∘ v) * (∏ i, ∏ j, g (u i) (v j)) *
      census x y s ((d.2.1 ∘ v) ::ₘ (List.ofFn (f ∘ u) : Multiset (Row s))) = _
  rw [edges, triples, next]
  rfl

theorem transition_range_bound {r s b c : ℕ} (hb : b ≤ r) (hc : c ≤ s) (x : R) (y : Fin 4 → R) :
    (Set.range (transition (r:=r) (s:=s) x y)).ncard ≤ anchorCount r s b c :=
  invariant_range_bound hb hc _ (transition_relabel x y)

theorem transition_decode_key {r s b c : ℕ} (hb : b ≤ r) (hc : c ≤ s)
    (x : R) (y : Fin 4 → R) (d : Input r s) :
    transition x y (decode hb hc (key hb hc d)) = transition x y d :=
  value_decode_key hb hc _ (transition_relabel x y) d

theorem transition_range_log_saving (r s : ℕ) (x : R) (y : Fin 4 → R) :
    let n := r+s+1
    let k := Nat.log 2 n
    (Set.range (transition (r:=r) (s:=s) x y)).ncard^4 * 2^(4*n*k) ≤ 2^(n^2+32*n) :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (transition_range_bound (min_le_right _ _) (min_le_right _ _) x y) _)).trans
    (anchorCount_log_saving r s)

/-- Summing these summands recovers the defining recurrence over all new rows. -/
theorem census_eq_sum_transitions {r s : ℕ} (x : R) (y : Fin 4 → R) (old : Fin r → Row (s+1)) :
    census x y (s+1) (List.ofFn old : Multiset (Row (s+1))) =
      ∑ q : Row s, transition x y ((fun i => old i 0), q, fun i => tail (old i)) := by
  simp only [census]
  apply Finset.sum_congr rfl
  intro q _
  simp [transition, rowWeight, List.map_ofFn, Fin.prod_ofFn, Function.comp_def, tail]

end Census194.Anchor
end

section
/-!
McKay states the complement identity in the source question. The canonical
Left to Solve formulation credits @zarnab222-dev. This independent proof of
that identity partitions the pairs inside each vertex set.
-/

namespace MO194345.Complement

open OMA.S_mo_194345

private def allAdjacent {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b

private lemma pair_iff {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n} (h : a ≠ b) :
    allAdjacent G {a,b} ↔ G.Adj a b := by
  constructor
  · intro H
    exact H a (by simp) b (by simp) h
  · intro H x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact H
    · exact H.symm
    · exact (hxy rfl).elim

theorem inner_partition {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    inner G s + inner Gᶜ s = s.card.choose 2 := by
  classical
  have hfilter : (s.powersetCard 2).filter (allAdjacent Gᶜ) =
      (s.powersetCard 2).filter (fun p => ¬allAdjacent G p) := by
    apply Finset.filter_congr
    intro p hp
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    rw [pair_iff Gᶜ hab, pair_iff G hab]
    simp [SimpleGraph.compl_adj, hab]
  have rep (J : SimpleGraph (Fin n)) :
      inner J s = ((s.powersetCard 2).filter (allAdjacent J)).card := by
    unfold OMA.S_mo_194345.inner
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, allAdjacent]
  rw [rep G, rep Gᶜ]
  rw [hfilter, Finset.card_filter_add_card_filter_not, Finset.card_powersetCard]

theorem edges_partition {n : ℕ} (G : SimpleGraph (Fin n)) :
    numEdges G + numEdges Gᶜ = n.choose 2 := by
  simpa [numEdges] using inner_partition G Finset.univ

theorem triples_partition {n : ℕ} (G : SimpleGraph (Fin n)) :
    oddTriples G + oddTriples Gᶜ = n.choose 3 := by
  classical
  let triples := (Finset.univ : Finset (Fin n)).powersetCard 3
  have hfilter : triples.filter (fun s => Odd (inner Gᶜ s)) =
      triples.filter (fun s => ¬ Odd (inner G s)) := by
    apply Finset.filter_congr
    intro s hs
    have h := inner_partition G s
    have hcard := (Finset.mem_powersetCard.mp hs).2
    rw [hcard] at h
    norm_num at h
    simp only [Nat.odd_iff]
    omega
  change (triples.filter (fun s => Odd (inner G s))).card +
      (triples.filter (fun s => Odd (inner Gᶜ s))).card = _
  rw [hfilter, Finset.card_filter_add_card_filter_not]
  simp [triples]

theorem count_complement : type_of% @OMA.S_mo_194345.main := by
  classical
  intro n e t he ht
  unfold count
  refine Finset.card_bij (fun g _ => gᶜ) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    have h₁ := edges_partition g
    have h₂ := triples_partition g
    constructor <;> omega
  · intro a ha b hb hab
    simpa using congrArg (fun g : SimpleGraph (Fin n) => gᶜ) hab
  · intro g hg
    refine ⟨gᶜ, ?_, compl_compl g⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    have h₁ := edges_partition g
    have h₂ := triples_partition g
    constructor <;> omega

end MO194345.Complement

theorem OMA.solution : type_of% @OMA.S_mo_194345.main :=
  MO194345.Complement.count_complement
end

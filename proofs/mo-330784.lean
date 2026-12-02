import OMAStatements.S_mo_330784

-- Problem: An edge coloring problem (MathOverflow 330784).
-- Credit: @Skywardeyes
-- The full target includes both prescribed pairs and prescribed triples at every eligible vertex.
-- The colouring argument uses Fournier's independent-core theorem.


/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
The Kempe, fan and pivot lemmas, and the independent-core corollary, were formalized by
@PandaWill in the following two proofs in lefttosolve2/open-math-agents:
https://github.com/lefttosolve2/open-math-agents/blob/d91379d13a94/proofs/wp-1-factorization-conjecture.R2.H1.R1.H1.lean
https://github.com/lefttosolve2/open-math-agents/blob/d91379d13a94/proofs/wp-1-factorization-conjecture.R1.H1.lean
Adaptation for mo-330784: selected the self-contained fan argument from the former file
and the independent-core corollary from the latter. See the upstream LICENSE and NOTICE.
-/
-- ===== VKempe =====
-- standalone (Mathlib only); assembled by build_all.sh
/-!
Kempe-chain infrastructure for edge colourings given as symmetric "pair functions".
* `three_ends` : in a graph of maximum degree ≤ 2, three distinct vertices of degree ≤ 1 cannot be
  in one connected component.
* `kempe_swap` : swapping two colours on a set closed under edges of those two colours keeps the
  colouring proper, and swaps the missing colours inside the set.
-/
namespace OMA.H1

open SimpleGraph

/-- `c` is a proper edge colouring of `H` (as a pair function) -/
def ProperOn {V α : Type*} (H : SimpleGraph V) (c : V → V → α) : Prop :=
  ∀ v a b, H.Adj v a → H.Adj v b → c v a = c v b → a = b

/-- colour `γ` is missing at `v` -/
def Miss {V α : Type*} (H : SimpleGraph V) (c : V → V → α) (v : V) (γ : α) : Prop :=
  ∀ u, H.Adj v u → c v u ≠ γ

theorem three_ends {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (hK : ∀ v, K.degree v ≤ 2) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : K.degree a ≤ 1) (hb : K.degree b ≤ 1) (hc : K.degree c ≤ 1)
    (h1 : K.Reachable a b) (h2 : K.Reachable a c) : False := by
  classical
  let C := K.connectedComponentMk a
  let T := C.toSimpleGraph
  have hT : T.Connected := C.connected_toSimpleGraph
  have hcard := hT.card_vert_le_card_edgeSet_add_one
  have hsum := T.sum_degrees_eq_twice_card_edges
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hcard
  -- degrees in T are at most degrees in K
  have hdeg : ∀ x : C, T.degree x ≤ K.degree x.1 := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_) Subtype.val_injective.injOn
    simp only [Finset.mem_coe, mem_neighborFinset] at hu ⊢
    exact hu
  have ha' : a ∈ C := by
    show a ∈ C.supp; simp [C]
  have hb' : b ∈ C := by
    show b ∈ C.supp
    simp only [C, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact h1.symm
  have hc' : c ∈ C := by
    show c ∈ C.supp
    simp only [C, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact h2.symm
  let A : Finset C := {⟨a, ha'⟩, ⟨b, hb'⟩, ⟨c, hc'⟩}
  have hA : A.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact hbc (congrArg Subtype.val h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
      exact ⟨hab, hac⟩
  have hle : ∑ x : C, T.degree x ≤ 2 * Fintype.card C - 3 := by
    rw [← Finset.sum_add_sum_compl A]
    have h1 : ∑ x ∈ A, T.degree x ≤ 3 := by
      have : ∀ x ∈ A, T.degree x ≤ 1 := by
        intro x hx
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (hdeg _).trans ha
        · exact (hdeg _).trans hb
        · exact (hdeg _).trans hc
      have := Finset.sum_le_sum this
      simpa [hA] using this
    have h2 : ∑ x ∈ Aᶜ, T.degree x ≤ 2 * Aᶜ.card := by
      have : ∀ x ∈ Aᶜ, T.degree x ≤ 2 := fun x _ => (hdeg x).trans (hK _)
      have := Finset.sum_le_sum this
      simpa [mul_comm] using this
    have h3 : Aᶜ.card = Fintype.card C - 3 := by
      rw [Finset.card_compl, hA]
    have h4 : 3 ≤ Fintype.card C := by
      rw [← hA]; exact Finset.card_le_univ _
    omega
  have h4 : 3 ≤ Fintype.card C := by
    rw [← hA]; exact Finset.card_le_univ _
  omega

/-- Kempe swap of colours `α, β` on a set `S` closed under `α/β`-coloured edges. -/
theorem kempe_swap {V α : Type*} [DecidableEq α] (H : SimpleGraph V) (c : V → V → α)
    (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) (a b : α) (S : Set V)
    (hS : ∀ v u, v ∈ S → H.Adj v u → (c v u = a ∨ c v u = b) → u ∈ S) :
    ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧ ProperOn H c' ∧
      (∀ v u, v ∉ S → c' v u = c v u) ∧
      (∀ v, v ∉ S → ∀ γ, Miss H c' v γ ↔ Miss H c v γ) ∧
      (∀ v, v ∈ S → ∀ γ, Miss H c' v γ ↔ Miss H c v (Equiv.swap a b γ)) := by
  classical
  let σ := Equiv.swap a b
  let P : V → V → Prop := fun v u => (v ∈ S ∨ u ∈ S) ∧ H.Adj v u ∧ (c v u = a ∨ c v u = b)
  have hP : ∀ v u, P v u ↔ P u v := fun v u => by
    simp only [P, hs v u]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, h3⟩⟩
  -- for an edge at v ∈ S, P holds iff the colour is a or b
  have hPin : ∀ v u, v ∈ S → H.Adj v u → (P v u ↔ (c v u = a ∨ c v u = b)) := fun v u hv h =>
    ⟨fun h' => h'.2.2, fun h' => ⟨Or.inl hv, h, h'⟩⟩
  have hPout : ∀ v u, v ∉ S → ¬ P v u := by
    rintro v u hv ⟨h1, h2, h3⟩
    rcases h1 with h1 | h1
    · exact hv h1
    · exact hv (hS u v h1 h2.symm (by rw [hs]; exact h3))
  have hσab : ∀ γ, (γ = a ∨ γ = b) ↔ (σ γ = a ∨ σ γ = b) := by
    intro γ
    by_cases h1 : γ = a
    · subst h1; simp [σ]
    by_cases h2 : γ = b
    · subst h2; simp [σ]
    · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  refine ⟨fun v u => if P v u then σ (c v u) else c v u, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only
    by_cases h : P x y
    · rw [if_pos h, if_pos ((hP x y).1 h), hs]
    · rw [if_neg h, if_neg (fun h' => h ((hP x y).2 h')), hs]
  · intro v x y hx hy e
    simp only at e
    by_cases hv : v ∈ S
    · by_cases px : P v x <;> by_cases py : P v y
      · rw [if_pos px, if_pos py] at e; exact hp v x y hx hy (σ.injective e)
      · rw [if_pos px, if_neg py] at e
        have h1 := (hPin v x hv hx).1 px
        have h2 : ¬ (c v y = a ∨ c v y = b) := fun h => py ((hPin v y hv hy).2 h)
        exact absurd (e ▸ (hσab _).1 h1) h2
      · rw [if_neg px, if_pos py] at e
        have h1 := (hPin v y hv hy).1 py
        have h2 : ¬ (c v x = a ∨ c v x = b) := fun h => px ((hPin v x hv hx).2 h)
        exact absurd (e.symm ▸ (hσab _).1 h1) h2
      · rw [if_neg px, if_neg py] at e; exact hp v x y hx hy e
    · rw [if_neg (hPout v x hv), if_neg (hPout v y hv)] at e
      exact hp v x y hx hy e
  · intro v u hv; simp only [if_neg (hPout v u hv)]
  · intro v hv γ
    simp only [Miss, if_neg (hPout v _ hv)]
  · intro v hv γ
    simp only [Miss]
    refine forall_congr' (fun u => imp_congr_right (fun hu => ?_))
    by_cases pu : P v u
    · rw [if_pos pu]
      constructor
      · intro h h'; apply h; rw [h', Equiv.swap_apply_self]
      · intro h h'; apply h; rw [← h']; simp [σ]
    · rw [if_neg pu]
      have hab : ¬ (c v u = a ∨ c v u = b) := fun h => pu ((hPin v u hv hu).2 h)
      push Not at hab
      constructor
      · intro h h'
        apply h
        rw [h']
        by_cases h1 : γ = a
        · subst h1; exact absurd (by rw [h']; simp) hab.2
        by_cases h2 : γ = b
        · subst h2; exact absurd (by rw [h']; simp) hab.1
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · intro h h'
        apply h
        rw [← h', Equiv.swap_apply_of_ne_of_ne hab.1 hab.2]

end OMA.H1
-- ===== VFan =====
-- depends on LemmasKempe.lean (ProperOn, Miss); assembled by build_all.sh
/-!
Vizing fans: shifting a fan, adding an edge with a commonly missing colour.
-/
namespace OMA.H1

open SimpleGraph

lemma ProperOn.mono {V α : Type*} {G G' : SimpleGraph V} {c : V → V → α} (h : ProperOn G c)
    (hle : ∀ a b, G'.Adj a b → G.Adj a b) : ProperOn G' c :=
  fun v a b ha hb e => h v a b (hle _ _ ha) (hle _ _ hb) e

lemma Miss.mono {V α : Type*} {G G' : SimpleGraph V} {c : V → V → α} {v : V} {γ : α}
    (h : Miss G c v γ) (hle : ∀ a b, G'.Adj a b → G.Adj a b) : Miss G' c v γ :=
  fun u hu => h u (hle _ _ hu)

/-- a vertex of degree `< D` misses one of `D` colours -/
lemma exists_miss_of_degree_lt {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {D : ℕ} (c : V → V → Fin D) (v : V) (hv : H.degree v < D) :
    ∃ γ, Miss H c v γ := by
  classical
  by_contra h0
  have h : ∀ γ, ∃ u, H.Adj v u ∧ c v u = γ := by
    intro γ
    by_contra hc
    push Not at hc
    exact h0 ⟨γ, hc⟩
  have hsub : (Finset.univ : Finset (Fin D)) ⊆ (H.neighborFinset v).image (c v) := by
    intro γ _
    obtain ⟨u, hu, e⟩ := h γ
    exact Finset.mem_image.2 ⟨u, (mem_neighborFinset _ _ _).2 hu, e⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin, card_neighborFinset_eq_degree] at this
  omega

/-- add an edge `uv` coloured with a colour missing at both ends -/
lemma add_edge_coloring {V α : Type*} [DecidableEq V] (G : SimpleGraph V) (c : V → V → α)
    (hs : ∀ x y, c x y = c y x) (hp : ProperOn G c) {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) (γ : α) (hu : Miss G c u γ) (hv : Miss G c v γ) :
    ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧ ProperOn (G ⊔ edge u v) c' ∧
      (∀ x y, G.Adj x y → c' x y = c x y) := by
  classical
  let P : V → V → Prop := fun a b => (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  refine ⟨fun a b => if P a b then γ else c a b, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : P x y
    · have h' : P y x := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]
      simp only [if_pos h, if_pos h']
    · have h' : ¬ P y x := fun h' => h (by rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P])
      simp only [if_neg h, if_neg h', hs]
  · intro x a b ha hb e
    simp only [sup_adj, edge_adj] at ha hb
    simp only at e
    -- P x a iff edge is the new one
    have hPa : P x a ↔ ¬ G.Adj x a := by
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnadj
        · exact fun h => hnadj h.symm
      · intro h; rcases ha with ha | ha
        · exact absurd ha h
        · exact ha.1
    have hPb : P x b ↔ ¬ G.Adj x b := by
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnadj
        · exact fun h => hnadj h.symm
      · intro h; rcases hb with hb | hb
        · exact absurd hb h
        · exact hb.1
    by_cases pa : P x a <;> by_cases pb : P x b
    · rcases pa with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases pb with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h2, h4]
      · exact absurd (h1.symm.trans h3) hne
      · exact absurd (h3.symm.trans h1) hne
      · rw [h2, h4]
    · rw [if_pos pa, if_neg pb] at e
      have hxb : G.Adj x b := by by_contra h; exact pb (hPb.2 h)
      rcases pa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd e.symm (hu b hxb)
      · exact absurd e.symm (hv b hxb)
    · rw [if_neg pa, if_pos pb] at e
      have hxa : G.Adj x a := by by_contra h; exact pa (hPa.2 h)
      rcases pb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd e (hu a hxa)
      · exact absurd e (hv a hxa)
    · rw [if_neg pa, if_neg pb] at e
      have hxa : G.Adj x a := by by_contra h; exact pa (hPa.2 h)
      have hxb : G.Adj x b := by by_contra h; exact pb (hPb.2 h)
      exact hp x a b hxa hxb e
  · intro x y h
    have : ¬ P x y := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnadj h
      · exact hnadj h.symm
    simp only [if_neg this]

/-- data of a fan at `w` starting at the uncoloured neighbour `y` -/
structure IsFan {V α : Type*} (H : SimpleGraph V) (c : V → V → α) (w y : V) (f : ℕ → V) (j : ℕ) :
    Prop where
  zero : f 0 = y
  adj : ∀ i, 1 ≤ i → i ≤ j → H.Adj w (f i)
  inj : ∀ i i', i ≤ j → i' ≤ j → f i = f i' → i = i'
  miss : ∀ i, 1 ≤ i → i ≤ j → Miss H c (f (i - 1)) (c w (f i))

lemma IsFan.init {V α : Type*} {H : SimpleGraph V} {c : V → V → α} {w y : V} {f : ℕ → V} {j : ℕ}
    (hf : IsFan H c w y f j) {i : ℕ} (hi : i ≤ j) : IsFan H c w y f i :=
  ⟨hf.zero, fun k h1 h2 => hf.adj k h1 (h2.trans hi), fun k k' h1 h2 e => hf.inj k k' (h1.trans hi)
    (h2.trans hi) e, fun k h1 h2 => hf.miss k h1 (h2.trans hi)⟩

/-- shifting a fan: recolour `w f_i` with the old colour of `w f_{i+1}` (i < j); the edge `w f_j`
becomes uncoloured. -/
theorem shift_open {V α : Type*} [DecidableEq V] (H : SimpleGraph V) (c : V → V → α)
    (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) {w y : V} (hwy : ¬ H.Adj w y) (hne : w ≠ y)
    {f : ℕ → V} {j : ℕ} (hf : IsFan H c w y f j) :
    ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧
      ProperOn ((H ⊔ edge w y).deleteEdges {s(w, f j)}) c' ∧
      (∀ γ, Miss H c w γ → Miss ((H ⊔ edge w y).deleteEdges {s(w, f j)}) c' w γ) ∧
      (∀ γ, Miss H c (f j) γ → Miss ((H ⊔ edge w y).deleteEdges {s(w, f j)}) c' (f j) γ) := by
  classical
  have hfw : ∀ i, i ≤ j → f i ≠ w := by
    intro i hi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hf.zero] at h; exact hne h.symm
    · exact H.loopless.irrefl w (h ▸ hf.adj i hpos hi)
  let inF : V → Prop := fun b => ∃ i, i ≤ j ∧ f i = b
  let idx : V → ℕ := fun b => if h : inF b then Nat.find h else 0
  have hidx : ∀ i, i ≤ j → idx (f i) = i := by
    intro i hi
    have h : inF (f i) := ⟨i, hi, rfl⟩
    simp only [idx, dif_pos h]
    have := Nat.find_spec h
    exact hf.inj _ _ this.1 hi this.2
  have hfidx : ∀ b, inF b → f (idx b) = b ∧ idx b ≤ j := by
    intro b h
    simp only [idx, dif_pos h]
    exact ⟨(Nat.find_spec h).2, (Nat.find_spec h).1⟩
  let nc : V → α := fun b => c w (f (idx b + 1))
  let c' : V → V → α := fun a b =>
    if a = w ∧ inF b then nc b else if b = w ∧ inF a then nc a else c a b
  -- G'-adjacency
  let G' := (H ⊔ edge w y).deleteEdges {s(w, f j)}
  have hG' : ∀ a b, G'.Adj a b ↔ (H.Adj a b ∨ ((a = w ∧ b = y) ∨ (a = y ∧ b = w))) ∧
      ¬ ((a = w ∧ b = f j) ∨ (a = f j ∧ b = w)) := by
    intro a b
    simp only [G', deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases h1 with h1 | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · refine Or.inr ⟨h1, ?_⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm
  have hyF : inF y := ⟨0, Nat.zero_le _, hf.zero⟩
  -- G' neighbours of v ≠ w which are not w are H-neighbours
  have hHadj : ∀ a b, G'.Adj a b → a ≠ w → b ≠ w → H.Adj a b := by
    intro a b h ha hb
    rcases ((hG' a b).1 h).1 with h | ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact h
    · exact absurd rfl ha
    · exact absurd rfl hb
  -- neighbours of w in G'
  have hwnb : ∀ x, G'.Adj w x → (inF x ∧ idx x < j) ∨ (¬ inF x ∧ H.Adj w x) := by
    intro x h
    obtain ⟨h1, h2⟩ := (hG' w x).1 h
    by_cases hx : inF x
    · left
      refine ⟨hx, ?_⟩
      obtain ⟨e1, e2⟩ := hfidx x hx
      rcases lt_or_eq_of_le e2 with h3 | h3
      · exact h3
      · exact absurd (Or.inl ⟨rfl, by rw [← e1, h3]⟩) h2
    · right
      refine ⟨hx, ?_⟩
      rcases h1 with h1 | ⟨-, rfl⟩ | ⟨h3, -⟩
      · exact h1
      · exact absurd hyF hx
      · exact absurd h3 hne
  have hnc_adj : ∀ x, inF x → idx x < j → H.Adj w (f (idx x + 1)) := fun x hx h =>
    hf.adj _ (by omega) (by omega)
  have hwF : ¬ inF w := fun ⟨i, hi, h⟩ => hfw i hi h
  have hc'w : ∀ x, c' w x = if inF x then nc x else c w x := by
    intro x
    by_cases hx : inF x
    · simp only [c', hx, true_and, if_true]
    · simp only [c', hx, hwF, and_false, if_false]
  have hc'v : ∀ v x, v ≠ w → x ≠ w → c' v x = c v x := by
    intro v x hv hx; simp [c', hv, hx]
  have hc'vw : ∀ v, v ≠ w → c' v w = if inF v then nc v else c v w := by
    intro v hv
    by_cases h : inF v <;> simp [c', hv, h]
  refine ⟨c', ?_, ?_, ?_, ?_⟩
  · intro a b
    by_cases ha : a = w <;> by_cases hb : b = w
    · subst ha; subst hb; rfl
    · subst ha; rw [hc'w, hc'vw b hb, hs a b]
    · subst hb; rw [hc'w, hc'vw a ha, hs a b]
    · rw [hc'v a b ha hb, hc'v b a hb ha, hs]
  · intro v a b ha hb e
    by_cases hv : v = w
    · subst hv
      rw [hc'w, hc'w] at e
      rcases hwnb a ha with ⟨fa, ia⟩ | ⟨fa, ha'⟩ <;> rcases hwnb b hb with ⟨fb, ib⟩ | ⟨fb, hb'⟩
      · rw [if_pos fa, if_pos fb] at e
        have := hp _ _ _ (hnc_adj a fa ia) (hnc_adj b fb ib) e
        have := hf.inj _ _ (by omega) (by omega) this
        rw [← (hfidx a fa).1, ← (hfidx b fb).1]; congr 1; omega
      · rw [if_pos fa, if_neg fb] at e
        have := hp _ _ _ (hnc_adj a fa ia) hb' e
        exact absurd ⟨_, by omega, this⟩ fb
      · rw [if_neg fa, if_pos fb] at e
        have := hp _ _ _ ha' (hnc_adj b fb ib) e
        exact absurd ⟨_, by omega, this.symm⟩ fa
      · rw [if_neg fa, if_neg fb] at e
        exact hp _ _ _ ha' hb' e
    · have hcol : ∀ x, G'.Adj v x → x ≠ w → c' v x = c v x ∧ H.Adj v x := fun x hx hxw =>
        ⟨hc'v v x hv hxw, hHadj v x hx hv hxw⟩
      by_cases haw : a = w <;> by_cases hbw : b = w
      · rw [haw, hbw]
      · -- edge v w and edge v b
        subst haw
        obtain ⟨e1, e2⟩ := hcol b hb hbw
        rw [hc'vw v hv, e1] at e
        by_cases hvF : inF v
        · rw [if_pos hvF] at e
          obtain ⟨hfv, hiv⟩ := hfidx v hvF
          have hlt : idx v < j := by
            rcases lt_or_eq_of_le hiv with h | h
            · exact h
            · exfalso
              have := (hG' v a).1 ha
              exact this.2 (Or.inr ⟨by rw [← hfv, h], rfl⟩)
          have hm := hf.miss (idx v + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel, hfv] at hm
          exact absurd e.symm (hm b e2)
        · rw [if_neg hvF] at e
          have hva : H.Adj v a := by
            rcases ((hG' v a).1 ha).1 with h | ⟨h, -⟩ | ⟨h, -⟩
            · exact h
            · exact absurd h hv
            · exact absurd (h ▸ hyF) hvF
          exact hp _ _ _ hva e2 e
      · subst hbw
        obtain ⟨e1, e2⟩ := hcol a ha haw
        rw [hc'vw v hv, e1] at e
        by_cases hvF : inF v
        · rw [if_pos hvF] at e
          obtain ⟨hfv, hiv⟩ := hfidx v hvF
          have hlt : idx v < j := by
            rcases lt_or_eq_of_le hiv with h | h
            · exact h
            · exfalso
              have := (hG' v b).1 hb
              exact this.2 (Or.inr ⟨by rw [← hfv, h], rfl⟩)
          have hm := hf.miss (idx v + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel, hfv] at hm
          exact absurd e (hm a e2)
        · rw [if_neg hvF] at e
          have hvb : H.Adj v b := by
            rcases ((hG' v b).1 hb).1 with h | ⟨h, -⟩ | ⟨h, -⟩
            · exact h
            · exact absurd h hv
            · exact absurd (h ▸ hyF) hvF
          exact hp _ _ _ e2 hvb e
      · obtain ⟨e1, e2⟩ := hcol a ha haw
        obtain ⟨e3, e4⟩ := hcol b hb hbw
        rw [e1, e3] at e
        exact hp _ _ _ e2 e4 e
  · intro γ hγ x hx
    rw [hc'w]
    rcases hwnb x hx with ⟨fx, ix⟩ | ⟨fx, hx'⟩
    · rw [if_pos fx]; exact hγ _ (hnc_adj x fx ix)
    · rw [if_neg fx]; exact hγ _ hx'
  · intro γ hγ x hx
    have hxw : x ≠ w := by
      rintro rfl
      exact ((hG' _ _).1 hx).2 (Or.inr ⟨rfl, rfl⟩)
    rw [hc'v _ _ (hfw j le_rfl) hxw]
    exact hγ x (hHadj _ _ hx (hfw j le_rfl) hxw)

/-- shifting a fan and colouring the last edge with a colour missing at `w` and at `f j` -/
theorem shift_close {V α : Type*} [DecidableEq V] (H : SimpleGraph V) (c : V → V → α)
    (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) {w y : V} (hwy : ¬ H.Adj w y) (hne : w ≠ y)
    {f : ℕ → V} {j : ℕ} (hf : IsFan H c w y f j) (γ : α) (hw : Miss H c w γ)
    (hj : Miss H c (f j) γ) :
    ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧ ProperOn (H ⊔ edge w y) c' := by
  classical
  obtain ⟨c1, hs1, hp1, hw1, hj1⟩ := shift_open H c hs hp hwy hne hf
  have hfw : f j ≠ w := by
    intro h
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [hf.zero] at h; exact hne h.symm
    · exact H.loopless.irrefl w (h ▸ hf.adj j hpos le_rfl)
  obtain ⟨c2, hs2, hp2, -⟩ := add_edge_coloring _ c1 hs1 hp1 (Ne.symm hfw)
    (by simp [deleteEdges_adj]) γ (hw1 γ hw) (hj1 γ hj)
  refine ⟨c2, hs2, hp2.mono ?_⟩
  intro a b h
  simp only [sup_adj, deleteEdges_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h ⊢
  by_cases hab : (a = w ∧ b = f j) ∨ (a = f j ∧ b = w)
  · right
    refine ⟨hab, ?_⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Ne.symm hfw
    · exact hfw
  · left
    refine ⟨?_, hab⟩
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h

end OMA.H1
-- ===== VVizing =====
-- depends on LemmasKempe.lean, LemmasFan.lean, LemmasDelete.lean; assembled by build_all.sh
/-!
Vizing's fan argument (Chetwynd–Hilton 1989, Lemma 1, edge form): if all degrees are `≤ D`,
`wy` is an edge and `w` has at most one neighbour of degree `D`, then a `D`-edge-colouring of
`G - wy` gives a `D`-edge-colouring of `G`.
-/
namespace OMA.H1

open SimpleGraph

/-- the `a/β`-subgraph of a pair colouring -/
def twoColGraph {V α : Type*} (H : SimpleGraph V) (c : V → V → α) (hs : ∀ x y, c x y = c y x)
    (a b : α) : SimpleGraph V where
  Adj p q := H.Adj p q ∧ (c p q = a ∨ c p q = b)
  symm := ⟨fun p q h => ⟨h.1.symm, by rw [hs]; exact h.2⟩⟩
  loopless := ⟨fun p h => H.loopless.irrefl p h.1⟩

lemma twoColGraph_degree_le_one {V α : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (c : V → V → α) (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) (a b : α)
    [DecidableRel (twoColGraph H c hs a b).Adj] (v : V) (hv : Miss H c v a ∨ Miss H c v b) :
    (twoColGraph H c hs a b).degree v ≤ 1 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
  intro p hp' q hq
  rw [mem_neighborFinset] at hp' hq
  simp only [twoColGraph] at hp' hq
  rcases hv with hv | hv
  · have e1 : c v p = b := hp'.2.resolve_left (hv p hp'.1)
    have e2 : c v q = b := hq.2.resolve_left (hv q hq.1)
    exact hp v p q hp'.1 hq.1 (e1.trans e2.symm)
  · have e1 : c v p = a := hp'.2.resolve_right (hv p hp'.1)
    have e2 : c v q = a := hq.2.resolve_right (hv q hq.1)
    exact hp v p q hp'.1 hq.1 (e1.trans e2.symm)

lemma twoColGraph_degree_le_two {V α : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (c : V → V → α) (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) (a b : α)
    [DecidableRel (twoColGraph H c hs a b).Adj] (v : V) :
    (twoColGraph H c hs a b).degree v ≤ 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hsub : (twoColGraph H c hs a b).neighborFinset v ⊆
      (Finset.univ.filter (fun p => H.Adj v p ∧ c v p = a)) ∪
      (Finset.univ.filter (fun p => H.Adj v p ∧ c v p = b)) := by
    intro p hp'
    rw [mem_neighborFinset] at hp'
    simp only [twoColGraph] at hp'
    rcases hp'.2 with h | h <;> simp [hp'.1, h]
  have h1 : (Finset.univ.filter (fun p => H.Adj v p ∧ c v p = a)).card ≤ 1 := by
    rw [Finset.card_le_one]; intro p hp' q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq
    exact hp v p q hp'.1 hq.1 (hp'.2.trans hq.2.symm)
  have h2 : (Finset.univ.filter (fun p => H.Adj v p ∧ c v p = b)).card ≤ 1 := by
    rw [Finset.card_le_one]; intro p hp' q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' hq
    exact hp v p q hp'.1 hq.1 (hp'.2.trans hq.2.symm)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma fan_bound {V α : Type*} [Fintype V] {H : SimpleGraph V} {c : V → V → α} {w y : V}
    {f : ℕ → V} {j : ℕ} (hf : IsFan H c w y f j) : j < Fintype.card V := by
  classical
  have : (Finset.range (j + 1)).card ≤ (Finset.univ : Finset V).card :=
    Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
      (fun i hi i' hi' e => hf.inj i i' (by simp at hi; omega) (by simp at hi'; omega) e)
  simp at this; omega

/-- Vizing's fan lemma with (at most) one "bad" neighbour `z` of `w` that may miss no colour.
Either the colouring extends to `wy`, or `z` is a neighbour of `w` and after a fan shift the
uncoloured edge is `wz`. -/
theorem fan_lemma {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α] (H : SimpleGraph V)
    (c : V → V → α) (hs : ∀ x y, c x y = c y x) (hp : ProperOn H c) {w y z : V}
    (hwy : ¬ H.Adj w y) (hne : w ≠ y) (a : α) (ha : Miss H c w a)
    (hmiss : ∀ v, (v = y ∨ (H.Adj w v ∧ v ≠ z)) → ∃ γ, Miss H c v γ) :
    (∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧ ProperOn (H ⊔ edge w y) c') ∨
    (H.Adj w z ∧ ∃ c' : V → V → α, (∀ x y, c' x y = c' y x) ∧
      ProperOn ((H ⊔ edge w y).deleteEdges {s(w, z)}) c') := by
  classical
  let P : ℕ → Prop := fun j => ∃ f, IsFan H c w y f j ∧ ∀ i, 1 ≤ i → i ≤ j → f i ≠ z
  have hP0 : P 0 := ⟨fun _ => y, ⟨rfl, fun i h1 h2 => by omega, fun i i' h1 h2 _ => by omega,
    fun i h1 h2 => by omega⟩, fun i h1 h2 => by omega⟩
  let K := Nat.findGreatest P (Fintype.card V)
  have hPK : P K := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ¬ P (K + 1) := by
    intro h
    obtain ⟨f, hf, hfz'⟩ := h
    have hb := fan_bound hf
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self K) (by omega) ⟨f, hf, hfz'⟩
  obtain ⟨f, hf, hfz⟩ := hPK
  have hfw : ∀ i, i ≤ K → f i ≠ w := by
    intro i hi h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hf.zero] at h; exact hne h.symm
    · exact H.loopless.irrefl w (h ▸ hf.adj i hpos hi)
  -- case 1: some fan vertex misses a
  by_cases h1 : ∃ i, i ≤ K ∧ Miss H c (f i) a
  · obtain ⟨i, hi, hm⟩ := h1
    exact Or.inl (shift_close H c hs hp hwy hne (hf.init hi) a ha hm)
  push Not at h1
  obtain ⟨β, hβ⟩ : ∃ β, Miss H c (f K) β := by
    apply hmiss
    rcases Nat.eq_zero_or_pos K with h | h
    · left; rw [h, hf.zero]
    · right; exact ⟨hf.adj K h le_rfl, hfz K h le_rfl⟩
  -- case 2: β missing at w
  by_cases h2 : Miss H c w β
  · exact Or.inl (shift_close H c hs hp hwy hne hf β h2 hβ)
  obtain ⟨u, hu, hcu⟩ : ∃ u, H.Adj w u ∧ c w u = β := by
    by_contra h; push Not at h; exact h2 h
  -- extending the fan by u
  have hext : (∀ i, i ≤ K → f i ≠ u) →
      IsFan H c w y (fun i => if i = K + 1 then u else f i) (K + 1) := by
    intro hfu
    refine ⟨by simp [hf.zero], fun i h1 h2 => ?_, fun i i' h1 h2 e => ?_, fun i h1 h2 => ?_⟩
    · by_cases hi : i = K + 1
      · simp only [hi, if_true]; exact hu
      · simp only [hi, if_false]; exact hf.adj i h1 (by omega)
    · by_cases hi : i = K + 1 <;> by_cases hi' : i' = K + 1
      · omega
      · simp only [hi, hi', if_true, if_false] at e; exact absurd e.symm (hfu i' (by omega))
      · simp only [hi, hi', if_true, if_false] at e; exact absurd e (hfu i (by omega))
      · simp only [hi, hi', if_false] at e; exact hf.inj i i' (by omega) (by omega) e
    · by_cases hi : i = K + 1
      · subst hi
        simp only [if_true, Nat.add_sub_cancel, show K ≠ K + 1 by omega, if_false, hcu]
        exact hβ
      · have : i - 1 ≠ K + 1 := by omega
        simp only [hi, this, if_false]
        exact hf.miss i h1 (by omega)
  by_cases hfu : ∀ i, i ≤ K → f i ≠ u
  · by_cases huz : u = z
    · -- case 3: the bad vertex
      subst huz
      right
      refine ⟨hu, ?_⟩
      obtain ⟨c', hs', hp', -⟩ := shift_open H c hs hp hwy hne (hext hfu)
      exact ⟨c', hs', by simpa using hp'⟩
    · -- case 5: the fan was not maximal
      exfalso
      apply hmax
      refine ⟨_, hext hfu, fun i h1 h2 => ?_⟩
      by_cases hi : i = K + 1
      · simp only [hi, if_true]; exact huz
      · simp only [hi, if_false]; exact hfz i h1 (by omega)
  -- case 4: u = f j is in the fan: Kempe chain
  push Not at hfu
  obtain ⟨j, hjK, hju⟩ := hfu
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, hf.zero] at hju; exact absurd (hju ▸ hu) hwy
    · exact h
  have hab : a ≠ β := fun h => ha u hu (hcu.trans h.symm)
  have hmj : Miss H c (f (j - 1)) β := by rw [← hcu, ← hju]; exact hf.miss j hj1 hjK
  let Kg := twoColGraph H c hs a β
  have hKdeg := twoColGraph_degree_le_two H c hs hp a β
  have hdw : Kg.degree w ≤ 1 := twoColGraph_degree_le_one H c hs hp a β w (Or.inl ha)
  have hdj : Kg.degree (f (j - 1)) ≤ 1 := twoColGraph_degree_le_one H c hs hp a β _ (Or.inr hmj)
  have hdK : Kg.degree (f K) ≤ 1 := twoColGraph_degree_le_one H c hs hp a β _ (Or.inr hβ)
  have hne1 : w ≠ f (j - 1) := fun h => hfw (j - 1) (by omega) h.symm
  have hne2 : w ≠ f K := fun h => hfw K le_rfl h.symm
  have hne3 : f (j - 1) ≠ f K := fun h => by have := hf.inj _ _ (by omega) le_rfl h; omega
  -- closedness of reachability sets
  have hclosed : ∀ x : V, ∀ v u, v ∈ {v | Kg.Reachable x v} → H.Adj v u → (c v u = a ∨ c v u = β) →
      u ∈ {v | Kg.Reachable x v} := by
    intro x v u hv h1 h2
    exact Reachable.trans hv (Adj.reachable (show Kg.Adj v u from ⟨h1, h2⟩))
  -- colours of fan edges other than j avoid a and β
  have hcol : ∀ i, 1 ≤ i → i ≤ K → i ≠ j → c w (f i) ≠ a ∧ c w (f i) ≠ β := by
    intro i h1 h2 hij
    refine ⟨ha _ (hf.adj i h1 h2), fun e => hij ?_⟩
    have := hp w _ _ (hf.adj i h1 h2) hu (e.trans hcu.symm)
    exact hf.inj i j h2 hjK (this.trans hju.symm)
  left
  by_cases hr : Kg.Reachable w (f (j - 1))
  · -- swap the chain at f K
    have hr2 : ¬ Kg.Reachable w (f K) := fun h =>
      three_ends Kg hKdeg hne1 hne2 hne3 hdw hdj hdK hr h
    let S := {v | Kg.Reachable (f K) v}
    obtain ⟨c'', hs'', hp'', hout, hmo, hmi⟩ := kempe_swap H c hs hp a β S (hclosed (f K))
    have hwS : w ∉ S := fun h => hr2 h.symm
    have hjS : f (j - 1) ∉ S := fun h => hr2 (hr.trans h.symm)
    have hKS : f K ∈ S := Reachable.refl _
    have hf'' : IsFan H c'' w y f K := by
      refine ⟨hf.zero, hf.adj, hf.inj, fun i h1 h2 => ?_⟩
      rw [hout w _ hwS]
      by_cases hij : i = j
      · subst hij; exact (hmo _ hjS _).2 (hf.miss i h1 h2)
      · obtain ⟨n1, n2⟩ := hcol i h1 h2 hij
        by_cases hS : f (i - 1) ∈ S
        · rw [hmi _ hS, Equiv.swap_apply_of_ne_of_ne n1 n2]; exact hf.miss i h1 h2
        · exact (hmo _ hS _).2 (hf.miss i h1 h2)
    refine shift_close H c'' hs'' hp'' hwy hne hf'' a ((hmo w hwS a).2 ha) ?_
    rw [hmi _ hKS, Equiv.swap_apply_left]; exact hβ
  · -- swap the chain at f (j - 1)
    let S := {v | Kg.Reachable (f (j - 1)) v}
    obtain ⟨c'', hs'', hp'', hout, hmo, hmi⟩ := kempe_swap H c hs hp a β S (hclosed (f (j - 1)))
    have hwS : w ∉ S := fun h => hr h.symm
    have hjS : f (j - 1) ∈ S := Reachable.refl _
    have hf'' : IsFan H c'' w y f (j - 1) := by
      refine ⟨hf.zero, fun i h1 h2 => hf.adj i h1 (by omega),
        fun i i' h1 h2 e => hf.inj i i' (by omega) (by omega) e, fun i h1 h2 => ?_⟩
      rw [hout w _ hwS]
      obtain ⟨n1, n2⟩ := hcol i h1 (by omega) (by omega)
      by_cases hS : f (i - 1) ∈ S
      · rw [hmi _ hS, Equiv.swap_apply_of_ne_of_ne n1 n2]; exact hf.miss i h1 (by omega)
      · exact (hmo _ hS _).2 (hf.miss i h1 (by omega))
    refine shift_close H c'' hs'' hp'' hwy hne hf'' a ((hmo w hwS a).2 ha) ?_
    rw [hmi _ hjS, Equiv.swap_apply_left]; exact hmj

end OMA.H1
-- ===== VPivot =====
-- depends on LemmasKempe, LemmasFan, LemmasVizing; assembled by build_all.sh
/-!
Graph-level forms of the fan lemma (CH Lemma 1) and the sequential edge-adding lemma.
`Colorable D G` : `G` has a proper `D`-edge-colouring, as a symmetric pair function.
-/
namespace OMA.H1

open SimpleGraph

def Colorable {V : Type*} (D : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ c : V → V → Fin D, (∀ x y, c x y = c y x) ∧ ProperOn G c

lemma Colorable.mono {V : Type*} {D : ℕ} {G G' : SimpleGraph V} (h : Colorable D G)
    (hle : ∀ a b, G'.Adj a b → G.Adj a b) : Colorable D G' :=
  let ⟨c, hs, hp⟩ := h; ⟨c, hs, hp.mono hle⟩

lemma degree_le_of_sub {V : Type*} [Fintype V] {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (hle : ∀ a b, G'.Adj a b → G.Adj a b) (v : V) :
    G'.degree v ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card (fun u hu => by
    rw [mem_neighborFinset] at hu ⊢; exact hle _ _ hu)

lemma degree_lt_of_sub {V : Type*} [Fintype V] {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (hle : ∀ a b, G'.Adj a b → G.Adj a b) {v u : V} (h1 : G.Adj v u)
    (h2 : ¬ G'.Adj v u) : G'.degree v < G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_lt_card ⟨fun x hx => by rw [mem_neighborFinset] at hx ⊢; exact hle _ _ hx,
    fun h => h2 ?_⟩
  have := h ((mem_neighborFinset _ _ _).2 h1)
  rwa [mem_neighborFinset] at this

/-- CH Lemma 1 (edge form) / Vizing fan argument. -/
theorem colorable_of_pivot {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) {w y : V} (hwy : G.Adj w y)
    (hstar : ∀ a b, G.Adj w a → G.Adj w b → G.degree a = D → G.degree b = D → a = b)
    (hC : Colorable D (G.deleteEdges {s(w, y)})) : Colorable D G := by
  classical
  obtain ⟨c, hs, hp⟩ := hC
  set H := G.deleteEdges {s(w, y)}
  have hHG : ∀ a b, H.Adj a b → G.Adj a b := fun a b h => h.1
  have hne : w ≠ y := G.ne_of_adj hwy
  have hHwy : ¬ H.Adj w y := by simp [H]
  have hback : ∀ (H' : SimpleGraph V) (x : V), (∀ a b, G.Adj a b → ¬ (s(a, b) = s(w, x)) →
      H'.Adj a b) → G.Adj w x → ∀ a b, G.Adj a b → (H' ⊔ edge w x).Adj a b := by
    intro H' x h hx a b hab
    by_cases e : s(a, b) = s(w, x)
    · right
      rw [edge_adj]
      refine ⟨?_, G.ne_of_adj hab⟩
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · left; exact h a b hab e
  have hdw : H.degree w < D := (degree_lt_of_sub hHG hwy hHwy).trans_le (hD w)
  have hdy : H.degree y < D := (degree_lt_of_sub hHG hwy.symm (fun h => hHwy h.symm)).trans_le (hD y)
  obtain ⟨a, ha⟩ := exists_miss_of_degree_lt H c w hdw
  by_cases hz : ∃ z, G.Adj w z ∧ z ≠ y ∧ G.degree z = D
  · obtain ⟨z, hwz, hzy, hzD⟩ := hz
    have hmiss : ∀ v, (v = y ∨ (H.Adj w v ∧ v ≠ z)) → ∃ γ, Miss H c v γ := by
      rintro v (rfl | ⟨h1, h2⟩)
      · exact exists_miss_of_degree_lt H c v hdy
      · apply exists_miss_of_degree_lt H c v
        have : G.degree v ≠ D := fun e => h2 (hstar v z (hHG _ _ h1) hwz e hzD)
        exact (degree_le_of_sub hHG v).trans_lt (lt_of_le_of_ne (hD v) this)
    rcases fan_lemma H c hs hp hHwy hne a ha hmiss with ⟨c', hs', hp'⟩ | ⟨-, c', hs', hp'⟩
    · exact ⟨c', hs', hp'.mono (hback H y (fun a b h e => ⟨h, fun h' => e (Set.mem_singleton_iff.1 ((fromEdgeSet_adj _).1 h').1)⟩) hwy)⟩
    · -- the uncoloured edge is now wz
      set H' := (H ⊔ edge w y).deleteEdges {s(w, z)}
      let _ : DecidableRel H'.Adj := Classical.decRel _
      have hH'adj : ∀ a b, H'.Adj a b ↔ G.Adj a b ∧ ¬ s(a, b) = s(w, z) := by
        intro a b
        simp only [H', H, deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1 | ⟨h1, h1'⟩, h2⟩
          · exact ⟨h1.1, h2⟩
          · refine ⟨?_, h2⟩
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hwy
            · exact hwy.symm
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_cases e : s(a, b) = s(w, y)
          · right
            refine ⟨?_, G.ne_of_adj h1⟩
            rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Or.inl ⟨e1, e2⟩
            · exact Or.inr ⟨e1, e2⟩
          · exact Or.inl ⟨h1, e⟩
      have hH'G : ∀ a b, H'.Adj a b → G.Adj a b := fun a b h => ((hH'adj a b).1 h).1
      have hH'wz : ¬ H'.Adj w z := fun h => ((hH'adj w z).1 h).2 rfl
      have hwz' : w ≠ z := G.ne_of_adj hwz
      have hdw' : H'.degree w < D := (degree_lt_of_sub hH'G hwz hH'wz).trans_le (hD w)
      have hdz' : H'.degree z < D :=
        (degree_lt_of_sub hH'G hwz.symm (fun h => hH'wz h.symm)).trans_le (hD z)
      obtain ⟨a', ha'⟩ := exists_miss_of_degree_lt H' c' w hdw'
      have hmiss' : ∀ v, (v = z ∨ (H'.Adj w v ∧ v ≠ z)) → ∃ γ, Miss H' c' v γ := by
        rintro v (rfl | ⟨h1, h2⟩)
        · exact exists_miss_of_degree_lt H' c' v hdz'
        · apply exists_miss_of_degree_lt H' c' v
          have : G.degree v ≠ D := fun e => h2 (hstar v z (hH'G _ _ h1) hwz e hzD)
          exact (degree_le_of_sub hH'G v).trans_lt (lt_of_le_of_ne (hD v) this)
      rcases fan_lemma H' c' hs' hp' hH'wz hwz' a' ha' hmiss' with ⟨c'', hs'', hp''⟩ | ⟨h, -⟩
      · exact ⟨c'', hs'', hp''.mono (hback H' z (fun a b h e => (hH'adj a b).2 ⟨h, e⟩) hwz)⟩
      · exact absurd h hH'wz
  · push Not at hz
    have hmiss : ∀ v, (v = y ∨ (H.Adj w v ∧ v ≠ y)) → ∃ γ, Miss H c v γ := by
      rintro v (rfl | ⟨h1, h2⟩)
      · exact exists_miss_of_degree_lt H c v hdy
      · apply exists_miss_of_degree_lt H c v
        exact (degree_le_of_sub hHG v).trans_lt (lt_of_le_of_ne (hD v) (hz v (hHG _ _ h1) h2))
    rcases fan_lemma H c hs hp hHwy hne a ha hmiss with ⟨c', hs', hp'⟩ | ⟨h, -⟩
    · exact ⟨c', hs', hp'.mono (hback H y (fun a b h e => ⟨h, fun h' => e (Set.mem_singleton_iff.1 ((fromEdgeSet_adj _).1 h').1)⟩) hwy)⟩
    · exact absurd h hHwy

end OMA.H1
-- ===== VThm =====
namespace OMA.H1
open SimpleGraph
theorem colorable_of_independent_core {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ} (hD0 : 0 < D) :
    ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj], G.edgeFinset.card = n →
      (∀ v, G.degree v ≤ D) → (∀ a b, G.Adj a b → G.degree a = D → G.degree b = D → False) →
      Colorable D G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ hn hD hind
  classical
  by_cases hE : ∃ a b, G.Adj a b
  · -- choose an edge at a vertex of degree D if possible
    obtain ⟨a, b, hab, hpiv⟩ : ∃ a b, G.Adj a b ∧
        ∀ x, G.Adj a x → G.degree x = D → False := by
      by_cases hM : ∃ a b, G.Adj a b ∧ G.degree a = D
      · obtain ⟨a, b, hab, ha⟩ := hM
        exact ⟨a, b, hab, fun x hx hxD => hind a x hx ha hxD⟩
      · push Not at hM
        obtain ⟨a, b, hab⟩ := hE
        exact ⟨a, b, hab, fun x hx hxD => hM x a hx.symm hxD⟩
    let G' := G.deleteEdges {s(a, b)}
    have hG'G : ∀ p q, G'.Adj p q → G.Adj p q := fun p q h => h.1
    have hlt : G'.edgeFinset.card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun e he => ?_, fun h => ?_⟩
      · rw [mem_edgeFinset] at he ⊢
        exact edgeSet_mono (deleteEdges_le _) he
      · have : s(a, b) ∈ G'.edgeFinset := h (by rw [mem_edgeFinset]; exact hab)
        rw [mem_edgeFinset] at this
        simp [G'] at this
    have hdeg : ∀ v, G'.degree v ≤ G.degree v := degree_le_of_sub hG'G
    have hC : Colorable D G' := ih _ hlt G' rfl (fun v => (hdeg v).trans (hD v))
      (fun p q h hp hq => hind p q (hG'G p q h) (le_antisymm (hD p) (hp ▸ hdeg p))
        (le_antisymm (hD q) (hq ▸ hdeg q)))
    exact colorable_of_pivot G hD hab (fun x y hx _ hxD _ => (hpiv x hx hxD).elim) hC
  · push Not at hE
    exact ⟨fun _ _ => ⟨0, hD0⟩, fun _ _ => rfl, fun v a _ h => absurd h (hE v a)⟩

end OMA.H1

namespace OMA.P_mo_330784

open SimpleGraph
open scoped Classical

theorem exists_exception_class {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set G.edgeSet) :
    ∃ T : Set G.edgeSet, S ⊆ T ∧
      (∀ e ∈ T, ∀ f ∈ T, G.lineGraph.Adj e f → e ∈ S ∧ f ∈ S) ∧
      (let H := G.deleteEdges (Subtype.val '' T)
       ∀ a b, H.Adj a b → H.degree a = G.maxDegree → H.degree b = G.maxDegree → False) := by
  classical
  let candidates : Set (Set G.edgeSet) := {T | S ⊆ T ∧
    ∀ e ∈ T, ∀ f ∈ T, G.lineGraph.Adj e f → e ∈ S ∧ f ∈ S}
  have hS : S ∈ candidates := ⟨fun _ h => h, fun _ he _ hf _ => ⟨he, hf⟩⟩
  obtain ⟨T, hT, maximal⟩ := candidates.toFinite.exists_maximal ⟨S, hS⟩
  refine ⟨T, hT.1, hT.2, ?_⟩
  let H := G.deleteEdges (Subtype.val '' T)
  have hle : H ≤ G := SimpleGraph.deleteEdges_le _
  have misses {x : V} (hx : H.degree x = G.maxDegree) (f : G.edgeSet) (hf : f ∈ T) :
      x ∉ (f : Sym2 V) := by
    intro hxf
    obtain ⟨y, hfy⟩ := Sym2.mem_iff_exists.mp hxf
    have hxy : G.Adj x y := by
      have h := f.property
      rwa [hfy] at h
    have hsub : H.neighborFinset x ⊆ G.neighborFinset x := by
      intro z hz
      exact (G.mem_neighborFinset _ _).mpr (hle ((H.mem_neighborFinset _ _).mp hz))
    have hy : y ∉ H.neighborFinset x := by
      intro h
      exact (SimpleGraph.deleteEdges_adj.mp ((H.mem_neighborFinset _ _).mp h)).2 ⟨f, hf, hfy⟩
    have hstrict : H.neighborFinset x ⊂ G.neighborFinset x :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hy (heq ▸ (G.mem_neighborFinset _ _).mpr hxy)⟩
    have hlt : H.degree x < G.degree x := Finset.card_lt_card hstrict
    exact (not_lt_of_ge (G.degree_le_maxDegree x)) (hx ▸ hlt)
  change ∀ (a b : V), H.Adj a b → H.degree a = G.maxDegree → H.degree b = G.maxDegree → False
  intro a b hab ha hb
  have hG : G.Adj a b := hle hab
  let e : G.edgeSet := ⟨s(a, b), hG⟩
  have far (f : G.edgeSet) (hf : f ∈ T) : ¬G.lineGraph.Adj e f := by
    intro haf
    obtain ⟨_, x, hxe, hxf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp haf
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact misses ha f hf hxf
    · exact misses hb f hf hxf
  have hins : insert e T ∈ candidates := by
    refine ⟨hT.1.trans (Set.subset_insert _ _), ?_⟩
    intro f hf g hg hfg
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact (hfg.ne rfl).elim
      · exact (far _ hg hfg).elim
    · rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact (far _ hf hfg.symm).elim
      · exact hT.2 f hf g hg hfg
  have heT : e ∈ T := maximal hins (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact (SimpleGraph.deleteEdges_adj.mp hab).2 ⟨e, heT, rfl⟩

end OMA.P_mo_330784

namespace Skywardeyes.EdgeColor

open SimpleGraph

private theorem assemble {V : Type} (G : SimpleGraph V) (S T : Set G.edgeSet)
    (hST : S ⊆ T)
    (hT : ∀ e ∈ T, ∀ f ∈ T, G.lineGraph.Adj e f → e ∈ S ∧ f ∈ S)
    {D : ℕ} (c : V → V → Fin D) (hsym : ∀ x y, c x y = c y x)
    (hp : ∀ v a b, (G.deleteEdges (Subtype.val '' T)).Adj v a →
      (G.deleteEdges (Subtype.val '' T)).Adj v b → c v a = c v b → a = b) :
    ∃ col : G.edgeSet → Fin (D + 1), OMA.S_mo_330784.AlmostProper G S col := by
  classical
  let liftColor : Sym2 V → Fin D := Sym2.lift ⟨c, hsym⟩
  let col (e : G.edgeSet) : Fin (D + 1) :=
    if e ∈ T then Fin.last D else (liftColor e.val).castSucc
  refine ⟨col, ?_, ?_⟩
  · intro e f hadj forbidden eqcol
    by_cases he : e ∈ T <;> by_cases hf : f ∈ T
    · exact forbidden (hT e he f hf hadj)
    · apply Fin.castSucc_ne_last (liftColor f.val)
      simpa [col, he, hf] using eqcol.symm
    · apply Fin.castSucc_ne_last (liftColor e.val)
      simpa [col, he, hf] using eqcol
    · have same : liftColor e.val = liftColor f.val := by simpa [col, he, hf] using eqcol
      obtain ⟨hne, v, hve, hvf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hve
      obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hvf
      have retained (g : G.edgeSet) (hg : g ∉ T) (p q : V) (h : g.val = s(p, q)) :
          (G.deleteEdges (Subtype.val '' T)).Adj p q := by
        apply SimpleGraph.deleteEdges_adj.mpr
        refine ⟨G.mem_edgeSet.mp (h ▸ g.property), ?_⟩
        rintro ⟨g', hg', h'⟩
        exact hg ((Subtype.ext (h'.trans h.symm) : g' = g) ▸ hg')
      rw [ha, hb] at same
      have hab := hp v a b (retained e he v a ha) (retained f hf v b hb) same
      exact hne (Subtype.ext (by rw [ha, hb, hab]))
  · intro e he f hf
    simp [col, hST he, hST hf]

end Skywardeyes.EdgeColor

namespace Skywardeyes.EdgeColor

open SimpleGraph
open scoped Classical

private theorem prescribedColor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set G.edgeSet)
    (v : V) (e : G.edgeSet) (hv : v ∈ (e : Sym2 V)) :
    ∃ col : G.edgeSet → Fin (G.maxDegree + 1), OMA.S_mo_330784.AlmostProper G S col := by
  classical
  obtain ⟨w, he⟩ := Sym2.mem_iff_exists.mp hv
  have hadj : G.Adj v w := G.mem_edgeSet.mp (he ▸ e.property)
  have hpos : 0 < G.maxDegree := hadj.degree_pos_left.trans_le (G.degree_le_maxDegree v)
  obtain ⟨T, hST, hT, hind⟩ := OMA.P_mo_330784.exists_exception_class G S
  let H := G.deleteEdges (Subtype.val '' T)
  have hbound (x : V) : H.degree x ≤ G.maxDegree :=
    (H.degree_le_of_le (SimpleGraph.deleteEdges_le _)).trans (G.degree_le_maxDegree x)
  obtain ⟨c, hsym, hp⟩ := OMA.H1.colorable_of_independent_core hpos _ H rfl hbound hind
  exact assemble G S T hST hT c hsym hp

end Skywardeyes.EdgeColor

theorem OMA.solution : type_of% @OMA.S_mo_330784.main := by
  constructor
  · intro V _ _ G _ k hk _ v a b _ hva _
    subst k
    exact Skywardeyes.EdgeColor.prescribedColor G {a, b} v a hva
  · intro V _ _ G _ k hk _ v a b c _ _ _ hva _ _
    subst k
    exact Skywardeyes.EdgeColor.prescribedColor G {a, b, c} v a hva

import OMAStatements.S_mo_446791

/-!
# A disproof of the linear bound for trapezoid-free cyclic triples

Proof by Skywardeyes with OpenAI Codex. The statement is due to mradon1337.
The two coordinate patterns adapt Proposition 5.2 of Cohn–Kleinberg–Szegedy–Umans
(FOCS 2005). Admissibility and products follow Pratt, ITCS 2024, Propositions 18 and 20.
Pairwise coprime coordinate orders allow the gain to accumulate in a cyclic group.
-/

namespace Trap446

structure Triple (G : Type*) where
  A : Set G
  B : Set G
  C : Set G

variable {G : Type*} [AddCommGroup G]

def Side (A B C : Set G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ C,
    -(a+c) ∈ B → -(b+c) ∈ A → -(a+d) ∈ B → -(b+d) ∈ A → c = d

def Good (T : Triple G) : Prop :=
  Side T.A T.B T.C ∧ Side T.B T.C T.A ∧ Side T.C T.A T.B

def Solutions (T : Triple G) :=
  {s : G × G × G // s.1 ∈ T.A ∧ s.2.1 ∈ T.B ∧ s.2.2 ∈ T.C ∧ s.1 + s.2.1 + s.2.2 = 0}

variable (U V W : Type*) [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

private def xy : Set (U × V × W) := {x | x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 = 0}
private def yz : Set (U × V × W) := {x | x.1 = 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0}
private def zx : Set (U × V × W) := {x | x.1 ≠ 0 ∧ x.2.1 = 0 ∧ x.2.2 ≠ 0}

def block : Triple (U × V × W) :=
  ⟨xy U V W ∪ yz U V W, yz U V W ∪ zx U V W, zx U V W ∪ xy U V W⟩

private theorem masks (a b c : U × V × W)
    (ha : a ∈ (block U V W).A) (hb : b ∈ (block U V W).B)
    (hc : c ∈ (block U V W).C) (h : a+b+c=0) :
    (a ∈ xy U V W ∧ b ∈ yz U V W ∧ c ∈ zx U V W) ∨
    (a ∈ yz U V W ∧ b ∈ zx U V W ∧ c ∈ xy U V W) := by
  obtain ⟨ax,ay,az⟩ := a
  obtain ⟨bx,by_,bz⟩ := b
  obtain ⟨cx,cy,cz⟩ := c
  rcases ha with h₁|h₁ <;> rcases hb with h₂|h₂ <;> rcases hc with h₃|h₃ <;>
    simp_all [xy, yz, zx, Prod.ext_iff]

set_option maxHeartbeats 1200000 in
theorem block_good : Good (block U V W) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rintro ⟨ax,ay,az⟩ ha ⟨bx,by_,bz⟩ hb ⟨cx,cy,cz⟩ hc ⟨dx,dy,dz⟩ hd h₁ h₂ h₃ h₄ <;>
    simp [block,xy,yz,zx,Prod.ext_iff] at * <;>
    grind

private abbrev NZ (D : Type*) [Zero D] := {x : D // x ≠ 0}

private def realize : Bool × NZ U × NZ V × NZ W → Solutions (block U V W)
  | (false, ⟨x,hx⟩, ⟨y,hy⟩, ⟨z,hz⟩) =>
    ⟨((x,y,0), (0,-y,z), (-x,0,-z)), by simp [block,xy,yz,zx,hx,hy,hz,Prod.ext_iff]⟩
  | (true, ⟨x,hx⟩, ⟨y,hy⟩, ⟨z,hz⟩) =>
    ⟨((0,y,z), (x,0,-z), (-x,-y,0)), by simp [block,xy,yz,zx,hx,hy,hz,Prod.ext_iff]⟩

private theorem realize_inj : Function.Injective (realize U V W) := by
  rintro ⟨i,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ ⟨j,⟨x',hx'⟩,⟨y',hy'⟩,⟨z',hz'⟩⟩ h
  have e := congrArg Subtype.val h
  clear h
  cases i <;> cases j <;> simp [realize] at e ⊢ <;> grind

private theorem realize_surj : Function.Surjective (realize U V W) := by
  rintro ⟨⟨⟨ax,ay,az⟩,⟨bx,by_,bz⟩,⟨cx,cy,cz⟩⟩,ha,hb,hc,hs⟩
  rcases masks U V W _ _ _ ha hb hc hs with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
    simp [xy, yz, zx] at h₁ h₂ h₃ <;>
    change ((ax+bx+cx, ay+by_+cy, az+bz+cz) : U × V × W) = (0,0,0) at hs <;>
    simp only [Prod.mk.injEq] at hs
  · refine ⟨(false,⟨ax,h₁.1⟩,⟨ay,h₁.2.1⟩,⟨bz,h₂.2.2⟩), ?_⟩
    apply Subtype.ext
    simp_all [realize, Prod.ext_iff, add_eq_zero_iff_eq_neg, neg_eq_iff_eq_neg]
  · refine ⟨(true,⟨bx,h₂.1⟩,⟨ay,h₁.2.1⟩,⟨az,h₁.2.2⟩), ?_⟩
    apply Subtype.ext
    simp_all [realize, Prod.ext_iff, add_eq_zero_iff_eq_neg, neg_eq_iff_eq_neg]

private theorem nonzero_card (D : Type*) [Zero D] [Finite D] :
    Nat.card (NZ D) = Nat.card D - 1 := by
  classical
  let := Fintype.ofFinite D
  simp [Nat.card_eq_fintype_card, NZ, Fintype.card_subtype_compl]

theorem block_card [Finite U] [Finite V] [Finite W] :
    Nat.card (Solutions (block U V W)) =
      2 * (Nat.card U - 1) * (Nat.card V - 1) * (Nat.card W - 1) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨realize_inj U V W, realize_surj U V W⟩)]
  simp [Nat.card_prod, nonzero_card, Nat.mul_assoc]

end Trap446

namespace Trap446
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def product (S : Triple G) (T : Triple H) : Triple (G × H) :=
  ⟨S.A ×ˢ T.A, S.B ×ˢ T.B, S.C ×ˢ T.C⟩

private theorem side_prod {A B C : Set G} {A' B' C' : Set H}
    (h : Side A B C) (h' : Side A' B' C') :
    Side (A ×ˢ A') (B ×ˢ B') (C ×ˢ C') := by
  intro a ha b hb c hc d hd h₁ h₂ h₃ h₄
  exact Prod.ext (h _ ha.1 _ hb.1 _ hc.1 _ hd.1 h₁.1 h₂.1 h₃.1 h₄.1)
    (h' _ ha.2 _ hb.2 _ hc.2 _ hd.2 h₁.2 h₂.2 h₃.2 h₄.2)

theorem good_prod {S : Triple G} {T : Triple H} (hs : Good S) (ht : Good T) :
    Good (product S T) :=
  ⟨side_prod hs.1 ht.1, side_prod hs.2.1 ht.2.1, side_prod hs.2.2 ht.2.2⟩

private def solProd (S : Triple G) (T : Triple H) :
    Solutions (product S T) ≃ Solutions S × Solutions T where
  toFun := fun ⟨(a,b,c), ha,hb,hc,h⟩ =>
    (⟨(a.1,b.1,c.1), ha.1,hb.1,hc.1,congrArg Prod.fst h⟩,
     ⟨(a.2,b.2,c.2), ha.2,hb.2,hc.2,congrArg Prod.snd h⟩)
  invFun := fun (⟨(a,b,c),ha,hb,hc,h⟩, ⟨(a',b',c'),ha',hb',hc',h'⟩) =>
    ⟨((a,a'),(b,b'),(c,c')),⟨ha,ha'⟩,⟨hb,hb'⟩,⟨hc,hc'⟩,Prod.ext h h'⟩
  left_inv := by rintro ⟨⟨a,b,c⟩,_,_,_,_⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,b,c⟩,_,_,_,_⟩,⟨⟨d,e,f⟩,_,_,_,_⟩⟩; rfl

theorem card_prod (S : Triple G) (T : Triple H) :
    Nat.card (Solutions (product S T)) = Nat.card (Solutions S) * Nat.card (Solutions T) := by
  rw [Nat.card_congr (solProd S T), Nat.card_prod]

def pull (e : H ≃+ G) (T : Triple G) : Triple H :=
  ⟨e ⁻¹' T.A,e ⁻¹' T.B,e ⁻¹' T.C⟩

private theorem side_pull (e : H ≃+ G) {A B C : Set G} (h : Side A B C) :
    Side (e ⁻¹' A) (e ⁻¹' B) (e ⁻¹' C) := by
  intro a ha b hb c hc d hd h₁ h₂ h₃ h₄
  apply e.injective
  simp only [Set.mem_preimage, map_neg, map_add] at h₁ h₂ h₃ h₄
  exact h _ ha _ hb _ hc _ hd h₁ h₂ h₃ h₄

theorem good_pull (e : H ≃+ G) {T : Triple G} (h : Good T) : Good (pull e T) :=
  ⟨side_pull e h.1, side_pull e h.2.1, side_pull e h.2.2⟩

private def solPull (e : H ≃+ G) (T : Triple G) : Solutions (pull e T) ≃ Solutions T where
  toFun := fun ⟨(a,b,c),ha,hb,hc,h⟩ =>
    ⟨(e a,e b,e c),ha,hb,hc,by simpa using congrArg e h⟩
  invFun := fun ⟨(a,b,c),ha,hb,hc,h⟩ =>
    ⟨(e.symm a,e.symm b,e.symm c), by simpa [pull] using ha, by simpa [pull] using hb,
       by simpa [pull] using hc, by simpa using congrArg e.symm h⟩
  left_inv := by rintro ⟨⟨a,b,c⟩,_,_,_,_⟩; apply Subtype.ext; simp
  right_inv := by rintro ⟨⟨a,b,c⟩,_,_,_,_⟩; apply Subtype.ext; simp

theorem card_pull (e : H ≃+ G) (T : Triple G) :
    Nat.card (Solutions (pull e T)) = Nat.card (Solutions T) := Nat.card_congr (solPull e T)

private theorem fresh (n : ℕ) (hn : 0 < n) : ∃ p : ℕ, 16 ≤ p ∧ n.Coprime p := by
  exact ⟨n * 16 + 1, by omega, (Nat.coprime_mul_left_add_right n 1 16).2 (by simp)⟩

private theorem gain {p q r : ℕ} (hp : 16 ≤ p) (hq : 16 ≤ q) (hr : 16 ≤ r) :
    3 * (p * (q*r)) ≤ 2 * (2*(p-1)*(q-1)*(r-1)) := by
  have hp' : 15*p ≤ 16*(p-1) := by omega
  have hq' : 15*q ≤ 16*(q-1) := by omega
  have hr' : 15*r ≤ 16*(r-1) := by omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul hp' hq') hr'
  ring_nf at h ⊢
  omega

private theorem step {n : ℕ} (hn : 0 < n) (S : Triple (ZMod n)) (hs : Good S) :
    ∃ m : ℕ, ∃ T : Triple (ZMod (n*m)), 0 < m ∧ Good T ∧
        (3 * Nat.card (Solutions S)) * m ≤ 2 * Nat.card (Solutions T) := by
  obtain ⟨p, hp, hnp⟩ := fresh n hn
  obtain ⟨q, hq, hnq⟩ := fresh (n*p) (by positivity)
  obtain ⟨r, hr, hnr⟩ := fresh ((n*p)*q) (by positivity)
  rw [Nat.coprime_mul_iff_left] at hnq
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left] at hnr
  let e₁ := (ZMod.chineseRemainder (Nat.coprime_mul_iff_right.mpr
    ⟨hnp,Nat.coprime_mul_iff_right.mpr ⟨hnq.1,hnr.1.1⟩⟩)).toAddEquiv
  let e₂ := (ZMod.chineseRemainder (Nat.coprime_mul_iff_right.mpr
    ⟨hnq.2,hnr.1.2⟩)).toAddEquiv
  let e₃ := (ZMod.chineseRemainder hnr.2).toAddEquiv
  let e := e₁.trans ((AddEquiv.refl _).prodCongr (e₂.trans ((AddEquiv.refl _).prodCongr e₃)))
  let U := block (ZMod p) (ZMod q) (ZMod r)
  have : NeZero p := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  refine ⟨p*(q*r), pull e (product S U), by positivity,
          good_pull e (good_prod hs (block_good _ _ _)), ?_⟩
  rw [card_pull,card_prod,show Nat.card (Solutions U) = _ from block_card _ _ _]
  simp only [Nat.card_zmod]
  have h := Nat.mul_le_mul_left (Nat.card (Solutions S)) (gain hp hq hr)
  nlinarith

theorem unbounded : ∀ k : ℕ, ∃ n : ℕ, ∃ T : Triple (ZMod n),
    0 < n ∧ Good T ∧ k * n < Nat.card (Solutions T) := by
  have growth : ∀ j : ℕ, ∃ n : ℕ, ∃ T : Triple (ZMod n), 0 < n ∧ Good T ∧
      (j+2)*n ≤ 2 * Nat.card (Solutions T) := by
    intro j
    induction j with
    | zero =>
      let S : Triple (ZMod 1) := ⟨Set.univ, Set.univ, Set.univ⟩
      have hs : Good S := by
        refine ⟨?_,?_,?_⟩ <;> intro a ha b hb c hc d hd h₁ h₂ h₃ h₄ <;> exact Subsingleton.elim _ _
      have member : Solutions S := ⟨(0,0,0), by simp [S]⟩
      have : Nonempty (Solutions S) := ⟨member⟩
      have : Finite (Solutions S) := by unfold Solutions; infer_instance
      exact ⟨1,S,by decide,hs,by have := Nat.card_pos (α := Solutions S); omega⟩
    | succ j ih =>
      obtain ⟨n,S,hn,hs,h⟩ := ih
      obtain ⟨m,T,hm,ht,ht'⟩ := step hn S hs
      refine ⟨n*m,T,by positivity,ht,?_⟩
      have h' := Nat.mul_le_mul_right m h
      have hlo := Nat.mul_le_mul_right m (show 2*n ≤ 2 * Nat.card (Solutions S) by nlinarith)
      nlinarith
  intro k
  obtain ⟨n,S,hn,hs,h⟩ := growth (2*k)
  exact ⟨n,S,hn,hs,by nlinarith⟩

end Trap446

namespace Trap446

open OMA.S_mo_446791
open scoped Classical

private theorem side_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) (h : Side (A : Set G) (B : Set G) (C : Set G))
    (a : G) (ha : a ∈ A) (b : G) (hb : b ∈ B) :
    (A.image (· + b) ∩ B.image (· + a) ∩ C.image (fun c => -c)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [Finset.mem_inter, Finset.mem_image] at hx hy
  obtain ⟨⟨⟨u, hu, hux⟩, ⟨v, hv, hvx⟩⟩, ⟨c, hc, rfl⟩⟩ := hx
  obtain ⟨⟨⟨p, hp, hpy⟩, ⟨q, hq, hqy⟩⟩, ⟨d, hd, rfl⟩⟩ := hy
  have invert {i j l : G} (hij : i + j = -l) : -(j + l) = i := by
    calc
      -(j + l) = -l - j := by abel
      _ = i := (eq_sub_of_add_eq hij).symm
  have eu := invert hux
  have ev := invert hvx
  have ep := invert hpy
  have eq := invert hqy
  exact congrArg Neg.neg (h a ha b hb c hc d hd (ev ▸ hv) (eu ▸ hu) (eq ▸ hq) (ep ▸ hp))

theorem good_admissible (n : ℕ) [NeZero n] (T : Triple (ZMod n)) (hT : Good T) :
    Admissible n T.A.toFinset T.B.toFinset T.C.toFinset := by
  classical
  let A := T.A.toFinset
  let B := T.B.toFinset
  let C := T.C.toFinset
  have h0 : Side (A : Set (ZMod n)) B C := by simpa [A,B,C] using hT.1
  have h1 : Side (B : Set (ZMod n)) C A := by simpa [A,B,C] using hT.2.1
  have h2 : Side (C : Set (ZMod n)) A B := by simpa [A,B,C] using hT.2.2
  refine ⟨side_bound A B C h0, ?_, ?_⟩
  · intro a ha c hc
    simpa only [Finset.inter_left_comm, Finset.inter_comm, Finset.inter_assoc] using
      side_bound C A B h2 c hc a ha
  · intro b hb c hc
    simpa only [Finset.inter_left_comm, Finset.inter_comm, Finset.inter_assoc] using
      side_bound B C A h1 b hb c hc

theorem solutions_numSolutions (n : ℕ) [NeZero n] (T : Triple (ZMod n)) :
    Nat.card (Solutions T) = numSolutions n T.A.toFinset T.B.toFinset T.C.toFinset := by
  classical
  let s := (T.A.toFinset ×ˢ T.B.toFinset ×ˢ T.C.toFinset).filter
    (fun t => t.1 + t.2.1 + t.2.2 = 0)
  have e : Solutions T ≃ ↥s :=
    Equiv.subtypeEquivRight (fun t => by
      simp [s, Finset.mem_product, and_assoc])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

theorem not_proposed_bound
    (hunbounded : ∀ k : ℕ, ∃ n : ℕ, ∃ T : Triple (ZMod n),
      0 < n ∧ Good T ∧ k * n < Nat.card (Solutions T)) :
    ¬ ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ A B C : Finset (ZMod n),
      Admissible n A B C → (numSolutions n A B C : ℝ) ≤ K * n := by
  rintro ⟨K, hK⟩
  obtain ⟨k, hk⟩ := exists_nat_gt K
  obtain ⟨n, T, hn, hg, hcount⟩ := hunbounded k
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hup := hK n hn _ _ _ (good_admissible n T hg)
  rw [← solutions_numSolutions n T] at hup
  have hsmall : (k : ℝ) * n < (Nat.card (Solutions T) : ℝ) := by exact_mod_cast hcount
  exact (not_lt_of_ge hup) ((mul_lt_mul_of_pos_right hk (by exact_mod_cast hn)).trans hsmall)

end Trap446

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446791.main) :=
  Trap446.not_proposed_bound Trap446.unbounded

import OMAStatements.S_mo_331279
import Mathlib

/-!
# Subshape minimization in a Young diagram of prescribed area

Mari posed the fixed-rectangle minimization question on MathOverflow.
https://mathoverflow.net/questions/331279
Skywardeyes developed the general minimization theorems with OpenAI Codex.

The registered statement is Genbox's bounded instance of the classical path
determinant. The short kernel proof of that registered instance is reproduced
from zarnab222-dev's submission under the repository's Apache 2.0 license.
https://github.com/lefttosolve2/open-math-agents/pull/85483
https://github.com/lefttosolve2/open-math-agents/pull/85869
LocalSymmetry independently formalized a counting recursion for arbitrary
barriers in https://github.com/lefttosolve2/open-math-agents/pull/163785.
The research article gives the provenance and mathematical scope.

Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/

section
open Finset
open scoped BigOperators
namespace MO331279
abbrev Profile (k : ℕ) := Fin (k+1) → ℕ
def mass {k : ℕ} (g : Profile k) := ∑ i, g i
def moment {k : ℕ} (g : Profile k) := ∑ i, i.val*g i
def energy {k : ℕ} (g : Profile k) := ∑ i, (g i)^2
def profiles (k a s : ℕ) : Finset (Profile k) :=
  (Fintype.piFinset (fun _ => range (a+1))).filter fun g => mass g=a ∧ moment g=s

theorem mem_profiles {k a s} (g : Profile k) :
    g ∈ profiles k a s ↔ mass g=a ∧ moment g=s := by
  simp only [profiles,mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_,h⟩
    have hi : g i ≤ mass g := Finset.single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega

def MidConcave {k} (F : Profile k → ℕ) :=
  ∀ l m r, (∀ i, l i+r i=2*m i) → F l*F r ≤ (F m)^2

def Sparse {k} (g : Profile k) :=
  ∀ u v : Profile k, (∀ i, u i ≤ g i) → (∀ i, v i ≤ g i) →
    mass u=mass v → moment u=moment v → u=v

private theorem exchange {k} (g u v : Profile k) (hu : ∀ i, u i ≤ g i)
    (hm : mass u=mass v) (hs : moment u=moment v) :
    mass (fun i => g i-u i+v i) = mass g ∧ moment (fun i => g i-u i+v i) = moment g := by
  have hh (i) : g i-u i+v i+u i = g i+v i := by have := hu i; omega
  have h₁ := Finset.sum_congr (s₁:=univ) rfl (fun i _ => hh i)
  simp only [sum_add_distrib] at h₁
  have h₂ := Finset.sum_congr (s₁:=univ) rfl
    (fun i _ => congrArg (fun t => i.val*t) (hh i))
  simp only [Nat.mul_add,sum_add_distrib] at h₂
  unfold mass at hm ⊢
  unfold moment at hs ⊢
  simp only [Nat.mul_add,Finset.sum_add_distrib]
  constructor <;> omega

private theorem midpoint_sq {l m r : ℕ} (h : l+r=2*m) :
    2*m^2 ≤ l^2+r^2 ∧ (2*m^2=l^2+r^2 → l=r) := by
  have h' : (l:ℤ)+(r:ℤ)=2*(m:ℤ) := by exact_mod_cast h
  have h₂ := congrArg (fun t : ℤ => t^2) h'
  constructor
  · exact_mod_cast (show 2*(m:ℤ)^2 ≤ (l:ℤ)^2+(r:ℤ)^2 by
      nlinarith only [h₂,sq_nonneg ((l:ℤ)-(r:ℤ))])
  · intro he
    have he' : 2*(m:ℤ)^2=(l:ℤ)^2+(r:ℤ)^2 := by exact_mod_cast he
    have hz : ((l:ℤ)-(r:ℤ))^2=0 := by nlinarith only [h₂,he']
    have hzero : (l:ℤ)-(r:ℤ)=0 := by simpa using hz
    omega

private theorem left_eq_mid {l m r : ℕ} (hm : 0 < m) (hl : m ≤ l) (hr : m ≤ r)
    (hp : l*r ≤ m^2) : l = m := by
  apply le_antisymm _ hl
  by_contra! h
  have h' := Nat.mul_lt_mul_of_pos_right h hm
  have h'' := Nat.mul_le_mul_left l hr
  rw [pow_two] at hp
  omega

/-- Every feasible area contains a collision-free minimizer of any midpoint-log-concave score. -/
theorem exists_sparse_min {k a s : ℕ} {F : Profile k → ℕ} (hF : MidConcave F)
    (hpos : ∀ g, 0 < F g) (hne : (profiles k a s).Nonempty) :
    ∃ g ∈ profiles k a s, (∀ f ∈ profiles k a s, F g ≤ F f) ∧ Sparse g := by
  classical
  let S := profiles k a s
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S F hne
  let T := S.filter (fun t => F t = F j)
  have hj' : j ∈ T := mem_filter.mpr ⟨hj,rfl⟩
  obtain ⟨g,hg,hmax⟩ := Finset.exists_max_image T energy ⟨j,hj'⟩
  obtain ⟨hgs,hgf⟩ := mem_filter.mp hg
  have hmin' : ∀ f ∈ S, F g ≤ F f := by simpa [hgf] using hmin
  refine ⟨g,hgs,hmin',?_⟩
  intro u v hu hv hm hs
  let l : Profile k := fun i => g i-u i+v i
  let r : Profile k := fun i => g i-v i+u i
  have h₁ := exchange g u v hu hm hs
  have h₂ := exchange g v u hv hm.symm hs.symm
  have hdata := (mem_profiles g).mp hgs
  have hl : l ∈ S := (mem_profiles l).mpr ⟨h₁.1.trans hdata.1,h₁.2.trans hdata.2⟩
  have hr : r ∈ S := (mem_profiles r).mpr ⟨h₂.1.trans hdata.1,h₂.2.trans hdata.2⟩
  have hmid (i) : l i+r i=2*g i := by
    dsimp [l,r]
    have := hu i; have := hv i; omega
  have hc := hF l g r hmid
  have L := hmin' l hl
  have R := hmin' r hr
  have hz := hpos g
  have hle := left_eq_mid hz L R hc
  have hre := left_eq_mid hz R L (by simpa [Nat.mul_comm] using hc)
  have el := hmax l (mem_filter.mpr ⟨hl,hle.trans hgf⟩)
  have er := hmax r (mem_filter.mpr ⟨hr,hre.trans hgf⟩)
  have hh (i) : 2*(g i)^2 ≤ (l i)^2+(r i)^2 := (midpoint_sq (hmid i)).1
  have eSum := Finset.sum_le_sum (s:=univ) (fun i _ => hh i)
  simp only [sum_add_distrib,← mul_sum] at eSum
  change 2*energy g ≤ energy l+energy r at eSum
  have eqsum : (∑ i, 2*(g i)^2) = ∑ i, ((l i)^2+(r i)^2) := by
    simp only [sum_add_distrib,← mul_sum]
    change 2*energy g=energy l+energy r
    omega
  have equality := (Finset.sum_eq_sum_iff_of_le fun i _ => hh i).mp eqsum
  funext i
  have he := equality i (mem_univ _)
  have mid := hmid i
  have hlr : l i = r i := (midpoint_sq mid).2 he
  dsimp [l,r] at hlr
  have := hu i; have := hv i; omega

end MO331279
end

section
open Finset
open scoped BigOperators

namespace MO331279

/-- The weakly increasing paths below a prescribed upper path. -/
def subshapes {k : ℕ} (U : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun i => range (U i + 1))).filter fun u => Monotone u

def shapeScore {k : ℕ} (U : Fin k → ℕ) : ℕ := (subshapes U).card

theorem mem_subshapes {k : ℕ} {u U : Fin k → ℕ} :
    u ∈ subshapes U ↔ (∀ i, u i ≤ U i) ∧ Monotone u := by
  simp [subshapes, Fintype.mem_piFinset, Nat.lt_succ_iff]

theorem shapeScore_pos {k : ℕ} (U : Fin k → ℕ) : 0 < shapeScore U := by
  apply Finset.card_pos.mpr
  exact ⟨fun _ => 0, mem_subshapes.mpr ⟨fun _ => Nat.zero_le _, monotone_const⟩⟩

/-- The row lengths in nondecreasing order, computed from column multiplicities. -/
def rows {k : ℕ} (g : Profile k) (i : Fin k) : ℕ :=
  ∑ j : Fin (k+1), if k ≤ i.val + j.val then g j else 0

theorem rows_mono {k : ℕ} (g : Profile k) : Monotone (rows g) := by
  intro i i' hii
  apply Finset.sum_le_sum
  intro j _
  have h : i.val ≤ i'.val := hii
  split_ifs <;> omega

theorem rows_le_mass {k : ℕ} (g : Profile k) (i : Fin k) :
    rows g i ≤ mass g := by
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> omega

theorem rows_midpoint {k : ℕ} (l m r : Profile k)
    (h : ∀ i, l i + r i = 2 * m i) (j : Fin k) :
    rows l j + rows r j = 2 * rows m j := by
  unfold rows
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [h]

end MO331279
end

section
open Finset
open scoped BigOperators
namespace MO331279

def support {k : ℕ} (g : Profile k) : Finset (Fin (k+1)) := univ.filter fun i => 0 < g i

/-- Counting all submultiplicities inside the rectangle of attainable sizes and weights. -/
theorem sparse_product {k : ℕ} {g : Profile k} (hs : Sparse g) :
    (∏ i, (g i+1)) ≤ (mass g+1)*(moment g+1) := by
  classical
  let U := Fintype.piFinset (fun i => range (g i+1))
  have hb (u : U) (i) : u.val i ≤ g i := by
    have := mem_range.mp ((Fintype.mem_piFinset.mp u.property) i)
    omega
  have hm (u : U) : mass u.val ≤ mass g := sum_le_sum (fun i _ => hb u i)
  have hw (u : U) : moment u.val ≤ moment g :=
    sum_le_sum (fun i _ => Nat.mul_le_mul_left i.val (hb u i))
  let f (u : U) : Fin (mass g+1) × Fin (moment g+1) :=
    (⟨mass u.val,Nat.lt_succ_of_le (hm u)⟩,⟨moment u.val,Nat.lt_succ_of_le (hw u)⟩)
  have hc := Fintype.card_le_of_injective f (by
    intro u v e
    apply Subtype.ext
    exact hs _ _ (hb u) (hb v)
      (congrArg (fun p : Fin (mass g+1) × Fin (moment g+1) => p.1.val) e)
      (congrArg (fun p : Fin (mass g+1) × Fin (moment g+1) => p.2.val) e))
  rw [Fintype.card_coe] at hc
  simpa [U] using hc

private def bits {k : ℕ} (t : Finset (Fin (k+1))) : Profile k :=
  fun i => if i ∈ t then 1 else 0

private theorem bit_mass {k : ℕ} (t : Finset (Fin (k+1))) : mass (bits t)=t.card := by
  simp [mass,bits]

private theorem bit_moment {k : ℕ} (t : Finset (Fin (k+1))) :
    moment (bits t)=∑ i ∈ t, i.val := by
  simp [moment,bits,mul_ite]

theorem sparse_support {k : ℕ} {g : Profile k} (hs : Sparse g) :
    2^(support g).card ≤ ((support g).card+1)*(k*(support g).card+1) := by
  classical
  let T := support g
  let U := T.powerset
  have hsub (z : U) : z.val ⊆ T := mem_powerset.mp z.property
  have hcount (z : U) : z.val.card ≤ T.card := card_le_card (hsub z)
  have hsum (z : U) : (∑ i ∈ z.val, i.val) ≤ k*T.card := by
    calc
      _ ≤ ∑ _ ∈ z.val, k := sum_le_sum (fun i _ => by omega)
      _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left k (hcount z)
  let f (z : U) : Fin (T.card+1) × Fin (k*T.card+1) :=
    (⟨z.val.card,by have := hcount z; omega⟩,⟨∑ i ∈ z.val,i.val,by have := hsum z; omega⟩)
  have hb (z : U) (i) : bits z.val i ≤ g i := by
    unfold bits
    split_ifs with h
    · exact (mem_filter.mp (hsub z h)).2
    · omega
  have hfin := Fintype.card_le_of_injective f (by
    intro z w he
    have hm := congrArg (fun v : Fin (T.card+1) × Fin (k*T.card+1) => v.1.val) he
    have hw := congrArg (fun v : Fin (T.card+1) × Fin (k*T.card+1) => v.2.val) he
    have heq := hs (bits z.val) (bits w.val) (hb z) (hb w)
      (by simpa only [bit_mass] using hm) (by simpa only [bit_moment] using hw)
    apply Subtype.ext
    ext i
    have hh := congrFun heq i
    by_cases h₁ : i∈z.val <;> by_cases h₂ : i∈w.val <;> simp_all [bits])
  change Fintype.card ↥(T.powerset) ≤ _ at hfin
  rw [Fintype.card_coe,card_powerset] at hfin
  simpa only [Fintype.card_prod,Fintype.card_fin] using hfin

def spike {k : ℕ} (j : Fin (k+1)) (a : ℕ) : Profile k := fun i => if i=j then a else 0

private theorem mass_spike {k : ℕ} (j : Fin (k+1)) (a : ℕ) : mass (spike j a)=a := by
  simp [mass,spike]

private theorem moment_spike {k : ℕ} (j : Fin (k+1)) (a : ℕ) :
    moment (spike j a)=j.val*a := by
  simp [moment,spike,mul_ite]

theorem sparse_three {k : ℕ} {g : Profile k} (hs : Sparse g)
    {i j l : Fin (k+1)} (hij : i<j) (hjl : j<l) :
    g i < k ∨ g j < k ∨ g l < k := by
  by_contra! h
  let u : Profile k := fun x => spike i (l.val-j.val) x + spike l (j.val-i.val) x
  let v := spike j (l.val-i.val)
  have hi := Fin.lt_def.mp hij
  have hj := Fin.lt_def.mp hjl
  have hne : i ≠ j := ne_of_lt hij
  have hne' : i ≠ l := ne_of_lt (hij.trans hjl)
  have hne'' : j ≠ l := ne_of_lt hjl
  have hu (x) : u x ≤ g x := by
    by_cases hxi : x=i <;> by_cases hxl : x=l <;> simp_all [u,spike] <;> omega
  have hv (x) : v x ≤ g x := by
    by_cases hx : x=j
    · simp_all [v,spike]
      omega
    · simp [v,spike,hx]
  have hm : mass u = mass v := by
    rw [show mass u = mass (spike i (l.val-j.val))+mass (spike l (j.val-i.val))
      from Finset.sum_add_distrib, mass_spike,mass_spike,mass_spike]
    omega
  have hh : moment u = moment v := by
    have ht : moment u = moment (spike i (l.val-j.val))+moment (spike l (j.val-i.val)) := by
      simp [u,moment,Nat.mul_add,sum_add_distrib]
    rw [ht,moment_spike,moment_spike,moment_spike]
    zify [hi.le,hj.le,hi.trans hj |>.le]
    ring
  have he := congrFun (hs u v hu hv hm hh) i
  simp [u,v,spike,hne,hne'] at he
  omega
end MO331279
end

section
open Finset
open scoped BigOperators

namespace MO331279

/-- Column number c starts at zero. Its height counts rows longer than c. -/
def colHeight {k : ℕ} (U : Fin k → ℕ) (c : ℕ) : Fin (k+1) :=
  ⟨(univ.filter fun i => c < U i).card, by
    have b := Finset.card_le_card (filter_subset (fun i => c < U i) (univ : Finset (Fin k)))
    simpa using Nat.lt_succ_of_le b⟩

def profileOf {k : ℕ} (a : ℕ) (U : Fin k → ℕ) : Profile k :=
  fun j => ((range a).filter fun c => colHeight U c = j).card

theorem profileOf_mass {k a : ℕ} (U : Fin k → ℕ) : mass (profileOf a U) = a := by
  unfold mass profileOf
  simpa using sum_card_fiberwise_eq_card_filter (range a) univ (colHeight U)

theorem colHeight_covers {k : ℕ} (U : Fin k → ℕ) (hm : Monotone U) (i : Fin k) (c : ℕ) :
    k ≤ i.val + (colHeight U c).val ↔ c < U i := by
  let T := univ.filter fun j => c < U j
  change k ≤ i.val + T.card ↔ c < U i
  constructor
  · intro h
    by_contra! hn
    have hin : T ⊆ Ioi i := by
      intro j hj
      have := (mem_filter.mp hj).2
      exact mem_Ioi.mpr (lt_of_not_ge fun hji => by have := hm hji; omega)
    have he := Finset.card_le_card hin
    rw [Fin.card_Ioi] at he
    omega
  · intro h
    have hin : Ici i ⊆ T := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le h (hm (mem_Ici.mp hj))⟩
    have he := Finset.card_le_card hin
    rw [Fin.card_Ici] at he
    omega

/-- The padded column profile represents each feasible path exactly. -/
theorem rows_profileOf {k a : ℕ} (U : Fin k → ℕ) (hm : Monotone U) (ha : ∀ i, U i ≤ a) :
    rows (profileOf a U) = U := by
  funext i
  let J := univ.filter (fun j : Fin (k+1) => k ≤ i.val + j.val)
  have h := sum_card_fiberwise_eq_card_filter (range a) J (colHeight U)
  have hc : (range a).filter (fun c => colHeight U c ∈ J) = range (U i) := by
    ext c
    simp only [J, mem_filter, mem_range, mem_univ, true_and, colHeight_covers U hm]
    have := ha i
    omega
  rw [hc,card_range] at h
  simpa [rows,profileOf,J,sum_filter] using h

private theorem terminal_rows {k : ℕ} (j : Fin (k+1)) :
    (univ.filter (fun i : Fin k => k ≤ i.val + j.val)).card = j.val := by
  by_cases hj : j.val = 0
  · have ht : univ.filter (fun i : Fin k => k ≤ i.val + j.val) = ∅ := by
      ext i
      simp [hj,Nat.not_le_of_lt i.isLt]
    rw [ht,card_empty,hj]
  · let b : Fin k := ⟨k-j.val, by have := j.isLt; omega⟩
    have ht : univ.filter (fun i : Fin k => k ≤ i.val+j.val) = Ici b := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_Ici,Fin.le_iff_val_le_val]
      dsimp [b]
      omega
    rw [ht,Fin.card_Ici]
    dsimp [b]
    have := j.isLt
    omega

theorem rows_area {k : ℕ} (g : Profile k) : ∑ i, rows g i = moment g := by
  unfold rows moment
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp [terminal_rows]

theorem profileOf_moment {k a : ℕ} (U : Fin k → ℕ) (hm : Monotone U) (ha : ∀ i, U i ≤ a) :
    moment (profileOf a U) = ∑ i, U i := by
  rw [← rows_area,rows_profileOf U hm ha]

end MO331279
end

section
open Finset SetFamily FinsetFamily
namespace MO331279

private def shiftRows {k : ℕ} (u : Fin k → ℕ) (j : Fin k) := u j + 1

private theorem shiftRows_injective {k : ℕ} : Function.Injective (@shiftRows k) := by
  intro u v h
  funext i
  have := congrFun h i
  simpa only [shiftRows, Nat.add_right_cancel_iff] using this

/-- Daykin's correlation inequality after translating one family by a single row unit. -/
theorem order_step_of_mem {k : ℕ} (sub : (Fin k → ℕ) → Finset (Fin k → ℕ))
    (hsub : ∀ U u, u ∈ sub U ↔ Monotone u ∧ ∀ i, u i ≤ U i) (U V : Fin k → ℕ) :
    (sub U).card * (sub V).card ≤
    (sub (fun i => min (U i) (V i+1))).card *
    (sub (fun i => max (U i) (V i+1)-1)).card := by
  classical
  let A := sub U
  let B := (sub V).image shiftRows
  let C := sub (fun i => min (U i) (V i+1))
  let D := sub (fun i => max (U i) (V i+1)-1)
  have hB : B.card = (sub V).card := card_image_of_injective _ shiftRows_injective
  have hC : A ⊼ B ⊆ C := by
    intro x hx
    obtain ⟨u,hu,_,hvb,rfl⟩ := mem_infs.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hvb
    obtain ⟨hu₁,hu₂⟩ := (hsub U u).mp hu
    obtain ⟨hv₁,hv₂⟩ := (hsub V v).mp hv
    apply (hsub _ _).mpr
    refine ⟨?_,?_⟩
    · intro i j hij
      exact min_le_min (hu₁ hij) (Nat.add_le_add_right (hv₁ hij) 1)
    · intro i
      exact min_le_min (hu₂ i) (Nat.add_le_add_right (hv₂ i) 1)
  have hD : A ⊻ B ⊆ D.image shiftRows := by
    intro x hx
    obtain ⟨u,hu,_,hvb,rfl⟩ := mem_sups.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hvb
    obtain ⟨hu₁,hu₂⟩ := (hsub U u).mp hu
    obtain ⟨hv₁,hv₂⟩ := (hsub V v).mp hv
    apply mem_image.mpr
    refine ⟨fun i => max (u i) (v i+1)-1,(hsub _ _).mpr ⟨?_,?_⟩,?_⟩
    · intro i j hij
      exact Nat.sub_le_sub_right (max_le_max (hu₁ hij) (Nat.add_le_add_right (hv₁ hij) 1)) 1
    · intro i
      exact Nat.sub_le_sub_right (max_le_max (hu₂ i) (Nat.add_le_add_right (hv₂ i) 1)) 1
    · funext i
      change max (u i) (v i+1)-1+1=max (u i) (v i+1)
      omega
  have ht := (A.le_card_infs_mul_card_sups B).trans
    (Nat.mul_le_mul (card_le_card hC) (card_le_card hD))
  rwa [hB,card_image_of_injective _ shiftRows_injective] at ht

theorem order_step {k : ℕ} (U V : Fin k → ℕ) :
    shapeScore U * shapeScore V ≤
    shapeScore (fun i => min (U i) (V i+1)) *
    shapeScore (fun i => max (U i) (V i+1)-1) :=
  order_step_of_mem subshapes (fun _ _ => mem_subshapes.trans and_comm) U V

end MO331279
end

section
open scoped BigOperators
namespace MO331279

private theorem balance_coord (u v m : ℕ) (hm : u + v = 2 * m) :
    min u (v + 1) + (max u (v + 1) - 1) = 2 * m ∧
    Nat.dist (min u (v + 1)) m ≤ Nat.dist u m ∧
    (m < u → Nat.dist (min u (v + 1)) m < Nat.dist u m) := by
  by_cases h : u ≤ v + 1
  · rw [min_eq_left h, max_eq_right h]
    simp only [Nat.dist]
    omega
  · rw [min_eq_right (by omega), max_eq_left (by omega)]
    simp only [Nat.dist]
    omega

theorem shape_midpoint_of_step {k : ℕ} (F : (Fin k → ℕ) → ℕ)
    (step : ∀ U V : Fin k → ℕ, F U * F V ≤
      F (fun i => min (U i) (V i + 1)) * F (fun i => max (U i) (V i + 1) - 1))
    (U M V : Fin k → ℕ) (hm : ∀ i, U i + V i = 2 * M i) :
    F U * F V ≤ F M ^ 2 := by
  classical
  let D := fun P : Fin k → ℕ => ∑ i, Nat.dist (P i) (M i)
  suffices aux : ∀ d (P Q : Fin k → ℕ), D P = d → (∀ i, P i + Q i = 2 * M i) →
      F P * F Q ≤ F M ^ 2 from aux _ U V rfl hm
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have oriented (P Q : Fin k → ℕ) (hd : D P = d)
        (hm' : ∀ i, P i + Q i = 2 * M i) (ex : ∃ i, M i < P i) :
        F P * F Q ≤ F M ^ 2 := by
      let P' i := min (P i) (Q i + 1)
      let Q' i := max (P i) (Q i + 1) - 1
      have hc i := balance_coord (P i) (Q i) (M i) (hm' i)
      have hlt : D P' < d := by
        rw [← hd]
        apply Finset.sum_lt_sum (fun i _ => (hc i).2.1)
        obtain ⟨i, hi⟩ := ex
        exact ⟨i, Finset.mem_univ _, (hc i).2.2 hi⟩
      exact (step P Q).trans (ih (D P') hlt P' Q' rfl fun i => (hc i).1)
    intro P Q hd hm'
    by_cases hp : ∃ i, M i < P i
    · exact oriented P Q hd hm' hp
    by_cases hq : ∃ i, M i < Q i
    · rw [Nat.mul_comm]
      apply oriented Q P _ (fun i => by rw [Nat.add_comm]; exact hm' i) hq
      rw [← hd]
      apply Finset.sum_congr rfl
      intro i _
      have := hm' i
      simp only [Nat.dist]
      omega
    · have heqp : P = M := by
        funext i
        have := hm' i
        have hp' : ¬ M i < P i := fun h => hp ⟨i, h⟩
        have hq' : ¬ M i < Q i := fun h => hq ⟨i, h⟩
        omega
      have heqq : Q = M := by
        funext i
        have := hm' i
        rw [heqp] at this
        omega
      rw [heqp, heqq, pow_two]

end MO331279
end

section
open scoped BigOperators
namespace MO331279

theorem profiles_nonempty_of_le {k a s : ℕ} (hs : s ≤ k * a) : (profiles k a s).Nonempty := by
  induction a generalizing s with
  | zero =>
    have hzero : s = 0 := by simpa using hs
    subst s
    exact ⟨fun _ => 0, (mem_profiles _).2 (by simp [mass, moment])⟩
  | succ a ih =>
    let j : Fin (k + 1) := ⟨min s k, by omega⟩
    have hj : j.val = min s k := rfl
    have hr : s - j.val ≤ k * a := by
      rw [Nat.mul_succ] at hs
      omega
    obtain ⟨g, hg⟩ := ih hr
    obtain ⟨hm, hw⟩ := (mem_profiles _).1 hg
    let g' : Profile k := fun i => g i + if i = j then 1 else 0
    refine ⟨g', (mem_profiles _).2 ⟨?_, ?_⟩⟩
    · simpa [g', mass, Finset.sum_add_distrib] using hm
    · change (∑ i, i.val * (g i + if i = j then 1 else 0)) = s
      simp only [Nat.mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      change moment g + j.val = s
      omega

end MO331279
end

section
open Finset
open scoped BigOperators

namespace MO331279

theorem subshape_midpoint {k : ℕ} (U M V : Fin k → ℕ)
    (hm : ∀ i, U i + V i = 2 * M i) :
    shapeScore U * shapeScore V ≤ shapeScore M ^ 2 :=
  shape_midpoint_of_step shapeScore order_step U M V hm

theorem profileScore_midpoint {k : ℕ} :
    MidConcave (fun g : Profile k => shapeScore (rows g)) := by
  intro l m r h
  exact subshape_midpoint _ _ _ (rows_midpoint l m r h)

/-- For every attainable area, an actual path minimizing over all feasible paths
has a collision-free column profile, logarithmically many distinct column heights,
and at most two large multiplicities. -/
theorem optimal_path {k a s : ℕ} (hne : (profiles k a s).Nonempty) :
    ∃ g : Profile k, mass g = a ∧ moment g = s ∧
      Monotone (rows g) ∧ (∀ i, rows g i ≤ a) ∧ (∑ i, rows g i) = s ∧
      (∀ U : Fin k → ℕ, Monotone U → (∀ i, U i ≤ a) → (∑ i, U i) = s →
        shapeScore (rows g) ≤ shapeScore U) ∧
      Sparse g ∧ 2 ^ (support g).card ≤ ((support g).card + 1) * (k * (support g).card + 1) ∧
      (∀ i j l : Fin (k+1), i < j → j < l → g i < k ∨ g j < k ∨ g l < k) := by
  obtain ⟨g,hg,hm,hs⟩ := exists_sparse_min profileScore_midpoint
    (fun g => shapeScore_pos (rows g)) hne
  obtain ⟨hga,hgs⟩ := (mem_profiles g).mp hg
  refine ⟨g,hga,hgs,rows_mono g,fun i => (rows_le_mass g i).trans_eq hga,
    (rows_area g).trans hgs,?_,hs,sparse_support hs,fun _ _ _ hi hj => sparse_three hs hi hj⟩
  intro U hu ha harea
  let p := profileOf a U
  have hp := (mem_profiles p).mpr ⟨profileOf_mass U,(profileOf_moment U hu ha).trans harea⟩
  have h := hm p hp
  simpa only [p,rows_profileOf U hu ha] using h

end MO331279
end

section
open Finset
namespace MO331279

/-- Choose two positions for the unbounded multiplicities, padding a one-position choice. -/
theorem sparse_two_cover {k} {g : Profile k} (hs : Sparse g) :
    ∃ i j : Fin (k+1), i ≤ j ∧ ∀ h, k ≤ g h → h = i ∨ h = j := by
  let T := univ.filter (fun i : Fin (k+1) => k ≤ g i)
  by_cases hT : T.Nonempty
  · let i := T.min' hT
    let j := T.max' hT
    have hi : i ∈ T := min'_mem _ _
    have hj : j ∈ T := max'_mem _ _
    refine ⟨i,j,min'_le _ _ hj,?_⟩
    intro h hh
    by_contra! hn
    have hmem : h ∈ T := mem_filter.mpr ⟨mem_univ _,hh⟩
    have hl : i ≤ h := min'_le _ _ hmem
    have hr : h ≤ j := le_max' _ _ hmem
    have := sparse_three hs (lt_of_le_of_ne hl hn.1.symm) (lt_of_le_of_ne hr hn.2)
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  · refine ⟨0,0,le_rfl,?_⟩
    intro h hh
    exact False.elim (hT ⟨h,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)

def allowedSupports (k : ℕ) : Finset (Finset (Fin (k+1))) :=
  ((range (k+2)).filter (fun t => 2^t ≤ (t+1)*(k*t+1))).biUnion
    (fun t => univ.powersetCard t)

def smallProfiles {k} (S : Finset (Fin (k+1))) (i j : Fin (k+1)) : Finset (Profile k) :=
  Fintype.piFinset (fun h => if h ∈ S ∧ h ≠ i ∧ h ≠ j then range k else {0})

def completeProfile {k} (i j : Fin (k+1)) (a s : ℕ) (z : Profile k) : Profile k :=
  let r := a-mass z
  let q := (s-moment z-i.val*r)/(j.val-i.val)
  fun h => if h=i then (if i=j then r else r-q) else if h=j then q else z h

/-- Enumerate logarithmic supports and bounded small multiplicities and solve the two residual
linear equations. A feasibility filter discards guesses whose integer residuals do not fit. -/
def candidateProfiles (k a s : ℕ) : Finset (Profile k) :=
  (((allowedSupports k).biUnion fun S =>
    univ.biUnion fun i => univ.biUnion fun j =>
      if i ≤ j then (smallProfiles S i j).image (completeProfile i j a s) else ∅)).filter
    (fun g => mass g = a ∧ moment g = s)

private def eraseTwo {k} (g : Profile k) (i j : Fin (k+1)) : Profile k :=
  fun h => if h=i ∨ h=j then 0 else g h

private theorem complete_erase {k} (g : Profile k) (i j : Fin (k+1)) (hij : i ≤ j) :
    completeProfile i j (mass g) (moment g) (eraseTwo g i j) = g := by
  let z := eraseTwo g i j
  by_cases he : i=j
  · subst j
    have hx (h) : g h = z h + spike i (g i) h := by
      by_cases h₁ : h=i <;> simp [z,eraseTwo,spike,h₁]
    have hm : mass g = mass z + g i := by
      unfold mass
      conv_lhs => enter [2,h]; rw [hx h]
      simp [sum_add_distrib,spike]
    funext h
    have hres : mass g - mass z = g i := by omega
    by_cases hh : h=i
    · subst h
      simpa [completeProfile] using hres
    · simp [completeProfile,eraseTwo,hh]
  · have hij' : i.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne hij he)
    have hx (h) : g h = z h + spike i (g i) h + spike j (g j) h := by
      by_cases h₁ : h=i <;> by_cases h₂ : h=j <;> simp_all [z,eraseTwo,spike]
    have hm : mass g = mass z + g i + g j := by
      unfold mass
      conv_lhs => enter [2,h]; rw [hx h]
      simp [sum_add_distrib,spike]
    have hw : moment g = moment z + i.val*g i + j.val*g j := by
      unfold moment
      conv_lhs => enter [2,h]; rw [hx h]
      simp [Nat.mul_add,sum_add_distrib,spike,mul_ite]
    have hh : i.val*g i+j.val*g j =
        i.val*(g i+g j)+(j.val-i.val)*g j := by
      rw [Nat.mul_add,Nat.sub_mul]
      have := Nat.mul_le_mul_right (g j) (Nat.le_of_lt hij')
      omega
    have hdiv : (moment g - moment z - i.val*(mass g-mass z))/(j.val-i.val) = g j := by
      rw [hm,hw]
      simp only [Nat.add_assoc,Nat.add_sub_cancel_left]
      rw [hh, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega)]
    funext h
    let r := mass g - mass z
    let q := (moment g - moment z - i.val*r)/(j.val-i.val)
    change (if h=i then (if i=j then r else r-q) else if h=j then q else z h) = g h
    have hres : mass g - mass z = g i + g j := by omega
    by_cases h₁ : h=i
    · subst h
      simp [he,q,r,hdiv,hres]
    · by_cases h₂ : h=j
      · subst h
        simpa [h₁,q,r] using hdiv
      · simp [h₁,h₂,z,eraseTwo]

theorem sparse_mem_candidates {k a s} {g : Profile k} (hg : g ∈ profiles k a s) (hs : Sparse g) :
    g ∈ candidateProfiles k a s := by
  obtain ⟨ha,hw⟩ := (mem_profiles _).mp hg
  obtain ⟨i,j,hij,hcover⟩ := sparse_two_cover hs
  let S := support g
  have hS : S ∈ allowedSupports k := by
    apply mem_biUnion.mpr
    refine ⟨S.card,mem_filter.mpr ⟨?_,sparse_support hs⟩,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    have := S.card_le_univ
    simp only [Fintype.card_fin] at this
    exact mem_range.mpr (by omega)
  have hsmall : eraseTwo g i j ∈ smallProfiles S i j := by
    apply Fintype.mem_piFinset.mpr
    intro h
    by_cases h₁ : h=i ∨ h=j
    · rcases h₁ with h₁|h₁ <;> simp [eraseTwo,h₁]
    · by_cases h₂ : h ∈ S
      · have h₃ : g h < k := by
          by_contra! hn
          exact h₁ (hcover h hn)
        simp [h₂,eraseTwo,not_or.mp h₁,h₃]
      · have hh : g h=0 := by
          by_contra! ht
          exact h₂ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
        simp [eraseTwo,h₁,h₂,hh]
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hS,mem_biUnion.mpr ⟨i,mem_univ _,
    mem_biUnion.mpr ⟨j,mem_univ _,?_⟩⟩⟩,ha,hw⟩
  rw [if_pos hij]
  exact mem_image.mpr ⟨_,hsmall,ha ▸ hw ▸ complete_erase g i j hij⟩

theorem exists_candidate_min {k a s} {F : Profile k → ℕ} (hF : MidConcave F)
    (hpos : ∀ g, 0 < F g) (hne : (profiles k a s).Nonempty) :
    ∃ g ∈ candidateProfiles k a s, ∀ f ∈ profiles k a s, F g ≤ F f := by
  obtain ⟨g,hg,hmin,hs⟩ := exists_sparse_min hF hpos hne
  exact ⟨g,sparse_mem_candidates hg hs,hmin⟩

def candidateMinimum (k a s : ℕ) : ℕ :=
  let V := (candidateProfiles k a s).image (fun g => shapeScore (rows g))
  if h : V.Nonempty then V.min' h else 0

/-- The computed value is attained by a feasible path, and bounds the count of every feasible
path, for every area in the box, including either empty side. -/
theorem candidateMinimum_correct {k a s : ℕ} (hs : s ≤ k*a) :
    (∃ g ∈ candidateProfiles k a s, mass g=a ∧ moment g=s ∧
      candidateMinimum k a s=shapeScore (rows g)) ∧
    ∀ U : Fin k → ℕ, Monotone U → (∀ i, U i ≤ a) → (∑ i, U i)=s →
      candidateMinimum k a s ≤ shapeScore U := by
  obtain ⟨g,hm,hw,_,_,_,hopt,hsp,_,_⟩ := optimal_path (profiles_nonempty_of_le hs)
  have hg : g ∈ candidateProfiles k a s :=
    sparse_mem_candidates ((mem_profiles _).mpr ⟨hm,hw⟩) hsp
  let V := (candidateProfiles k a s).image (fun g => shapeScore (rows g))
  have hg' : shapeScore (rows g) ∈ V := mem_image_of_mem _ hg
  have hv : V.Nonempty := ⟨_,hg'⟩
  have hmin : candidateMinimum k a s = V.min' hv := dif_pos hv
  have hle := (min'_le V _ hg')
  obtain ⟨q,hq,heq⟩ := mem_image.mp (min'_mem V hv)
  obtain ⟨hmq,hwq⟩ := (mem_filter.mp hq).2
  refine ⟨⟨q,hq,hmq,hwq,hmin.trans heq.symm⟩,?_⟩
  intro U hu hb harea
  exact hmin.le.trans (hle.trans (hopt U hu hb harea))

end MO331279
end

section
open Finset
namespace MO331279

/-- Count nondecreasing bounded rows with first row at least b. -/
def tailCount : List ℕ → ℕ → ℕ
  | [], _ => 1
  | u :: us, b => ∑ t ∈ Finset.Icc b u, tailCount us t

end MO331279
end

section
open Finset
namespace MO331279

/-- Alternating binomial sum, with the first coefficient at index d. -/
def binomialSum (b : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | d, x :: xs => (b.choose d : ℤ) * x - binomialSum b (d+1) xs

private theorem sum_zero_succ (xs : List ℤ) (d : ℕ) : binomialSum 0 (d+1) xs = 0 := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp [binomialSum,ih]

private theorem sum_pascal (xs : List ℤ) (b d : ℕ) :
    binomialSum (b+1) (d+1) xs = binomialSum b d xs + binomialSum b (d+1) xs := by
  induction xs generalizing d with
  | nil => simp [binomialSum]
  | cons x xs ih =>
    rw [binomialSum, Nat.choose_succ_succ, Nat.cast_add, ih]
    simp only [binomialSum]
    ring

private theorem sum_difference (x : ℤ) (xs : List ℤ) (b : ℕ) :
    binomialSum (b+1) 0 (x::xs) = binomialSum b 0 (x::xs) - binomialSum b 0 xs := by
  simp only [binomialSum, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [sum_pascal xs b 0]
  ring

def suffixCounts : List ℕ → List ℤ
  | [] => [1]
  | u :: us => (tailCount (u::us) 0 : ℤ) :: suffixCounts us

private theorem peel_lower (u : ℕ) (us : List ℕ) (b : ℕ) (h : b ≤ u) :
    tailCount (u::us) b = tailCount us b + tailCount (u::us) (b+1) := by
  simp only [tailCount]
  conv_lhs => rw [← Finset.insert_Icc_add_one_left_eq_Icc h]
  rw [Finset.sum_insert (by simp)]

theorem shifted_subshape_count (U : List ℕ) (sorted : U.Pairwise (· ≤ ·)) (b : ℕ)
    (hbound : ∀ v ∈ U, b ≤ v+1) :
    binomialSum b 0 (suffixCounts U) = (tailCount U b : ℤ) := by
  induction U generalizing b with
  | nil => simp [suffixCounts,tailCount,binomialSum]
  | cons u us ih =>
    induction b with
    | zero => simp [suffixCounts,binomialSum,sum_zero_succ]
    | succ b prev =>
      have hle := hbound u List.mem_cons_self
      have ht : b ≤ u := by omega
      have prev_bound : ∀ v ∈ u::us, b ≤ v+1 := fun v hv => Nat.le_trans (Nat.le_succ b) (hbound v hv)
      have prev' := prev prev_bound
      have htail := ih ((List.pairwise_cons.mp sorted).2) b
        (fun v hv => prev_bound v (List.mem_cons_of_mem u hv))
      have hp := peel_lower u us b ht
      rw [suffixCounts,sum_difference]
      rw [← suffixCounts,prev',htail]
      omega

/-- Suffix scores computed directly from the row bounds by a triangular recurrence. -/
def binomialCounts : List ℕ → List ℤ
  | [] => [1]
  | u :: us =>
    let tail := binomialCounts us
    binomialSum (u+1) 1 tail :: tail

theorem binomialCounts_correct (U : List ℕ) (sorted : U.Pairwise (· ≤ ·)) :
    binomialCounts U = suffixCounts U := by
  induction U with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨hu,hrest⟩ := List.pairwise_cons.mp sorted
    have h := shifted_subshape_count (u::us) sorted (u+1) (by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · rfl
      · exact Nat.add_le_add_right (hu v hv) 1)
    have hz : tailCount (u::us) (u+1) = 0 := by simp [tailCount]
    rw [hz] at h
    simp only [suffixCounts,binomialSum,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.cast_zero,Nat.zero_add] at h
    simp only [binomialCounts,ih hrest,suffixCounts,List.cons.injEq,and_true]
    omega

end MO331279
end

section
open Finset

namespace MO331279

private def boundedRows {k : ℕ} (U : Fin k → ℕ) (b : ℕ) : Finset (Fin k → ℕ) :=
  (subshapes U).filter fun x => ∀ i, b ≤ x i

private theorem mem_boundedRows {k : ℕ} {U x : Fin k → ℕ} {b : ℕ} :
    x ∈ boundedRows U b ↔ (∀ i, x i ≤ U i) ∧ Monotone x ∧ ∀ i, b ≤ x i := by
  simp only [boundedRows, mem_filter, mem_subshapes, and_assoc]

private theorem card_boundedRows {k : ℕ} (U : Fin k → ℕ) (b : ℕ) :
    (boundedRows U b).card = tailCount (List.ofFn U) b := by
  induction k generalizing b with
  | zero =>
    have hsingle : boundedRows U b = {fun _ => 0} := by
      ext x
      simp [mem_boundedRows, Monotone, Subsingleton.elim x (fun _ => 0)]
    simp [hsingle, tailCount]
  | succ k ih =>
    let T := fun i : Fin k => U i.succ
    rw [List.ofFn_succ, tailCount]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := Icc b (U 0))
        (fun x hx => mem_Icc.mpr ⟨(mem_boundedRows.mp hx).2.2 0, (mem_boundedRows.mp hx).1 0⟩)]
    apply sum_congr rfl
    intro t ht
    rw [← ih T t]
    apply card_bij (fun x _ i => x i.succ)
    · intro x hx
      obtain ⟨hx, hx0⟩ := mem_filter.mp hx
      obtain ⟨hub, hmono, _⟩ := mem_boundedRows.mp hx
      exact mem_boundedRows.mpr ⟨fun i => hub i.succ,
        fun _ _ hab => hmono (Fin.succ_le_succ_iff.mpr hab),
        fun i => hx0 ▸ hmono (Fin.zero_le i.succ)⟩
    · intro x hx y hy hxy
      funext i
      refine Fin.cases ?_ (fun j => congrFun hxy j) i
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    · intro y hy
      obtain ⟨hub, hmono, hlt⟩ := mem_boundedRows.mp hy
      refine ⟨Fin.cons t y, mem_filter.mpr ⟨mem_boundedRows.mpr ⟨?_, ?_, ?_⟩,
          Fin.cons_zero _ _⟩, ?_⟩
      · exact Fin.cases (mem_Icc.mp ht).2 (fun i => by simpa [T] using hub i)
      · intro i j hij
        revert hij
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · simpa using hlt j
        · simp
        · simpa using fun h => hmono (Fin.succ_le_succ_iff.mp h)
      · exact Fin.cases (mem_Icc.mp ht).1 (fun i => by simpa using (mem_Icc.mp ht).1.trans (hlt i))
      · funext i
        exact Fin.cons_succ _ _ _

theorem shapeScore_eq_tailCount {k : ℕ} (U : Fin k → ℕ) :
    shapeScore U = tailCount (List.ofFn U) 0 := by
  simpa [shapeScore, boundedRows] using card_boundedRows U 0

end MO331279
end

section
open Finset
namespace MO331279

/-- An integer-only scoring algorithm evaluated in the number of rows. -/
def fastScore {k : ℕ} (U : Fin k → ℕ) : ℕ :=
  ((binomialCounts (List.ofFn U)).headD 0).toNat

theorem fastScore_correct {k : ℕ} (U : Fin k → ℕ) (h : Monotone U) :
    fastScore U = shapeScore U := by
  have hp : (List.ofFn U).Pairwise (· ≤ ·) := List.pairwise_ofFn.mpr fun _ _ hij => h hij.le
  unfold fastScore
  rw [binomialCounts_correct _ hp,shapeScore_eq_tailCount]
  generalize List.ofFn U = V
  cases V with
  | nil => rfl
  | cons head tail => simp [suffixCounts]

def fastMinimum (k a s : ℕ) : ℕ :=
  let scores := (candidateProfiles k a s).image (fun g => fastScore (rows g))
  if h : scores.Nonempty then scores.min' h else 0

def minimizingProfiles (k a s : ℕ) : Finset (Profile k) :=
  (candidateProfiles k a s).filter fun g => fastScore (rows g) = fastMinimum k a s

theorem fastMinimum_eq (k a s : ℕ) : fastMinimum k a s = candidateMinimum k a s := by
  simp only [fastMinimum,candidateMinimum,fastScore_correct _ (rows_mono _)]

/-- The returned finite set is nonempty for every feasible area. Each returned profile constructs
a path of the requested area whose number of lower paths is minimal among all feasible inputs. -/
theorem minimizingProfiles_correct {k a s : ℕ} (harea : s ≤ k*a) :
    (minimizingProfiles k a s).Nonempty ∧
    ∀ g ∈ minimizingProfiles k a s,
      Monotone (rows g) ∧ (∀ i, rows g i ≤ a) ∧ (∑ i, rows g i) = s ∧
      shapeScore (rows g) = fastMinimum k a s ∧
      ∀ U : Fin k → ℕ, Monotone U → (∀ i, U i ≤ a) → (∑ i, U i) = s →
        shapeScore (rows g) ≤ shapeScore U := by
  obtain ⟨⟨best,hbest,_,_,hscore⟩,hmin⟩ := candidateMinimum_correct harea
  constructor
  · exact ⟨best,mem_filter.mpr ⟨hbest,by
      rw [fastScore_correct _ (rows_mono _),fastMinimum_eq,hscore]⟩⟩
  · intro g hg
    obtain ⟨hcan,heq⟩ := mem_filter.mp hg
    obtain ⟨hm,hw⟩ := (mem_filter.mp hcan).2
    rw [fastScore_correct _ (rows_mono _)] at heq
    refine ⟨rows_mono _,fun i => (rows_le_mass g i).trans_eq hm,
      (rows_area g).trans hw,heq,?_⟩
    intro U hu ha hs
    rw [heq,fastMinimum_eq]
    exact hmin U hu ha hs

end MO331279
end

section
open Finset

namespace MO331279

private theorem doubled_row_sum (x y : ℕ) (hxy : x ≤ y) :
    2 * ((∑ j ∈ range (x + 1), (y + 1 - j)) : ℕ) =
      ((x : ℤ) + 1) * (2 * y + 2 - x) := by
  induction x with
  | zero => simp; ring
  | succ x ih =>
    have hi := ih (by omega)
    rw [sum_range_succ, Nat.cast_add, Nat.cast_sub (by omega : x + 1 ≤ y + 1)]
    push_cast at *
    linarith only [hi]

/-- Twice the number of ordinary subshapes of the two-row envelope. -/
theorem two_row_score (x y : ℕ) (hxy : x ≤ y) :
    2 * (shapeScore ![x, y] : ℤ) = ((x : ℤ) + 1) * (2 * y + 2 - x) := by
  have hr : Finset.Icc 0 x = range (x+1) := by ext j; simp
  rw [shapeScore_eq_tailCount]
  have hf : List.ofFn ![x, y] = [x,y] := by simp [List.ofFn_succ]
  rw [hf]
  simpa [tailCount, Nat.card_Icc, hr] using doubled_row_sum x y hxy

private theorem two_row_difference (s x z : ℕ) (hx : 2*x ≤ s) (hz : 2*z ≤ s) :
    2 * ((shapeScore ![x,s-x] : ℤ) - (shapeScore ![z,s-z] : ℤ)) =
      ((x : ℤ) - z) * (2*s - 1 - 3*(x+z)) := by
  have h₁ := two_row_score x (s-x) (by omega)
  have h₂ := two_row_score z (s-z) (by omega)
  rw [Nat.cast_sub (by omega : x ≤ s)] at h₁
  rw [Nat.cast_sub (by omega : z ≤ s)] at h₂
  linarith only [h₁,h₂]

/-- The lower endpoint wins when the slope between the two endpoints is nonnegative. -/
def twoRowChoice (a s : ℕ) : ℕ :=
  if 3*((s-a)+s/2)+1 ≤ 2*s then s-a else s/2

theorem two_row_choice_feasible (a s : ℕ) (hs : s ≤ 2*a) :
    let x := twoRowChoice a s
    x ≤ s-x ∧ s-x ≤ a := by
  unfold twoRowChoice
  split <;> omega

theorem two_row_choice_optimal (a s x : ℕ)
    (hx : x ≤ s-x) (hw : s-x ≤ a) :
    shapeScore ![twoRowChoice a s, s-twoRowChoice a s] ≤ shapeScore ![x,s-x] := by
  let l := s-a
  let h := s/2
  have hxs : x ≤ s := hx.trans (Nat.sub_le _ _)
  have hlx : l ≤ x := by dsimp [l]; omega
  have hxh : x ≤ h := by dsimp [h]; omega
  have hfeas : 2*h ≤ s := by dsimp [h]; omega
  change shapeScore ![(if 3*(l+h)+1 ≤ 2*s then l else h),
    s-(if 3*(l+h)+1 ≤ 2*s then l else h)] ≤ _
  by_cases hc : 3*(l+h)+1 ≤ 2*s
  · simp only [if_pos hc]
    have hd := two_row_difference s x l (by omega) (by omega)
    have hsign : 0 ≤ ((x:ℤ)-l) * (2*s-1-3*(x+l)) := by
      apply mul_nonneg <;> omega
    omega
  · simp only [if_neg hc]
    have hd := two_row_difference s x h (by omega) hfeas
    have hsign : 0 ≤ ((x:ℤ)-h) * (2*s-1-3*(x+h)) := by
      apply mul_nonneg_of_nonpos_of_nonpos <;> omega
    omega

theorem two_row_interior_strict (a s x : ℕ) (hlx : s-a < x) (hxh : x < s/2) :
    shapeScore ![twoRowChoice a s, s-twoRowChoice a s] < shapeScore ![x,s-x] := by
  let l := s-a
  let h := s/2
  change l < x at hlx
  change x < h at hxh
  have hfeas : 2*h ≤ s := by dsimp [h]; omega
  change shapeScore ![(if 3*(l+h)+1 ≤ 2*s then l else h),
    s-(if 3*(l+h)+1 ≤ 2*s then l else h)] < _
  by_cases hc : 3*(l+h)+1 ≤ 2*s
  · simp only [if_pos hc]
    have hd := two_row_difference s x l (by omega) (by omega)
    have hsign : 0 < ((x:ℤ)-l) * (2*s-1-3*(x+l)) := by
      apply mul_pos <;> omega
    omega
  · simp only [if_neg hc]
    have hd := two_row_difference s x h (by omega) hfeas
    have hsign : 0 < ((x:ℤ)-h) * (2*s-1-3*(x+h)) := by
      apply mul_pos_of_neg_of_neg <;> omega
    omega

theorem two_row_endpoints_tie (a s : ℕ) (h : s-a < s/2) :
    shapeScore ![s-a,s-(s-a)] = shapeScore ![s/2,s-s/2] ↔
      3*((s-a)+s/2)+1=2*s := by
  let l := s-a
  let u := s/2
  change l < u at h
  change shapeScore ![l,s-l] = shapeScore ![u,s-u] ↔ 3*(l+u)+1=2*s
  have hu : 2*u ≤ s := by dsimp [u]; omega
  have hd := two_row_difference s l u (by omega) hu
  have hlu : (l:ℤ)-u ≠ 0 := by omega
  constructor
  · intro he
    rw [he,sub_self,mul_zero] at hd
    have hz := (mul_eq_zero.mp hd.symm).resolve_left hlu
    omega
  · intro he
    have hz : (2*(s:ℤ)-1-3*((l:ℤ)+u))=0 := by omega
    rw [hz,mul_zero] at hd
    omega

end MO331279
end

section
open Finset

namespace MO331279

/-- Column heights listed in nondecreasing order, including any zero columns. -/
def transposeRows {k : ℕ} (a : ℕ) (U : Fin k → ℕ) (j : Fin a) : ℕ :=
  (colHeight U (a - 1 - j.val)).val

theorem transposeRows_monotone {k a : ℕ} (U : Fin k → ℕ) : Monotone (transposeRows a U) := by
  intro i j hij
  change (univ.filter (fun z : Fin k => a - 1 - i.val < U z)).card ≤
    (univ.filter (fun z : Fin k => a - 1 - j.val < U z)).card
  apply Finset.card_le_card
  intro z hz
  have h : i.val ≤ j.val := hij
  exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (by omega) (mem_filter.mp hz).2⟩

private theorem transposeRows_mono_caps {k a : ℕ} {U V : Fin k → ℕ}
    (h : ∀ i, U i ≤ V i) (j : Fin a) : transposeRows a U j ≤ transposeRows a V j := by
  change (univ.filter (fun z : Fin k => a - 1 - j.val < U z)).card ≤
    (univ.filter (fun z : Fin k => a - 1 - j.val < V z)).card
  apply Finset.card_le_card
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hz).2).trans_le (h z)⟩

theorem transposeRows_le {k a : ℕ} (U : Fin k → ℕ) (j : Fin a) :
    transposeRows a U j ≤ k := Nat.le_of_lt_succ (colHeight U _).isLt

theorem transposeRows_involutive {k a : ℕ} (U : Fin k → ℕ)
    (hm : Monotone U) (ha : ∀ i, U i ≤ a) :
    transposeRows k (transposeRows a U) = U := by
  funext i
  have hc (c : ℕ) (hc : c < a) :
      c < transposeRows k (transposeRows a U) i ↔ c < U i := by
    let j : Fin a := ⟨a - 1 - c, by omega⟩
    have hrev : a - 1 - j.val = c := by dsimp [j]; omega
    have hj : j.val = a - 1 - c := rfl
    have h1 := colHeight_covers (transposeRows a U) (transposeRows_monotone U) j (k - 1 - i.val)
    have h2 := colHeight_covers U hm i c
    change a ≤ j.val + transposeRows k (transposeRows a U) i ↔
      k - 1 - i.val < (colHeight U (a - 1 - j.val)).val at h1
    rw [hrev] at h1
    have := i.isLt
    omega
  have htop := transposeRows_le (transposeRows a U) i
  have hu := ha i
  apply Nat.le_antisymm
  · by_contra! h
    exact (lt_irrefl _) ((hc (U i) (by omega)).mp h)
  · by_contra! h
    exact (lt_irrefl _) ((hc (transposeRows k (transposeRows a U) i) (by omega)).mpr h)

theorem shapeScore_transpose {k a : ℕ} (U : Fin k → ℕ)
    (hm : Monotone U) (ha : ∀ i, U i ≤ a) :
    shapeScore U = shapeScore (transposeRows a U) := by
  unfold shapeScore
  apply card_bij (fun x _ => transposeRows a x)
  · intro x hx
    exact mem_subshapes.mpr ⟨transposeRows_mono_caps (mem_subshapes.mp hx).1,
      transposeRows_monotone x⟩
  · intro x hx y hy hxy
    have hfun := congrArg (transposeRows k) hxy
    rwa [transposeRows_involutive x (mem_subshapes.mp hx).2
        (fun i => ((mem_subshapes.mp hx).1 i).trans (ha i)),
      transposeRows_involutive y (mem_subshapes.mp hy).2
        (fun i => ((mem_subshapes.mp hy).1 i).trans (ha i))] at hfun
  · intro y hy
    obtain ⟨hcap, hmono⟩ := mem_subshapes.mp hy
    refine ⟨transposeRows k y, mem_subshapes.mpr ⟨?_, transposeRows_monotone y⟩,
      transposeRows_involutive y hmono (fun j => (hcap j).trans (transposeRows_le U j))⟩
    intro i
    have h := transposeRows_mono_caps (a := k) hcap i
    rwa [transposeRows_involutive U hm ha] at h

end MO331279
end

section
open Finset
open scoped BigOperators

namespace MO331279

theorem transposeRows_area {k a : ℕ} (U : Fin k → ℕ) (ha : ∀ i, U i ≤ a) :
    ∑ j, transposeRows a U j = ∑ i, U i := by
  classical
  have hrow (i : Fin k) : (∑ j : Fin a, if j.val < U i then 1 else 0) = U i := by
    rw [← Finset.sum_filter]
    by_cases hi : U i = a
    · have he : univ.filter (fun j : Fin a => j.val < U i) = univ := by
        ext j
        simp [hi]
      rw [he]
      simp [hi]
    · let z : Fin a := ⟨U i, lt_of_le_of_ne (ha i) hi⟩
      have he : univ.filter (fun j : Fin a => j.val < U i) = Iio z := by
        ext j
        simp [z, Fin.lt_def]
      simp [he, Fin.card_Iio, z]
  have hcol (c : Fin a) : (colHeight U c.val).val =
      ∑ i, if c.val < U i then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [colHeight]
  calc
    (∑ j, transposeRows a U j) = ∑ c : Fin a, (colHeight U c.val).val := by
      convert Equiv.sum_comp (Fin.revPerm : Fin a ≃ Fin a)
        (fun c : Fin a => (colHeight U c.val).val) using 1
      apply sum_congr rfl
      intro j _
      have hc : a - 1 - j.val = (Fin.revPerm j).val := by
        change a - 1 - j.val = a - (j.val + 1)
        omega
      exact congrArg (fun c => (colHeight U c).val) hc
    _ = ∑ c : Fin a, ∑ i, if c.val < U i then 1 else 0 := sum_congr rfl fun c _ => hcol c
    _ = ∑ i, U i := by rw [sum_comm]; exact sum_congr rfl fun i _ => hrow i

theorem candidateMinimum_transpose {k a s : ℕ} (hs : s ≤ k*a) :
    candidateMinimum k a s = candidateMinimum a k s := by
  have aux {k a s : ℕ} (hs : s ≤ k*a) : candidateMinimum a k s ≤ candidateMinimum k a s := by
    obtain ⟨⟨g, _, hm, hw, he⟩, _⟩ := candidateMinimum_correct hs
    have hb i : rows g i ≤ a := (rows_le_mass g i).trans_eq hm
    have hle := (candidateMinimum_correct (k := a) (a := k) (s := s) (by simpa [Nat.mul_comm] using hs)).2
      (transposeRows a (rows g)) (transposeRows_monotone _) (transposeRows_le (rows g))
      ((transposeRows_area (rows g) hb).trans ((rows_area g).trans hw))
    rwa [← shapeScore_transpose (rows g) (rows_mono g) hb, ← he] at hle
  exact Nat.le_antisymm (aux (by simpa [Nat.mul_comm] using hs)) (aux hs)

end MO331279
end

section
open OMA.S_mo_331279 in
theorem OMA.solution : type_of% @OMA.S_mo_331279.main := by
  decide +kernel
end

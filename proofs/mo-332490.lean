import OMAStatements.S_mo_332490
import Mathlib

/-!
# Integral volume and modular subset counts

Source: Turbo, MathOverflow question 332490
https://mathoverflow.net/questions/332490

Formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- CutDefs
section
open MeasureTheory Set
noncomputable section
namespace MO332490
variable {n : ℕ}

def cut (a : Fin n → ℝ) (B : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ a i) ∧ ∑ i, x i ≤ B}

def cutVol (a : Fin n → ℝ) (B : ℝ) : ℝ := volume.real (cut a B)

def prism (a : Fin n → ℝ) (B L : ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  cut a B ×ˢ Icc 0 L

end MO332490
end
end

-- BoxProduct
section
open MeasureTheory Set
noncomputable section
namespace MO332490
variable {n : ℕ}

theorem prism_volume (a : Fin n → ℝ) (B L : ℝ) (hL : 0 ≤ L) :
    volume.real (prism a B L) = L * cutVol a B := by
  change ((volume.prod volume) (cut a B ×ˢ Icc 0 L)).toReal = _
  rw [Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hL,mul_comm]
  rfl

end MO332490
end
end

-- Vertices
section
open Set
noncomputable section
namespace MO332490

variable {n : ℕ}

private theorem extreme_zero_shift {S : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ S.extremePoints ℝ) (d : Fin n → ℝ)
    (hp : x+d ∈ S) (hm : x-d ∈ S) : d=0 := by
  have he : x+d=x := hx.2 hp hm
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩
  exact add_left_cancel (show x+d=x+0 by rw [he,add_zero])

private theorem shift_mem {a x : Fin n → ℝ} {B : ℝ} (d : Fin n → ℝ)
    (hd : ∀ i, |d i| ≤ min (x i) (a i-x i)) (hs : |∑ i, d i| ≤ B-∑ i, x i) :
    x+d ∈ cut a B ∧ x-d ∈ cut a B := by
  have h (i : Fin n) := le_min_iff.mp (hd i)
  have hl (i : Fin n) := le_abs_self (d i)
  have hr (i : Fin n) := neg_le_abs (d i)
  simp only [cut,mem_ofPred_eq,Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  exact ⟨⟨fun i => ⟨by linarith [h i,hr i],by linarith [h i,hl i]⟩,by linarith⟩,
    ⟨fun i => ⟨by linarith [h i,hl i],by linarith [h i,hr i]⟩,by linarith⟩⟩

theorem cut_interior_tight {a x : Fin n → ℝ} {B : ℝ} (hx : x ∈ (cut a B).extremePoints ℝ)
    {i : Fin n} (hi : 0 < x i ∧ x i < a i) : ∑ j, x j = B := by
  by_contra he
  have hlt := lt_of_le_of_ne hx.1.2 he
  let t := min (min (x i) (a i-x i)) (B-∑ j, x j)
  have ht : 0<t := lt_min (lt_min hi.1 (sub_pos.mpr hi.2)) (sub_pos.mpr hlt)
  let d : Fin n → ℝ := fun j => if j=i then t else 0
  have h : x+d ∈ cut a B ∧ x-d ∈ cut a B := by
    apply shift_mem
    · intro j
      by_cases hj : j=i
      · subst j
        simpa only [d,if_true,abs_of_pos ht] using (show t ≤ min (x i) (a i-x i) from min_le_left _ _)
      · simpa [d,hj] using le_min (hx.1.1 j).1 (sub_nonneg.mpr (hx.1.1 j).2)
    · simpa [d,abs_of_pos ht] using (show t ≤ B-∑ j, x j from min_le_right _ _)
  have hz := congrFun (extreme_zero_shift hx d h.1 h.2) i
  exact ht.ne' (by simpa [d] using hz)

theorem cut_interior_unique {a x : Fin n → ℝ} {B : ℝ} (hx : x ∈ (cut a B).extremePoints ℝ)
    {i j : Fin n} (hi : 0 < x i ∧ x i < a i) (hj : 0 < x j ∧ x j < a j) : i=j := by
  by_contra hij
  let t := min (min (x i) (a i-x i)) (min (x j) (a j-x j))
  have ht : 0<t := lt_min (lt_min hi.1 (sub_pos.mpr hi.2)) (lt_min hj.1 (sub_pos.mpr hj.2))
  let d : Fin n → ℝ := fun k => (if k=i then t else 0)-(if k=j then t else 0)
  have h : x+d ∈ cut a B ∧ x-d ∈ cut a B := by
    apply shift_mem
    · intro k
      by_cases hk : k=i
      · subst k
        simpa [d,hij,abs_of_pos ht] using (show t ≤ min (x i) (a i-x i) from min_le_left _ _)
      by_cases hk' : k=j
      · subst k
        simpa [d,Ne.symm hij,abs_of_pos ht] using (show t ≤ min (x j) (a j-x j) from min_le_right _ _)
      simpa [d,hk,hk'] using le_min (hx.1.1 k).1 (sub_nonneg.mpr (hx.1.1 k).2)
    · simp [d,Finset.sum_sub_distrib,sub_nonneg.mpr hx.1.2]
  have hz := congrFun (extreme_zero_shift hx d h.1 h.2) i
  exact ht.ne' (by simpa [d,hij] using hz)

theorem cut_integral (a : Fin n → ℕ) (B : ℕ) {x}
    (hx : x ∈ (cut (fun i => (a i:ℝ)) B).extremePoints ℝ) (i : Fin n) :
    ∃ z : ℕ, x i=z := by
  have endpoint (j : Fin n) (h : ¬ (0<x j ∧ x j<a j)) : ∃ z : ℕ, x j=z := by
    obtain ⟨hl,hu⟩ := hx.1.1 j
    rcases hl.eq_or_lt with he|he
    · exact ⟨0,by simpa using he.symm⟩
    exact ⟨a j,le_antisymm hu (le_of_not_gt fun hh => h ⟨he,hh⟩)⟩
  by_cases hi : 0<x i ∧ x i<a i
  · have h (j : Fin n) (hj : j ∈ Finset.univ.erase i) : ∃ z : ℕ, x j=z :=
      endpoint j (fun he => (Finset.mem_erase.mp hj).1 (cut_interior_unique hx he hi))
    choose! z hz using h
    let m := ∑ j ∈ Finset.univ.erase i, z j
    have hm : (m:ℝ) = ∑ j ∈ Finset.univ.erase i, x j := by
      unfold m
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun j hj => (hz j hj).symm)
    have hsum := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
    rw [cut_interior_tight hx hi,← hm] at hsum
    have hle : m ≤ B := by exact_mod_cast (show (m:ℝ) ≤ B by linarith [hi.1])
    exact ⟨B-m,by rw [Nat.cast_sub hle]; linarith⟩
  · exact endpoint i hi

private theorem extreme_factors {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {S : Set E} {T : Set F} {x : E × F} (hx : x ∈ (S ×ˢ T).extremePoints ℝ) :
    x.1 ∈ S.extremePoints ℝ ∧ x.2 ∈ T.extremePoints ℝ := by
  refine ⟨⟨hx.1.1,?_⟩,⟨hx.1.2,?_⟩⟩
  · rintro y hy z hz ⟨a,b,ha,hb,hab,he⟩
    have hh : (y,x.2)=x := hx.2 (mem_prod.mpr ⟨hy,hx.1.2⟩) (show (z,x.2) ∈ S ×ˢ T from ⟨hz,hx.1.2⟩)
      ⟨a,b,ha,hb,hab,Prod.ext he (show a • x.2+b • x.2=x.2 by rw [← add_smul,hab,one_smul])⟩
    exact congrArg Prod.fst hh
  · rintro y hy z hz ⟨a,b,ha,hb,hab,he⟩
    have hh : (x.1,y)=x := hx.2 (mem_prod.mpr ⟨hx.1.1,hy⟩) (show (x.1,z) ∈ S ×ˢ T from ⟨hx.1.1,hz⟩)
      ⟨a,b,ha,hb,hab,Prod.ext (show a • x.1+b • x.1=x.1 by rw [← add_smul,hab,one_smul]) he⟩
    exact congrArg Prod.snd hh

theorem prism_integral (a : Fin n → ℕ) (B L : ℕ) {x}
    (hx : x ∈ (prism (fun i => (a i:ℝ)) B L).extremePoints ℝ) :
    (∀ i, ∃ z : ℕ, x.1 i=z) ∧ ∃ z : ℕ, x.2=z := by
  obtain ⟨h₁,h₂⟩ := extreme_factors hx
  refine ⟨cut_integral a B h₁,?_⟩
  rw [Set.extremePoints_Icc (by positivity : (0:ℝ) ≤ L)] at h₂
  rcases h₂ with h|h
  · exact ⟨0,by simpa using h⟩
  · exact ⟨L,h⟩

end MO332490
end
end

-- Halfspaces
section
open Set
noncomputable section
namespace MO332490
variable {n : ℕ}

/-- The extra row is the single sum constraint. Each coordinate including the
prism height contributes one lower and one upper bound. -/
abbrev Row (n : ℕ) := Option ((Fin n ⊕ Unit) × Bool)

theorem row_card (n : ℕ) : Fintype.card (Row n) = 2*n+3 := by
  simp [Row]
  omega

def rowData (a : Fin n → ℕ) (B L : ℕ) : Row n → (Fin n → ℤ) × ℤ × ℕ
  | none => (fun _ => 1,0,B)
  | some (.inl i,false) => (fun j => if i=j then -1 else 0,0,0)
  | some (.inl i,true) => (fun j => if i=j then 1 else 0,0,a i)
  | some (.inr _,false) => (fun _ => 0,-1,0)
  | some (.inr _,true) => (fun _ => 0,1,L)

def satisfiesRow (r : (Fin n → ℤ) × ℤ × ℕ) (x : (Fin n → ℝ) × ℝ) : Prop :=
  (∑ i, (r.1 i : ℝ)*x.1 i) + (r.2.1 : ℝ)*x.2 ≤ r.2.2

theorem prism_rows (a : Fin n → ℕ) (B L : ℕ) (x : (Fin n → ℝ) × ℝ) :
    x ∈ prism (fun i => (a i:ℝ)) B L ↔ ∀ r, satisfiesRow (rowData a B L r) x := by
  constructor
  · rintro ⟨⟨h,hs⟩,hl,hu⟩ r
    rcases r with _|⟨i|u,b⟩
    · simpa [satisfiesRow,rowData] using hs
    · cases b
      · simpa [satisfiesRow,rowData,ite_mul] using (h i).1
      · simpa [satisfiesRow,rowData,ite_mul] using (h i).2
    · cases b
      · simpa [satisfiesRow,rowData] using hl
      · simpa [satisfiesRow,rowData] using hu
  · intro h
    exact ⟨⟨fun i => ⟨by simpa [satisfiesRow,rowData,ite_mul] using h (some (.inl i,false)),
                           by simpa [satisfiesRow,rowData,ite_mul] using h (some (.inl i,true))⟩,
            by simpa [satisfiesRow,rowData] using h none⟩,
           by simpa [satisfiesRow,rowData] using h (some (.inr (),false)),
           by simpa [satisfiesRow,rowData] using h (some (.inr (),true))⟩

theorem row_sizes (a : Fin n → ℕ) (B L : ℕ) (r : Row n) :
    let d := rowData a B L r
    (∀ i, |d.1 i| ≤ 1) ∧ |d.2.1| ≤ 1 ∧
      (d.2.2=0 ∨ d.2.2=B ∨ d.2.2=L ∨ ∃ i, d.2.2=a i) := by
  rcases r with _|⟨i|u,b⟩
  · simp [rowData]
  · cases b <;> simp [rowData] <;> grind
  · cases b <;> simp [rowData]

private theorem cut_inter (a : Fin n → ℝ) (B : ℝ) :
    cut a B = Icc 0 a ∩ {x | ∑ i, x i ≤ B} := by
  ext x
  simp only [cut,mem_ofPred_eq,mem_inter_iff,mem_Icc,Pi.le_def,Pi.zero_apply,forall_and]

theorem prism_compact (a : Fin n → ℝ) (B L : ℝ) : IsCompact (prism a B L) := by
  rw [prism,cut_inter]
  exact (isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)).prod isCompact_Icc

theorem prism_convex (a : Fin n → ℝ) (B L : ℝ) : Convex ℝ (prism a B L) := by
  rw [prism,cut_inter]
  apply Convex.prod _ (convex_Icc _ _)
  apply (convex_Icc _ _).inter
  exact convex_halfSpace_le ⟨by simp [Finset.sum_add_distrib],by simp [Finset.mul_sum]⟩ B

theorem prism_extreme_finite (a : Fin n → ℕ) (B L : ℕ) :
    ((prism (fun i => (a i:ℝ)) B L).extremePoints ℝ).Finite := by
  let f : ((i : Fin n) → Fin (a i+1)) × Fin (L+1) → (Fin n → ℝ) × ℝ :=
    fun u => (fun i => ((u.1 i).val : ℝ),u.2.val)
  apply (finite_range f).subset
  intro x hx
  obtain ⟨h,ℓ,hℓ⟩ := prism_integral a B L hx
  choose z hz using h
  have hb (i : Fin n) : z i ≤ a i := by
    have he := (hx.1.1.1 i).2
    rw [hz] at he
    change (z i : ℝ) ≤ a i at he
    exact_mod_cast he
  have hl : ℓ ≤ L := by
    have he := hx.1.2.2
    rw [hℓ] at he
    exact_mod_cast he
  exact ⟨(fun i => ⟨z i,Nat.lt_succ_of_le (hb i)⟩,⟨ℓ,Nat.lt_succ_of_le hl⟩),
    Prod.ext (funext fun i => (hz i).symm) hℓ.symm⟩

theorem prism_hull (a : Fin n → ℕ) (B L : ℕ) :
    convexHull ℝ ((prism (fun i => (a i:ℝ)) B L).extremePoints ℝ) =
      prism (fun i => (a i:ℝ)) B L := by
  have hc := ((prism_extreme_finite a B L).isCompact_convexHull ℝ).isClosed
  rw [← hc.closure_eq]
  exact closure_convexHull_extremePoints (prism_compact _ _ _) (prism_convex _ _ _)

open Filter Topology in
theorem prism_interior (a : Fin n → ℕ) (B L : ℕ) (ha : ∀ i, 0<a i) (hb : 0<B) (hl : 0<L) :
    (interior (prism (fun i => (a i:ℝ)) B L)).Nonempty := by
  let c : ℝ := 1/((n:ℝ)+2)
  let x : (Fin n → ℝ) × ℝ := (fun _ => c,1/2)
  have hc : 0<c := by unfold c; positivity
  have hc' : c<1 := (div_lt_one (by positivity : 0 < (n:ℝ)+2)).mpr (by linarith)
  have hB : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hsum : ∑ i, x.1 i < (B:ℝ) := by
    apply lt_of_lt_of_le _ hB
    simp only [x,c,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    linarith
  have hcoords : ∀ᶠ y in 𝓝 x, ∀ i, 0 ≤ y.1 i ∧ y.1 i ≤ (a i:ℝ) := by
    rw [Filter.eventually_all]
    intro i
    have hi : (1:ℝ) ≤ a i := by exact_mod_cast ha i
    have ht : Tendsto (fun y : (Fin n → ℝ) × ℝ => y.1 i) (𝓝 x) (𝓝 c) :=
      ((continuous_apply i).comp continuous_fst).tendsto x
    exact (ht.eventually_const_lt hc).and (ht.eventually_lt_const (hc'.trans_le hi)) |>.mono
      (fun _ h => ⟨h.1.le,h.2.le⟩)
  have hs := (show Continuous (fun y : (Fin n → ℝ) × ℝ => ∑ i, y.1 i) by fun_prop).tendsto x
  have ht : Tendsto Prod.snd (𝓝 x) (𝓝 (1/2:ℝ)) := continuous_snd.tendsto x
  refine ⟨x,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hcoords,hs.eventually_lt_const hsum,ht.eventually_const_lt (by norm_num : (0:ℝ)<1/2),
    ht.eventually_lt_const (by linarith : (1/2:ℝ)<L)] with y hy hz ht₁ ht₂
  exact ⟨⟨hy,hz.le⟩,ht₁.le,ht₂.le⟩

end MO332490
end
end

-- Split
section
open Finset
namespace MO332490

theorem zero_not_mem_succ {n : ℕ} (s : Finset (Fin n)) :
    (0 : Fin (n+1)) ∉ s.map (Fin.succEmb n) := by
  simp

theorem sum_finset_succ {n : ℕ} {R : Type*} [AddCommMonoid R] (f : Finset (Fin (n+1)) → R) :
    ∑ s, f s = ∑ t : Finset (Fin n),
      (f (t.map (Fin.succEmb n)) + f (insert 0 (t.map (Fin.succEmb n)))) := by
  have hu : (univ : Finset (Fin (n+1))) = insert 0 (univ.image (@Fin.succ n)) := by
    ext i
    refine Fin.cases (by simp) (fun j => ?_) i
    simp
  have hi := (image_injective (Fin.succ_injective n)).injOn (s := (univ : Finset (Finset (Fin n))))
  rw [← powerset_univ,hu,sum_powerset_insert (by simp),powerset_image,powerset_univ,
    sum_image hi,sum_image hi,sum_add_distrib]
  simp only [map_eq_image,show (Fin.succEmb n : Fin n → Fin (n+1)) = Fin.succ from rfl]

end MO332490
end

-- Signed
section
open Finset
namespace MO332490

variable {m : ℕ}

def padded (w : Fin m → ℕ) : Fin (m+1) → ℕ := Fin.cons 1 w

noncomputable def edge (M : ℕ) (w : Fin m → ℕ) (i : Fin (m+1)) : ℝ :=
  (M:ℝ) * padded w i

noncomputable def cutoff (M b : ℕ) : ℝ := (M:ℝ)*b+1

def solutions (w : Fin m → ℕ) (b : ℕ) :=
  univ.filter (fun s : Finset (Fin m) => ∑ i ∈ s, w i = b)

def solutionCount (w : Fin m → ℕ) (b : ℕ) := (solutions w b).card

def signedCount (w : Fin m → ℕ) (b : ℕ) : ℤ :=
  ∑ s : Finset (Fin m), if ∑ i ∈ s, w i = b then (-1:ℤ)^s.card else 0

def cutTerm (M b k d : ℕ) : ℤ :=
  (max ((M:ℤ)*b+1-(M:ℤ)*k) 0)^d

def numerator (M : ℕ) (w : Fin m → ℕ) (b : ℕ) : ℤ :=
  ∑ s : Finset (Fin (m+1)), (-1:ℤ)^s.card * cutTerm M b (∑ i ∈ s, padded w i) (m+1)

theorem cutTerm_mod (M b k d : ℕ) (hm : 0 < M) (hd : 0 < d) :
    (cutTerm M b k d : ZMod M) = if k ≤ b then 1 else 0 := by
  unfold cutTerm
  have hm' : (1:ℤ) ≤ M := by exact_mod_cast hm
  split
  next h =>
    have hl := mul_le_mul_of_nonneg_left (show (k:ℤ) ≤ b by exact_mod_cast h) (show (0:ℤ) ≤ M by omega)
    rw [max_eq_left (by linarith)]
    simp
  next h =>
    have hl := mul_le_mul_of_nonneg_left (show (b:ℤ)+1 ≤ k by omega) (show (0:ℤ) ≤ M by omega)
    rw [max_eq_right (by linarith),zero_pow hd.ne',Int.cast_zero]

theorem numerator_mod (M : ℕ) (hm : 0 < M) (w : Fin m → ℕ) (b : ℕ) :
    (numerator M w b : ZMod M) = (signedCount w b : ZMod M) := by
  rw [numerator,signedCount,sum_finset_succ,Int.cast_sum,Int.cast_sum]
  apply sum_congr rfl
  intro s _
  have he : (∑ i ∈ s.map (Fin.succEmb m), padded w i) = ∑ i ∈ s, w i := by
    rw [sum_map]
    simp [padded]
  rw [sum_insert (zero_not_mem_succ _),he,card_insert_of_notMem (zero_not_mem_succ _),card_map]
  have hz : padded w 0 = 1 := rfl
  rw [hz,Int.cast_add,Int.cast_mul,Int.cast_mul,cutTerm_mod _ _ _ _ hm (by omega),
    cutTerm_mod _ _ _ _ hm (by omega),pow_succ]
  by_cases h : ∑ i ∈ s, w i = b
  · simp [h]
  · have hh : (1 + ∑ i ∈ s, w i ≤ b) ↔ (∑ i ∈ s, w i ≤ b) := by omega
    by_cases hl : ∑ i ∈ s, w i ≤ b <;> simp [h,hh,hl]

theorem numerator_real (M : ℕ) (w : Fin m → ℕ) (b : ℕ) :
    (numerator M w b : ℝ) =
      ∑ s : Finset (Fin (m+1)), (-1:ℝ)^s.card *
        (max (cutoff M b - ∑ i ∈ s,edge M w i) 0)^(m+1) := by
  simp [numerator,cutTerm,cutoff,edge,← mul_sum]

theorem signedCount_mod_two (w : Fin m → ℕ) (b : ℕ) :
    (signedCount w b : ZMod 2) = (solutionCount w b : ZMod 2) := by
  have he : (-1 : ZMod 2) = 1 := by decide
  simp [signedCount,solutionCount,solutions,he]

theorem signedCount_fixed {w : Fin m → ℕ} {b k : ℕ}
    (hk : ∀ s ∈ solutions w b, s.card = k) :
    signedCount w b = (-1:ℤ)^k * solutionCount w b := by
  rw [signedCount,← sum_filter]
  change ∑ s ∈ solutions w b, (-1:ℤ)^s.card = _
  rw [sum_congr rfl (g := fun _ => (-1:ℤ)^k) (fun s hs => by rw [hk s hs])]
  simp [solutionCount,mul_comm]

end MO332490
end

-- Slice
section
open MeasureTheory Set
namespace MO332490
variable {n : ℕ}

private theorem compact_slice (a : Fin n → ℝ) (B : ℝ) : IsCompact (cut a B) := by
  have he : cut a B = Icc 0 a ∩ {x | ∑ i, x i ≤ B} := by
    ext x
    simp only [cut,mem_ofPred_eq,mem_inter_iff,mem_Icc,Pi.le_def,Pi.zero_apply,forall_and]
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)

private theorem section_mem (a : Fin (n+1) → ℝ) (B t : ℝ) (y : Fin n → ℝ) :
    Fin.cons t y ∈ cut a B ↔ t ∈ Icc 0 (a 0) ∧ y ∈ cut (fun i => a i.succ) (B-t) := by
  simp only [cut,mem_ofPred_eq,mem_Icc,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.sum_univ_succ,le_sub_iff_add_le,add_comm t,and_assoc]

theorem cut_slice (a : Fin (n+1) → ℝ) (B : ℝ) :
    cutVol a B = ∫ t in Ioc 0 (a 0), cutVol (fun i => a i.succ) (B-t) := by
  let f := (cut a B).indicator (1 : (Fin (n+1) → ℝ) → ℝ)
  have hc := compact_slice a B
  have hf : Integrable f volume :=
    (integrable_indicator_iff hc.measurableSet).mpr (integrableOn_const hc.measure_lt_top.ne)
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have hint := (e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  have eq := e.integral_comp' f
  rw [cutVol,← integral_indicator_one hc.measurableSet,← eq,← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine (integral_prod _ hint).trans ?_
  apply integral_congr_ae
  filter_upwards with t
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Fin.zero_succAbove,Equiv.coe_fn_mk,Function.comp_apply]
  by_cases ht : t ∈ Icc 0 (a 0)
  · rw [indicator_of_mem ht,cutVol,← integral_indicator_one (compact_slice _ _).measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    change (cut a B).indicator 1 (Fin.cons t y) = _
    by_cases hy : y ∈ cut (fun i => a i.succ) (B-t)
    · rw [indicator_of_mem ((section_mem a B t y).mpr ⟨ht,hy⟩),indicator_of_mem hy]
      rfl
    · rw [indicator_of_notMem (fun h => hy ((section_mem a B t y).mp h).2),indicator_of_notMem hy]
  · rw [indicator_of_notMem ht]
    simp [f,section_mem,ht]

end MO332490
end

-- Truncated
section
open MeasureTheory Set
noncomputable section
namespace MO332490

def truncated (n : ℕ) (b : ℝ) : ℝ := if 0 ≤ b then b^n else 0

private theorem truncated_indicator (n : ℕ) (b : ℝ) :
    (fun t => truncated n (b-t)) = (Iic b).indicator (fun t => (b-t)^n) := by
  ext t
  simp [truncated,Set.indicator,sub_nonneg]

theorem truncated_integrable (n : ℕ) (a b : ℝ) :
    IntegrableOn (fun t => truncated n (b-t)) (Ioc 0 a) volume := by
  rw [truncated_indicator]
  exact ((show Continuous (fun t : ℝ => (b-t)^n) by fun_prop).integrableOn_Icc
    (μ := volume) (a := 0) (b := a) |>.mono_set Ioc_subset_Icc_self).indicator measurableSet_Iic

private theorem integrate_power (n : ℕ) (b c : ℝ) (hc : 0 ≤ c) :
    ((n:ℝ)+1) * (∫ t in Ioc 0 c, (b-t)^n) = b^(n+1) - (b-c)^(n+1) := by
  have hd (x : ℝ) : HasDerivAt (fun t => -(b-t)^(n+1)) (((n:ℝ)+1)*(b-x)^n) x := by
    have h := (((hasDerivAt_id' x).const_sub b).pow (n+1)).neg
    change HasDerivAt (fun t => -(b-t)^(n+1)) _ x at h
    simpa using h
  rw [← intervalIntegral.integral_of_le hc, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((show Continuous (fun t => ((n:ℝ)+1)*(b-t)^n) by fun_prop).intervalIntegrable _ _)]
  rw [sub_zero]
  ring

theorem integrate_truncated (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    ((n:ℝ)+1) * (∫ t in Ioc 0 a, truncated n (b-t)) =
      truncated (n+1) b - truncated (n+1) (b-a) := by
  have he : Ioc 0 a ∩ Iic b = Ioc 0 (min a b) := by
    ext x
    simp
  rw [show (fun t => truncated n (b-t)) = _ from truncated_indicator n b,
    setIntegral_indicator measurableSet_Iic,he]
  by_cases hb : 0 ≤ b
  · rw [integrate_power n b _ (le_min ha hb),truncated,if_pos hb,truncated]
    split
    · rename_i h
      rw [min_eq_left (sub_nonneg.mp h)]
    · rename_i h
      rw [min_eq_right (by linarith : b ≤ a),sub_self,zero_pow (Nat.succ_ne_zero n)]
  · rw [Ioc_eq_empty (not_lt_of_ge ((min_le_right a b).trans (le_of_not_ge hb))),setIntegral_empty,
      truncated,if_neg hb,truncated,if_neg (by linarith)]
    ring

end MO332490
end
end

-- CutVolume
section
open MeasureTheory Set
namespace MO332490

private theorem cut_zero (a : Fin 0 → ℝ) (B : ℝ) :
    cutVol a B = truncated 0 B := by
  by_cases h : 0 ≤ B
  · have he : cut a B = univ := by ext x; simp [cut,h]
    rw [cutVol,he,Measure.real,truncated,if_pos h,pow_zero]
    change ((Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) univ).toReal = 1
    rw [Measure.pi_empty_univ,ENNReal.toReal_one]
  · have he : cut a B = ∅ := by ext x; simp [cut,h]
    simp [cutVol,he,truncated,h]

theorem cut_truncated (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (B : ℝ) :
    (n.factorial:ℝ) * cutVol a B =
      ∑ s : Finset (Fin n), (-1:ℝ)^s.card * truncated n (B - ∑ i ∈ s, a i) := by
  induction n generalizing B with
  | zero =>
    have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext s
      exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (Subsingleton.elim _ _))
    rw [hu,Finset.sum_singleton]
    simp [cut_zero]
  | succ n ih =>
    let b := fun i : Fin n => a i.succ
    let w := fun s : Finset (Fin n) => B - ∑ i ∈ s, b i
    have hi (t : ℝ) : (n.factorial:ℝ) * cutVol b (B-t) =
        ∑ s : Finset (Fin n), (-1:ℝ)^s.card * truncated n (w s-t) := by
      rw [ih b (fun i => ha i.succ)]
      apply Finset.sum_congr rfl
      intro s _
      dsimp [w]
      rw [sub_right_comm B]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_assoc,cut_slice,
      ← integral_const_mul]
    change ((n:ℝ)+1) * (∫ t in Ioc 0 (a 0), (n.factorial:ℝ) * cutVol b (B-t)) = _
    simp_rw [hi]
    rw [integral_finsetSum,Finset.mul_sum,sum_finset_succ]
    · apply Finset.sum_congr rfl
      intro s _
      rw [integral_const_mul,mul_left_comm,integrate_truncated n _ _ (ha 0).le,
        Finset.card_insert_of_notMem (zero_not_mem_succ s),
        Finset.sum_insert (zero_not_mem_succ s),Finset.card_map,Finset.sum_map,pow_succ]
      simp only [show (Fin.succEmb n : Fin n → Fin (n+1)) = Fin.succ from rfl]
      dsimp [w,b]
      rw [show B - (a 0 + ∑ i ∈ s, a i.succ) = B - (∑ i ∈ s, a i.succ) - a 0 by ring]
      ring
    · intro s _
      exact (truncated_integrable n (a 0) (w s)).const_mul _

theorem cut_formula (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (B : ℝ) (hB : 0 < B) :
    (n.factorial:ℝ) * cutVol a B =
      ∑ s : Finset (Fin n), (-1:ℝ)^s.card * (max (B - ∑ i ∈ s, a i) 0)^n := by
  rw [cut_truncated n a ha]
  apply Finset.sum_congr rfl
  intro s _
  unfold truncated
  split
  · rename_i h
    rw [max_eq_left h]
  · rename_i h
    have hn : n ≠ 0 := by
      rintro rfl
      rw [show s = ∅ from Subsingleton.elim _ _, Finset.sum_empty, sub_zero] at h
      exact h hB.le
    rw [max_eq_right (le_of_not_ge h),zero_pow hn]

end MO332490
end

-- Reduction
section
open MeasureTheory
noncomputable section
namespace MO332490
variable {m : ℕ}

def encoded (M : ℕ) (w : Fin m → ℕ) (b : ℕ) :=
  prism (edge M w) (cutoff M b) (((m+1).factorial/M:ℕ):ℝ)

theorem edge_pos {M : ℕ} (hm : 0 < M) {w : Fin m → ℕ} (hw : ∀ i, 0 < w i)
    (i : Fin (m+1)) : 0 < edge M w i := by
  apply mul_pos (by exact_mod_cast hm)
  have hp : 0 < padded w i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [padded]
    · simpa [padded] using hw j
  exact_mod_cast hp

theorem numerator_eq_volume {M : ℕ} (hm : 0 < M) (hd : M ∣ (m+1).factorial)
    {w : Fin m → ℕ} (hw : ∀ i, 0 < w i) (b : ℕ) :
    (numerator M w b : ℝ) = (M:ℝ) * volume.real (encoded M w b) := by
  have he : (M:ℝ) * (((m+1).factorial/M:ℕ):ℝ) = (m+1).factorial := by
    exact_mod_cast Nat.mul_div_cancel' hd
  rw [numerator_real, ← cut_formula (m+1) _ (edge_pos hm hw) _ (by unfold cutoff; positivity),
    encoded,prism_volume _ _ _ (by positivity), ← mul_assoc,he]

theorem integral_iff_signed {M : ℕ} (hm : 0 < M) (hd : M ∣ (m+1).factorial)
    {w : Fin m → ℕ} (hw : ∀ i, 0 < w i) (b : ℕ) :
    (∃ z : ℤ, volume.real (encoded M w b) = z) ↔ (M:ℤ) ∣ signedCount w b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← numerator_mod M hm w b,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he := numerator_eq_volume hm hd hw b
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [hz] at he
    exact_mod_cast he
  · rintro ⟨z,hz⟩
    refine ⟨z,mul_left_cancel₀ (show (M:ℝ) ≠ 0 by positivity) ?_⟩
    rw [← he,hz]
    simp

theorem integral_iff_even (hm : 0 < m) {w : Fin m → ℕ} (hw : ∀ i, 0 < w i) (b : ℕ) :
    (∃ z : ℤ, volume.real (encoded 2 w b) = z) ↔ Even (solutionCount w b) := by
  rw [integral_iff_signed (by decide) (Nat.dvd_factorial (by decide) (by omega)) hw,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd,signedCount_mod_two,even_iff_two_dvd]
  have he := ZMod.intCast_zmod_eq_zero_iff_dvd (solutionCount w b : ℤ) 2
  rw [Int.natCast_dvd_natCast,Int.cast_natCast] at he
  exact he

theorem integral_iff_fixed {M : ℕ} (hm : 0 < M) (hd : M ∣ (m+1).factorial)
    {w : Fin m → ℕ} (hw : ∀ i, 0 < w i) (b : ℕ) {k : ℕ}
    (hk : ∀ s ∈ solutions w b, s.card = k) :
    (∃ z : ℤ, volume.real (encoded M w b) = z) ↔ M ∣ solutionCount w b := by
  rw [integral_iff_signed hm hd hw,signedCount_fixed hk,← Int.natCast_dvd_natCast]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_neg_one,neg_mul,dvd_neg]
    exact ih
end MO332490
end
end

-- Digits
section
open Finset
namespace MO332490

def pack {n : ℕ} (f : Fin n → ℕ) := ∑ i, f i * 8 ^ i.val

theorem pack_succ {n : ℕ} (f : Fin (n+1) → ℕ) :
    pack f = f 0 + (pack (fun i => f i.succ)) * 8 := by
  rw [pack,Fin.sum_univ_succ,pack,sum_mul]
  simp [pow_succ,mul_assoc]

theorem pack_lt {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < 8) : pack f < 8^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ,pow_succ]
    have := ih (fun i => f i.succ) (fun i => hf i.succ)
    have := hf 0
    omega

theorem pack_injective {n : ℕ} {f g : Fin n → ℕ} (hf : ∀ i, f i < 8)
    (hg : ∀ i, g i < 8) (e : pack f = pack g) : f = g := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [pack_succ,pack_succ] at e
    have hf0 := hf 0
    have hg0 := hg 0
    have he : f 0 = g 0 := by omega
    have ht : (fun i : Fin n => f i.succ) = (fun i => g i.succ) :=
      ih (fun i => hf i.succ) (fun i => hg i.succ) (by omega)
    funext i
    exact Fin.cases he (fun j => congrFun ht j) i

theorem pack_pos {n : ℕ} {f : Fin n → ℕ} (i : Fin n) (hi : 0 < f i) :
    0 < pack f := by
  apply lt_of_lt_of_le (show 0 < f i * 8^i.val by positivity)
  exact single_le_sum (f := fun j => f j * 8^j.val) (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem pack_sum {n : ℕ} {I : Type*} (s : Finset I) (f : I → Fin n → ℕ) :
    ∑ i ∈ s, pack (f i) = pack (fun j => ∑ i ∈ s, f i j) := by
  simp_rw [pack,sum_mul]
  exact sum_comm
end MO332490
end

-- CNF
section
open Finset
namespace MO332490

abbrev CNF (v c : ℕ) := Fin c → Fin 3 → Fin v × Bool
variable {v c d : ℕ}

def satisfies (F : CNF v c) (x : Fin v → Bool) : Prop :=
  ∀ j, ∃ l, x (F j l).1 = (F j l).2

instance (F : CNF v c) (x : Fin v → Bool) : Decidable (satisfies F x) := by
  unfold satisfies
  infer_instance

def satCount (F : CNF v c) := (univ.filter (satisfies F)).card

namespace Radix
abbrev Item (v c d : ℕ) := (Fin v × Bool) ⊕ (Fin c × Fin 3) ⊕ Fin d
abbrev Col (v c d : ℕ) := Fin v ⊕ Fin c ⊕ Fin c ⊕ Fin d
abbrev var (i : Fin v) (b : Bool) : Item v c d := .inl (i,b)
abbrev slack (j : Fin c) (l : Fin 3) : Item v c d := .inr (.inl (j,l))
abbrev pad (k : Fin d) : Item v c d := .inr (.inr k)

def hits (F : CNF v c) (z : Item v c d → ℕ) (j : Fin c) :=
  ∑ l : Fin 3, z (.inl (F j l))

def digit (F : CNF v c) (z : Item v c d → ℕ) : Col v c d → ℕ
  | .inl i => z (var i true) + z (var i false)
  | .inr (.inl j) => z (slack j 0) + z (slack j 1) + z (slack j 2)
  | .inr (.inr (.inl j)) => hits F z j + z (slack j 1) + 2 * z (slack j 2)
  | .inr (.inr (.inr k)) => z (pad k)

def target : Col v c d → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 3
  | .inr (.inr (.inr _)) => 0

def truth (F : CNF v c) (x : Fin v → Bool) (j : Fin c) :=
  ∑ l : Fin 3, if x (F j l).1 = (F j l).2 then 1 else 0

def canon (F : CNF v c) (x : Fin v → Bool) : Item v c d → ℕ
  | .inl (i,b) => if x i = b then 1 else 0
  | .inr (.inl (j,l)) => if truth F x j + l.val = 3 then 1 else 0
  | .inr (.inr _) => 0

def decode (z : Item v c d → ℕ) (i : Fin v) := decide (z (var i true) = 1)

lemma truth_pos (F : CNF v c) (x : Fin v → Bool) (j : Fin c) :
    0 < truth F x j ↔ ∃ l, x (F j l).1 = (F j l).2 := by
  rw [truth,sum_boole,Nat.cast_id,card_pos]
  simp [Finset.Nonempty]

lemma truth_le (F : CNF v c) (x : Fin v → Bool) (j : Fin c) :
    truth F x j ≤ 3 := by
  rw [truth,Fin.sum_univ_three]
  split_ifs <;> omega

lemma canon_le (F : CNF v c) (x : Fin v → Bool) (i : Item v c d) : canon F x i ≤ 1 := by
  rcases i with ⟨i,b⟩|⟨j,l⟩|k <;> simp [canon] <;> split <;> omega

lemma decode_canon (F : CNF v c) (x : Fin v → Bool) :
    decode (d:=d) (canon F x) = x := by
  funext i
  cases h : x i <;> simp [decode,canon,h]

lemma canon_digit (F : CNF v c) (x : Fin v → Bool) (hx : satisfies F x) :
    digit F (canon F x) = target (d:=d) := by
  funext i
  rcases i with i|j|j|k
  · cases h : x i <;> simp [digit,target,canon,h]
  · have hh := (truth_pos F x j).mpr (hx j)
    have hl := truth_le F x j
    simp [digit,target,canon]
    split_ifs <;> omega
  · have hh := (truth_pos F x j).mpr (hx j)
    have hl := truth_le F x j
    have he : hits F (canon (d:=d) F x) j = truth F x j := rfl
    simp [digit,target,he,canon]
    split_ifs <;> omega
  · rfl

lemma digit_decode (F : CNF v c) (z : Item v c d → ℕ) (hz : digit F z = target) :
    satisfies F (decode z) ∧ canon F (decode z) = z := by
  have hv (i : Fin v) (b : Bool) : (if decode z i = b then 1 else 0) = z (var i b) := by
    have h : z (var i true) + z (var i false) = 1 := congrFun hz (.inl i)
    cases b <;> by_cases e : z (var i true) = 1 <;> simp [decode,e] <;> omega
  have hh (j : Fin c) : truth F (decode z) j = hits F z j := by
    apply sum_congr rfl
    intro l _
    exact hv _ _
  have hsl (j : Fin c) : 0 < truth F (decode z) j ∧
      ∀ l : Fin 3, (if truth F (decode z) j + l.val = 3 then 1 else 0) = z (slack j l) := by
    have h1 : z (slack j 0) + z (slack j 1) + z (slack j 2) = 1 :=
      congrFun hz (.inr (.inl j))
    have h2 : hits F z j + z (slack j 1) + 2*z (slack j 2) = 3 :=
      congrFun hz (.inr (.inr (.inl j)))
    rw [hh]
    refine ⟨by omega,fun l => ?_⟩
    fin_cases l <;> simp <;> split_ifs <;> omega
  refine ⟨fun j => (truth_pos F _ j).mp (hsl j).1,?_⟩
  funext i
  rcases i with ⟨i,b⟩|⟨j,l⟩|k
  · exact hv i b
  · exact (hsl j).2 l
  · exact (congrFun hz (.inr (.inr (.inr k)))).symm

end Radix
end MO332490
end

-- Encoding
section
open Finset
namespace MO332490
namespace Radix
variable {v c d m n : ℕ} (F : CNF v c)
    (e : Item v c d ≃ Fin m) (j : Fin n ≃ Col v c d)

def bit (s : Finset (Fin m)) (i : Item v c d) : ℕ := if e i ∈ s then 1 else 0

def coeff (a : Fin m) := pack (fun k => digit F (bit e {a}) (j k))

def goalNum (j : Fin n ≃ Col v c d) := pack (fun k => target (j k))

lemma bit_le (s : Finset (Fin m)) (i : Item v c d) : bit e s i ≤ 1 := by unfold bit; split <;> omega

lemma digit_small (s : Finset (Fin m)) (k : Col v c d) : digit F (bit e s) k < 8 := by
  have h := bit_le e s
  rcases k with i|a|a|l
  · change bit e s (var i true) + bit e s (var i false) < 8
    have := h (var i true)
    have := h (var i false)
    omega
  · have h0 := h (slack a 0)
    have h1 := h (slack a 1)
    have h2 := h (slack a 2)
    simp only [digit]
    omega
  · have h0 := h (.inl (F a 0))
    have h1 := h (.inl (F a 1))
    have h2 := h (.inl (F a 2))
    have h3 := h (slack a 1)
    have h4 := h (slack a 2)
    simp only [digit,hits,Fin.sum_univ_three]
    omega
  · exact lt_of_le_of_lt (h (pad l)) (by decide)

lemma target_small (k : Col v c d) : target k < 8 := by
  rcases k with _|_|_|_ <;> norm_num [target]

lemma digit_sum (s : Finset (Fin m)) (k : Col v c d) :
    ∑ a ∈ s, digit F (bit e {a}) k = digit F (bit e s) k := by
  have h (i) : ∑ a ∈ s, bit e {a} i = bit e s i := by
    simp only [bit,mem_singleton]
    exact sum_ite_eq s (e i) (fun _ => 1)
  rcases k with _|_|_|_ <;> simp only [digit,hits,Fin.sum_univ_three,sum_add_distrib,← mul_sum,h]

lemma coeff_pos (a : Fin m) : 0 < coeff F e j a := by
  obtain ⟨u,rfl⟩ := e.surjective a
  suffices ∃ k, 0 < digit F (bit e {e u}) k by
    obtain ⟨k,hk⟩ := this
    apply pack_pos (j.symm k)
    simpa using hk
  rcases u with ⟨i,b⟩|⟨a,l⟩|k
  · refine ⟨.inl i,?_⟩
    cases b <;> simp [digit,bit,var]
  · refine ⟨.inr (.inl a),?_⟩
    fin_cases l <;> simp [digit,bit,slack]
  · exact ⟨.inr (.inr (.inr k)),by simp [digit,bit,pad]⟩

lemma solution_iff (s : Finset (Fin m)) :
    s ∈ solutions (coeff F e j) (goalNum j) ↔ digit F (bit e s) = target := by
  simp only [solutions,mem_filter,mem_univ,true_and,coeff,goalNum,pack_sum,digit_sum]
  constructor
  · intro h
    have eq := pack_injective (fun k => digit_small F e s (j k))
      (fun k => target_small (j k)) h
    funext k
    simpa using congrFun eq (j.symm k)
  · intro h
    rw [h]

def chooseSet (x : Fin v → Bool) := univ.filter (fun a => canon F x (e.symm a) = 1)

lemma bit_choose (x : Fin v → Bool) : bit e (chooseSet F e x) = canon F x := by
  funext i
  simp only [bit,chooseSet,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply]
  have := canon_le F x i
  split <;> omega

lemma encoding_count : solutionCount (coeff F e j) (goalNum j) = satCount F := by
  apply card_bij' (fun s _ => decode (bit e s)) (fun x _ => chooseSet F e x)
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _,(digit_decode F _ ((solution_iff F e j s).mp hs)).1⟩
  · intro x hx
    rw [solution_iff,bit_choose]
    exact canon_digit F x (mem_filter.mp hx).2
  · intro s hs
    have hh := (digit_decode F _ ((solution_iff F e j s).mp hs)).2
    ext a
    simp [chooseSet,hh,bit]
  · intro x _
    rw [bit_choose,decode_canon]

lemma encoding_size (s : Finset (Fin m)) (hs : s ∈ solutions (coeff F e j) (goalNum j)) :
    s.card = v+c := by
  have h := (solution_iff F e j s).mp hs
  have hv (i : Fin v) : bit e s (var i true) + bit e s (var i false) = 1 := congrFun h (.inl i)
  have hc (a : Fin c) : bit e s (slack a 0) + bit e s (slack a 1) + bit e s (slack a 2) = 1 :=
    congrFun h (.inr (.inl a))
  have hd (k : Fin d) : bit e s (pad k) = 0 := congrFun h (.inr (.inr (.inr k)))
  have he : ∑ i, bit e s i = s.card := by
    rw [show (∑ i, bit e s i) = ∑ a : Fin m, if a ∈ s then 1 else 0 from
      e.sum_comp (fun a => if a ∈ s then 1 else 0)]
    simp
  rw [← he,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Fin.sum_univ_three]
  change (∑ i, (bit e s (var i true) + bit e s (var i false))) +
    ((∑ a, (bit e s (slack a 0) + bit e s (slack a 1) + bit e s (slack a 2))) +
      ∑ k, bit e s (pad k)) = _
  simp [hv,hc,hd]

end Radix
open Radix

theorem cnf_encoding {v c : ℕ} (F : CNF v c) (d : ℕ) :
    ∃ w : Fin (2*v+3*c+d) → ℕ, ∃ b : ℕ,
      (∀ i, 0 < w i ∧ w i < 8^(v+2*c+d)) ∧ b < 8^(v+2*c+d) ∧
      solutionCount w b = satCount F ∧ ∀ s ∈ solutions w b, s.card = v+c := by
  let e : Item v c d ≃ Fin (2*v+3*c+d) :=
    Fintype.equivFinOfCardEq (by simp [Item]; ring)
  let j : Fin (v+2*c+d) ≃ Col v c d :=
    (Fintype.equivFinOfCardEq (α := Col v c d) (by simp [Col]; ring)).symm
  exact ⟨coeff F e j,goalNum j,fun i => ⟨coeff_pos F e j i,
    pack_lt _ (fun k => digit_small F e _ (j k))⟩,
    pack_lt _ (fun k => target_small (j k)),encoding_count F e j,encoding_size F e j⟩

end MO332490
end

-- Entry
section
namespace MO332490
open Set

theorem encoded_polytope {m M : ℕ} (hm : 0 < M) (hd : M ∣ (m+1).factorial)
    {w : Fin m → ℕ} (hw : ∀ i, 0 < w i) (b : ℕ) :
    OMA.S_mo_332490.integralPolytope (encoded M w b) := by
  let a := fun i => M * padded w i
  let B := M*b+1
  let L := (m+1).factorial/M
  have ha (i) : 0 < a i := by
    have he := edge_pos hm hw i
    unfold edge at he
    unfold a
    exact_mod_cast he
  have hl : 0 < L := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hd) hm
  have he : encoded M w b = prism (fun i => (a i:ℝ)) (B:ℝ) (L:ℝ) := by
    simp [encoded,cutoff,a,B,L]
    rfl
  rw [he]
  exact ⟨prism_compact _ _ _,prism_convex _ _ _,prism_interior a B L ha (Nat.succ_pos _) hl,
    prism_extreme_finite a B L,prism_hull a B L,fun _ hx => prism_integral a B L hx⟩

/-- A single positive-weight encoding works simultaneously for every divisor
of the factorial. The two explicit radix bounds control its binary size. -/
theorem cnf_volume {v c : ℕ} (F : CNF v c) (d : ℕ) :
    ∃ w : Fin (2*v+3*c+d) → ℕ, ∃ b : ℕ,
      (∀ i, 0 < w i ∧ w i < 8^(v+2*c+d)) ∧ b < 8^(v+2*c+d) ∧
      ∀ M : ℕ, 0 < M → M ∣ (2*v+3*c+d+1).factorial →
        OMA.S_mo_332490.integralPolytope (encoded M w b) ∧
        (OMA.S_mo_332490.integralVolume (encoded M w b) ↔ M ∣ satCount F) := by
  obtain ⟨w,b,hw,hb,he,hk⟩ := cnf_encoding F d
  have hp := fun i => (hw i).1
  refine ⟨w,b,hw,hb,fun M hm hd => ⟨encoded_polytope hm hd hp b,?_⟩⟩
  rw [← he]
  exact integral_iff_fixed hm hd hp b hk

end MO332490

open MO332490

theorem OMA.solution : type_of% @OMA.S_mo_332490.main := by
  intro m w b hw
  refine ⟨?_,fun hm => integral_iff_even hm hw b⟩
  intro M hm hd
  exact ⟨encoded_polytope hm hd hw b,integral_iff_signed hm hd hw b,
    fun _ hk => integral_iff_fixed hm hd hw b hk⟩
end

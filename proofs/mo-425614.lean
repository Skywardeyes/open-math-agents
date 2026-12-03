import OMAStatements.S_mo_425614
import Mathlib

/-!
# Packing and covering ranges in Hausdorff distance

Source: Sébastien Loisel, MathOverflow question 425614
https://mathoverflow.net/questions/425614

Formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- Lower
section
open Set Real Metric
noncomputable section
namespace MO425614

theorem near_integer (x : ℝ) : ∃ j : ℤ, |x-j| ≤ |sin (π*x)| := by
  refine ⟨round x,?_⟩
  have h : |x-(round x:ℝ)| ≤ 1/2 := abs_sub_round x
  have hp := Real.pi_pos
  have he : |π*x-(round x:ℝ)*π| = π*|x-(round x:ℝ)| := by
    rw [mul_comm (round x:ℝ),← mul_sub,abs_mul,abs_of_pos hp]
  have hb := Real.mul_abs_le_abs_sin (show |π*x-(round x:ℝ)*π| ≤ π/2 by
    rw [he]
    nlinarith)
  rw [he,Real.sin_sub_int_mul_pi,abs_mul,abs_zpow] at hb
  simp only [abs_neg,abs_one,one_zpow,one_mul] at hb
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hb
  linarith [abs_nonneg (x-(round x:ℝ))]

theorem recover_coords {m ρ h t u t' u' : ℝ} (hm : 1 ≤ m) (hr : 0 < ρ)
    (hh : 0 ≤ h) (hsmall : m*ρ+1/4+h < 1)
    (ht : t ∈ Icc (0:ℝ) 1) (ht' : t' ∈ Icc (0:ℝ) 1)
    (hj : ∃ j : ℤ, m*u = j)
    (hx : |(u+t/(4*m))-(u'+t'/(4*m))| < ρ)
    (hy : sin (π*(m*u')) ^ 2 ≤ h^2) :
    |t-t'| ≤ 4*(m*ρ+h) ∧ |u-u'| ≤ 4*(m*ρ+h) := by
  obtain ⟨j,hj⟩ := hj
  obtain ⟨l,hl⟩ := near_integer (m*u')
  have hs : |sin (π*(m*u'))| ≤ h := by
    nlinarith [sq_abs (sin (π*(m*u'))),abs_nonneg (sin (π*(m*u')))]
  have h₁ := abs_le.mp (hl.trans hs)
  have hm' : 0 < m := by linarith
  have h₂ : |m*u+t/4-(m*u'+t'/4)| < m*ρ := by
    rw [show m*u+t/4-(m*u'+t'/4) = m*((u+t/(4*m))-(u'+t'/(4*m))) by
      field_simp,abs_mul,abs_of_pos hm']
    exact mul_lt_mul_of_pos_left hx hm'
  have h₃ := abs_lt.mp h₂
  have hjl : j = l := by
    have hv : |(j:ℝ)-l| < 1 := abs_lt.mpr (by constructor <;>
      linarith [ht.1,ht.2,ht'.1,ht'.2])
    have hw : |j-l| < (1:ℤ) := by exact_mod_cast hv
    have := abs_lt.mp hw
    omega
  subst l
  have hmρ := mul_pos hm' hr
  constructor
  · apply abs_le.mpr
    constructor <;> linarith
  · have hw : m*|u-u'| ≤ h := by
      rw [← abs_of_pos hm',← abs_mul,mul_sub,hj,abs_sub_comm]
      exact hl.trans hs
    nlinarith [abs_nonneg (u-u')]

variable {S : Type*} [MetricSpace S]
abbrev Box (S : Type*) := ℝ × S × ℝ

def domain (s : Set S) : Set (Box S) := Icc (0:ℝ) 1 ×ˢ s ×ˢ Icc (0:ℝ) 1

def encode (m a η : ℝ) (g : Box S → ℝ) (x : Box S) : Box S :=
  (x.2.2+x.1/(4*m), x.2.1, a*(-sin (π*(m*x.2.2))^2+η*g x))

structure Scales (m a η M σ ρ h : ℝ) : Prop where
  hm : 1 ≤ m
  ha : 0 < a
  he : 0 < η
  hM : 0 ≤ M
  hs : 0 < σ
  hr : 0 < ρ
  hh : 0 ≤ h
  small : m*ρ+1/4+h < 1
  height : a*η*M+ρ ≤ a*h^2
  cost : ρ ≤ a*η*(σ/4)
  lip : M*(4*(m*ρ+h)) ≤ σ/4

theorem recover_value {s : Set S} {m a η M σ ρ h : ℝ}
    (b : Scales m a η M σ ρ h) {f g : Box S → ℝ} {x y : Box S}
    (hx : x ∈ domain s) (hy : y ∈ domain s)
    (hj : ∃ j : ℤ, m*x.2.2 = j) (hf : 0 ≤ f x) (hg : g y ≤ M)
    (hl : g y - g x ≤ M*dist x y)
    (hd : dist (encode m a η f x) (encode m a η g y) < ρ) :
    f x - g x ≤ σ/2 := by
  have ha := b.ha
  have he := b.he
  have hp := mul_pos ha he
  simp only [encode,Prod.dist_eq,Real.dist_eq,max_lt_iff] at hd
  have hz : sin (π*(m*x.2.2)) = 0 := by
    obtain ⟨j,hj⟩ := hj
    rw [hj,mul_comm,Real.sin_int_mul_pi]
  rw [hz] at hd
  have ht := (abs_lt.mp hd.2.2).2
  have hw : sin (π*(m*y.2.2))^2 ≤ h^2 := by
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [ht,b.height,mul_nonneg hp.le hf,mul_le_mul_of_nonneg_left hg hp.le]
  have hv := recover_coords b.hm b.hr b.hh b.small hx.1 hy.1 hj hd.1 hw
  have hmρ := mul_le_mul_of_nonneg_right b.hm b.hr.le
  have hd' : dist x y ≤ 4*(m*ρ+h) := by
    rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le hv.1 (max_le (by linarith [hd.2.1,b.hh,b.hr]) hv.2)
  have h₁ : f x - g y ≤ σ/4 := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [ht,b.cost,mul_nonneg ha.le (sq_nonneg (sin (π*(m*y.2.2))))]
  have h₂ := hl.trans ((mul_le_mul_of_nonneg_left hd' b.hM).trans b.lip)
  linarith
end MO425614
end
end

-- Packing
section
open Set Real Metric
noncomputable section
namespace MO425614
variable {S : Type*} [MetricSpace S] {s : Set S} {m a η M σ ρ h : ℝ}

def imageSet (s : Set S) (m a η : ℝ) (g : Box S → ℝ) :=
  encode m a η g '' domain s

theorem image_compact (hs : IsCompact s) {g : Box S → ℝ} (hg : Continuous g) :
    IsCompact (imageSet s m a η g) := by
  have hc : Continuous (encode m a η g) := by unfold encode; fun_prop
  exact (isCompact_Icc.prod (hs.prod isCompact_Icc)).image hc

theorem recover_sample (b : Scales m a η M σ ρ h) (hs : IsCompact s)
    {f g : Box S → ℝ} (cf : Continuous f) (cg : Continuous g)
    {x : Box S} (hx : x ∈ domain s) (hj : ∃ j : ℤ, m*x.2.2 = j)
    (hf : 0 ≤ f x) (hg : ∀ y ∈ domain s, g y ≤ M)
    (hl : ∀ y ∈ domain s, g y - g x ≤ M*dist x y)
    (hd : hausdorffDist (imageSet s m a η f) (imageSet s m a η g) < ρ) :
    f x - g x ≤ σ/2 := by
  have h₁ : encode m a η f x ∈ imageSet s m a η f := mem_image_of_mem _ hx
  have h₂ : encode m a η g x ∈ imageSet s m a η g := mem_image_of_mem _ hx
  have hb := hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_,h₁⟩ ⟨_,h₂⟩
    (image_compact hs cf).isBounded (image_compact hs cg).isBounded
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := exists_dist_lt_of_hausdorffDist_lt h₁ hd hb
  exact recover_value b hx hy hj hf (hg y hy) (hl y hy) he

theorem range_packing {I : Type*} {q : ℕ} (b : Scales m a η M σ ρ h)
    (hs : IsCompact s) (grid : I → Box S)
    (hx : ∀ i, grid i ∈ domain s)
    (hj : ∀ i, ∃ j : ℤ, m*(grid i).2.2 = j)
    (g : (I → Fin q) → Box S → ℝ)
    (hc : ∀ p, Continuous (g p))
    (hb : ∀ p, ∀ y ∈ domain s, g p y ≤ M)
    (hl : ∀ p i, ∀ y ∈ domain s, g p y - g p (grid i) ≤ M*dist (grid i) y)
    (hv : ∀ p i, g p (grid i) = (p i).val * σ) :
    ∀ p r, p ≠ r → ρ ≤ hausdorffDist (imageSet s m a η (g p)) (imageSet s m a η (g r)) := by
  intro p r hne
  by_contra! hd
  have hσ := b.hs
  have aux (v w : I → Fin q)
      (hw : hausdorffDist (imageSet s m a η (g v)) (imageSet s m a η (g w)) < ρ)
      (i : I) : (v i).val ≤ (w i).val := by
    have hm := recover_sample b hs (hc v) (hc w) (hx i) (hj i)
      (by rw [hv]; positivity) (hb w) (hl w i) hw
    rw [hv,hv] at hm
    by_contra! h
    have hp : ((w i).val:ℝ)+1 ≤ (v i).val := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hp hσ.le]
  apply hne
  funext i
  exact Fin.ext (le_antisymm (aux p r hd i) (aux r p (by rwa [hausdorffDist_comm]) i))

theorem packing_size {I : Type*} [Fintype I] {q : ℕ}
    {X : Type*} [MetricSpace X] (F : (I → Fin q) → Set X) (hr : 0 < ρ)
    (hp : ∀ p r, p ≠ r → ρ ≤ hausdorffDist (F p) (F r)) :
    (Set.range F).ncard = q ^ Fintype.card I := by
  classical
  have hi : Function.Injective F := by
    intro p r he
    by_contra hn
    have h := hp p r hn
    rw [he,hausdorffDist_self_zero] at h
    exact hr.not_ge h
  simpa [Fintype.card_fun] using Set.ncard_range_of_injective hi
end MO425614
end
end

-- Tensor
section
open Set Metric
noncomputable section
namespace MO425614

private theorem prod_control {I : Type*} (s : Finset I) (f g : I → ℝ) {R D : ℝ}
    (hr : 0 ≤ R) (hd : 0 ≤ D) (hf : ∀ i, |f i| ≤ R) (hg : ∀ i, |g i| ≤ R)
    (hl : ∀ i, |f i - g i| ≤ R*D) :
    |∏ i ∈ s, f i| ≤ R^s.card ∧
    |(∏ i ∈ s, f i)-(∏ i ∈ s, g i)| ≤ s.card * R^s.card * D := by
  classical
  have hb (t : Finset I) (v : I → ℝ) (h : ∀ i, |v i| ≤ R) :
      |∏ i ∈ t, v i| ≤ R^t.card := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h i)).trans_eq
      (Finset.prod_const _)
  refine ⟨hb _ _ hf,?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    let F := ∏ j ∈ s, f j
    let G := ∏ j ∈ s, g j
    calc
      _ = |f i*(F-G)+(f i-g i)*G| := by change |f i*F-g i*G| = _; ring_nf
      _ ≤ |f i*(F-G)|+|(f i-g i)*G| := abs_add_le _ _
      _ ≤ R*(s.card*R^s.card*D)+(R*D)*R^s.card := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul (hf i) ih (abs_nonneg _) hr)
          (mul_le_mul (hl i) (hb s g hg) (abs_nonneg _) (mul_nonneg hr hd))
      _ = _ := by push_cast; ring

variable {I S : Type*} [Fintype I] [DecidableEq I] [MetricSpace S] {m q : ℕ}

def tensor (c : I → Box S → ℝ) (p : Fin (m+1) → ℝ → ℝ)
    (σ : ℝ) (v : (I → Fin (m+1)) → Fin q) (x : Box S) : ℝ :=
  ∑ j : I → Fin (m+1), ((v j).val:ℝ)*σ * ∏ i, p (j i) (c i x)

def budget (m n : ℕ) (R : ℝ) : ℝ := ((m:ℝ)+1)^n * (n+1) * R^n

theorem tensor_packing {s : Set S} {R a η σ ρ h : ℝ}
    (b : Scales m a η (budget m (Fintype.card I) R) σ ρ h)
    (hr : 0 ≤ R) (hq : (q:ℝ)*σ ≤ 1)
    (hs : IsCompact s) (grid : (I → Fin (m+1)) → Box S)
    (hx : ∀ j, grid j ∈ domain s) (hj : ∀ j, ∃ k : ℤ, (m:ℝ)*(grid j).2.2 = k)
    (c : I → Box S → ℝ) (hc : ∀ i, Continuous (c i))
    (hc' : ∀ i x, x ∈ domain s → c i x ∈ Icc (0:ℝ) 1)
    (hc'' : ∀ i x y, |c i x-c i y| ≤ dist x y)
    (p : Fin (m+1) → ℝ → ℝ) (pc : ∀ i, Continuous (p i))
    (pg : ∀ j i k, p k (c i (grid j)) = if j i = k then 1 else 0)
    (pb : ∀ k x, x ∈ Icc (0:ℝ) 1 → |p k x| ≤ R)
    (pl : ∀ k x y, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → |p k x-p k y| ≤ R*|x-y|) :
    ∀ v w : (I → Fin (m+1)) → Fin q, v ≠ w →
      ρ ≤ hausdorffDist (imageSet s m a η (tensor c p σ v))
        (imageSet s m a η (tensor c p σ w)) := by
  classical
  let n := Fintype.card I
  have hσ := b.hs
  have hw (i : Fin q) : |(i.val:ℝ)*σ| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le : (i.val:ℝ) ≤ q) hσ.le).trans hq
  have ht (x y : Box S) (hx' : x ∈ domain s) (hy : y ∈ domain s) (j : I → Fin (m+1)) :=
    prod_control Finset.univ (fun i => p (j i) (c i x)) (fun i => p (j i) (c i y)) hr
      (dist_nonneg (x := x) (y := y))
      (fun i => pb _ _ (hc' i x hx')) (fun i => pb _ _ (hc' i y hy))
      (fun i => (pl _ _ _ (hc' i x hx') (hc' i y hy)).trans
        (mul_le_mul_of_nonneg_left (hc'' i x y) hr))
  apply range_packing b hs grid hx hj
  · intro v
    unfold tensor
    fun_prop
  · intro v x hx'
    have hn : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    unfold tensor
    calc
      _ ≤ ∑ _j : I → Fin (m+1), R^n := by
        apply Finset.sum_le_sum
        intro j _
        apply le_trans (le_abs_self _)
        rw [abs_mul]
        simpa only [one_mul,Finset.card_univ,n] using mul_le_mul (hw (v j)) (ht x x hx' hx' j).1
          (abs_nonneg _) zero_le_one
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,budget]
        change _ ≤ ((m:ℝ)+1)^n * (n+1) * R^n
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hn) (by positivity)
  · intro v i y hy
    unfold tensor
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _j : I → Fin (m+1), (n:ℝ)*R^n*dist y (grid i) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub]
        apply le_trans (le_abs_self _)
        rw [abs_mul]
        simpa only [one_mul,Finset.card_univ,n] using mul_le_mul (hw (v j)) (ht y _ hy (hx i) j).2
          (abs_nonneg _) zero_le_one
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
          nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,budget]
        rw [dist_comm y]
        change ((m:ℝ)+1)^n * ((n:ℝ)*R^n*_) ≤ ((m:ℝ)+1)^n * (n+1) * R^n * _
        simp only [← mul_assoc]
        gcongr
        linarith
  · intro v j
    unfold tensor
    rw [Finset.sum_eq_single j]
    · simp [pg]
    · intro k _ hne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hne)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [pg,if_neg hi]),mul_zero]
    · simp
end MO425614
end
end

-- Cube
section
open Set Metric
noncomputable section
namespace MO425614

abbrev Axes (n : ℕ) := Option (Option (Fin n))
abbrev Mid (n : ℕ) := Fin n → ℝ
def unitMid (n : ℕ) : Set (Mid n) := Icc 0 (fun _ => 1)
def axis {n : ℕ} : Axes n → Box (Mid n) → ℝ
  | none => fun x => x.1
  | some none => fun x => x.2.2
  | some (some i) => fun x => x.2.1 i

def meshPoint {n m : ℕ} (j : Axes n → Fin (m+1)) : Box (Mid n) :=
  ((j none).val/(m:ℝ),fun i => (j (some (some i))).val/(m:ℝ),(j (some none)).val/(m:ℝ))

theorem mesh_packing {n m q : ℕ} {R a η σ ρ h : ℝ}
    (hm : 0 < m)
    (b : Scales m a η (budget m (n+2) R) σ ρ h)
    (hr : 0 ≤ R) (hq : (q:ℝ)*σ ≤ 1)
    (p : Fin (m+1) → ℝ → ℝ) (pc : ∀ i, Continuous (p i))
    (pg : ∀ i j, p i ((j.val:ℝ)/m) = if j=i then 1 else 0)
    (pb : ∀ k x, x ∈ Icc (0:ℝ) 1 → |p k x| ≤ R)
    (pl : ∀ k x y, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → |p k x-p k y| ≤ R*|x-y|) :
    ∀ v w : (Axes n → Fin (m+1)) → Fin q, v ≠ w →
      ρ ≤ hausdorffDist (imageSet (unitMid n) m a η (tensor axis p σ v))
        (imageSet (unitMid n) m a η (tensor axis p σ w)) := by
  have hm' : (0:ℝ) < m := by positivity
  have hb (i : Fin (m+1)) : (i.val:ℝ)/m ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hm').mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
  have hn : Fintype.card (Axes n) = n+2 := by simp [Axes]
  rw [← hn] at b
  refine tensor_packing b hr hq isCompact_Icc meshPoint ?_ ?_ axis ?_ ?_ ?_ p pc ?_ pb pl
  · intro j
    exact ⟨hb _,⟨fun i => (hb (j (some (some i)))).1,fun i => (hb (j (some (some i)))).2⟩,hb _⟩
  · intro j
    refine ⟨(j (some none)).val,?_⟩
    simp [meshPoint, mul_div_cancel₀ _ hm'.ne']
  · rintro (_|(_|i)) <;> simp only [axis] <;> fun_prop
  · rintro (_|(_|i)) x hx
    · exact hx.1
    · exact hx.2.2
    · exact ⟨hx.2.1.1 i,hx.2.1.2 i⟩
  · rintro (_|(_|i)) x y <;> rw [← Real.dist_eq,Prod.dist_eq,Prod.dist_eq]
    · exact le_max_left _ _
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (dist_le_pi_dist x.2.1 y.2.1 i).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rintro j (_|(_|i)) k <;> simp only [axis,meshPoint,pg]

end MO425614
end
end

-- Interp
section
open Real Finset
noncomputable section
namespace MO425614

def falling (n : ℕ) (t : ℝ) := ∏ j ∈ range n, (t-j)

def cardinalPart (m n : ℕ) (x : ℝ) := falling n (m*x) / n.factorial

def cardPoly (m : ℕ) (i : Fin (m+1)) (x : ℝ) :=
  cardinalPart m i.val x * cardinalPart m (m-i.val) (1-x)

private theorem falling_self (n : ℕ) : falling n n = n.factorial := by
  unfold falling
  rw [← prod_range_reflect, Nat.factorial_eq_prod_range_add_one, prod_natCast]
  apply prod_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [show n-1-j = n-(j+1) by omega,Nat.cast_sub (by omega : j+1 ≤ n)]
  ring

private theorem falling_zero {n j : ℕ} (h : j<n) : falling n j = 0 :=
  prod_eq_zero (mem_range.mpr h) (sub_self _)

theorem cardPoly_grid (m : ℕ) (i j : Fin (m+1)) :
    cardPoly m i ((j.val:ℝ)/m) = if j=i then 1 else 0 := by
  have hj : m*((j.val:ℝ)/m) = j.val := by
    by_cases hm : m=0
    · subst m
      simp
    · field_simp
  have hh : (m:ℝ)*(1-((j.val:ℝ)/m)) = ↑(m-j.val) := by
    rw [mul_sub,mul_one,hj,Nat.cast_sub (by omega)]
  rw [cardPoly,cardinalPart,cardinalPart,hj,hh]
  split
  next e =>
    subst j
    rw [falling_self, falling_self, div_self (by positivity), div_self (by positivity), one_mul]
  next e =>
    by_cases h : j.val < i.val
    · rw [falling_zero h, zero_div,zero_mul]
    · rw [falling_zero (by omega : m-j.val < m-i.val),zero_div,mul_zero]

theorem cardPoly_cont (m : ℕ) (i : Fin (m+1)) : Continuous (cardPoly m i) := by
  unfold cardPoly cardinalPart falling
  fun_prop

private theorem falling_bounds (m n : ℕ) (hn : n ≤ m) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |falling n (m*x)| ≤ (m:ℝ)^n ∧ |falling n (m*y)| ≤ (m:ℝ)^n ∧
    |falling n (m*x)-falling n (m*y)| ≤ n*(m:ℝ)^n*|x-y| := by
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    have hb (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : |(m:ℝ)*z-n| ≤ m := by
      have hl : (n:ℝ) ≤ m := by exact_mod_cast Nat.le_of_succ_le hn
      have hu := mul_le_mul_of_nonneg_left hz.2 (Nat.cast_nonneg (α:=ℝ) m)
      have hw := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hz.1
      exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
    have he (t : ℝ) : falling (n+1) t = falling n t * (t-n) := prod_range_succ _ _
    rw [he,he,pow_succ,abs_mul,abs_mul]
    refine ⟨mul_le_mul a (hb x hx) (abs_nonneg _) (by positivity),
      mul_le_mul b (hb y hy) (abs_nonneg _) (by positivity),?_⟩
    rw [show falling n (m*x)*(m*x-n) - falling n (m*y)*(m*y-n) =
        (falling n (m*x)-falling n (m*y))*(m*x-n) + falling n (m*y)*(m*(x-y)) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_mul,show |(m:ℝ)|=(m:ℝ) from abs_of_nonneg (by positivity)]
    push_cast
    exact (add_le_add (mul_le_mul c (hb x hx) (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right b (by positivity))).trans_eq (by ring)

private theorem part_bounds (m n : ℕ) (hn : n ≤ m) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |cardinalPart m n x| ≤ (3:ℝ)^m ∧
    |cardinalPart m n x-cardinalPart m n y| ≤ n*(3:ℝ)^m*|x-y| := by
  have he : (m:ℝ)^n/n.factorial ≤ (3:ℝ)^m := by
    apply (pow_div_factorial_le_exp _ (Nat.cast_nonneg m) n).trans
    simpa only [mul_one,exp_nat_mul] using
      (show exp ((m:ℝ)*1) ≤ 3^m from (exp_nat_mul ..).le.trans
        (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _))
  obtain ⟨a,_,b⟩ := falling_bounds m n hn hx hy
  unfold cardinalPart
  rw [← sub_div,abs_div,abs_div,show |(n.factorial:ℝ)|=(n.factorial:ℝ) from abs_of_nonneg (by positivity)]
  refine ⟨(div_le_div_of_nonneg_right a (by positivity)).trans he,?_⟩
  apply (div_le_div_of_nonneg_right b (by positivity)).trans
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)) (abs_nonneg (x-y))
  exact le_trans (le_of_eq (by ring)) hh

private theorem reflect_unit {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    1-x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem cardPoly_bound (m : ℕ) (i : Fin (m+1)) {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) : |cardPoly m i x| ≤ (32:ℝ)^m := by
  rw [cardPoly,abs_mul]
  apply (mul_le_mul (part_bounds m i.val (by omega) hx hx).1
    (part_bounds m (m-i.val) (by omega) (reflect_unit hx) (reflect_unit hx)).1
    (abs_nonneg _) (by positivity)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem cardPoly_lip (m : ℕ) (i : Fin (m+1)) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |cardPoly m i x-cardPoly m i y| ≤ (32:ℝ)^m * |x-y| := by
  obtain ⟨a,b⟩ := part_bounds m i.val (by omega) hx hy
  obtain ⟨c,d⟩ := part_bounds m (m-i.val) (by omega) (reflect_unit hy) (reflect_unit hx)
  rw [show 1-y-(1-x)=x-y by ring] at d
  unfold cardPoly
  rw [show ∀ a b c d : ℝ, a*b-c*d = (a-c)*d - a*(d-b) from by intros;ring]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul b c (abs_nonneg _) (by positivity))
    (mul_le_mul a d (abs_nonneg _) (by positivity))).trans
  have hm : (m:ℝ) ≤ 2^m := by exact_mod_cast Nat.lt_two_pow_self.le
  have he : (m:ℝ) * 3^m * 3^m ≤ 32^m := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity))
      (by positivity)).trans
    rw [← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [Nat.cast_sub (by omega : i.val ≤ m)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he (abs_nonneg _))

end MO425614
end
end

-- Explicit
section
open Set Metric
noncomputable section
namespace MO425614

theorem explicit_scales {m M L : ℝ} (hm : 1 ≤ m) (hm' : m ≤ L)
    (hM : 0 ≤ M) (hM' : M ≤ L) (hL : 32 ≤ L) :
    Scales m (1/L) (1/L^10) M (1/L) (1/(4*L^12)) (1/L^4) := by
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have h2 : 32 ≤ L^2 := by nlinarith
  have h4 : 32 ≤ L^4 := h2.trans (pow_le_pow_right₀ h1 (by decide))
  have h7 : 1 ≤ L^7 := one_le_pow₀ h1
  have hρ : m*(1/(4*L^12)) ≤ 1/L^4 := by
    apply (mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 1/(4*L^12))).trans
    field_simp
    nlinarith
  refine ⟨hm,hp |> one_div_pos.mpr,by positivity,hM,by positivity,by positivity,
    by positivity,?_,?_,?_,?_⟩
  · have hh : 1/L^4 ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  · apply le_trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hM' (by positivity : 0 ≤ 1/L*(1/L^10))) _)
    field_simp
    nlinarith [pow_le_pow_right₀ h1 (show 2 ≤ 3 by decide)]
  · field_simp
    norm_num
  · calc
      _ ≤ L*(4*(1/L^4+1/L^4)) := by gcongr
      _ ≤ _ := by field_simp; nlinarith

def gallery (n m L : ℕ) (v : (Axes n → Fin (m+1)) → Fin L) :=
  imageSet (unitMid n) m (1/(L:ℝ)) (1/(L:ℝ)^10)
    (tensor axis (cardPoly m) (1/(L:ℝ)) v)

theorem gallery_separated (n m L : ℕ) (hm : 0 < m) (hm' : m ≤ L)
    (hL : 32 ≤ L) (hb : budget m (n+2) (32^m) ≤ (L:ℝ)) :
    ∀ v w, v ≠ w → 1/(4*(L:ℝ)^12) ≤ hausdorffDist (gallery n m L v) (gallery n m L w) := by
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have b := explicit_scales (by exact_mod_cast hm : (1:ℝ) ≤ m)
    (by exact_mod_cast hm' : (m:ℝ) ≤ L) (by unfold budget; positivity) hb (by exact_mod_cast hL)
  exact mesh_packing hm b (by positivity) (by field_simp; exact le_rfl)
    (cardPoly m) (cardPoly_cont m) (cardPoly_grid m)
    (fun k _ hx => cardPoly_bound m k hx) (fun k _ _ hx hy => cardPoly_lip m k hx hy)

theorem gallery_size (n m L : ℕ) (hm : 0 < m) (hm' : m ≤ L)
    (hL : 32 ≤ L) (hb : budget m (n+2) (32^m) ≤ (L:ℝ)) :
    (Set.range (gallery n m L)).ncard = L ^ ((m+1)^(n+2)) := by
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hs := packing_size (gallery n m L) (by positivity)
    (gallery_separated n m L hm hm' hL hb)
  simpa [Axes,Fintype.card_fun] using hs
end MO425614
end
end

-- Levels
section
open Set Metric Filter Topology
noncomputable section
namespace MO425614

theorem compact_levels {X : Type*} [MetricSpace X] {I : ℕ → Type*} [∀ m, Finite (I m)]
    (f : ∀ m, I m → X) (z : X)
    (h : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, dist (f m i) z < ε) :
    IsCompact (insert z (⋃ m, Set.range (f m))) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U ho hc
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hc (mem_insert _ _))
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp ((ho j).mem_nhds hj)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h ε he)
  have hf := (Set.finite_Iio N).biUnion (t := fun m => Set.range (f m))
    (fun m _ => Set.finite_range _)
  obtain ⟨T,hT⟩ := hf.isCompact.elim_finite_subcover U ho (by
    intro x hx
    obtain ⟨m,_,hm⟩ := mem_iUnion₂.mp hx
    exact hc (mem_insert_of_mem _ (mem_iUnion.mpr ⟨m,hm⟩)))
  refine ⟨insert j T,?_⟩
  rintro x (rfl|hx)
  · exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_self _ _,hj⟩
  obtain ⟨m,i,rfl⟩ := mem_iUnion.mp hx
  by_cases hm : m < N
  · obtain ⟨k,hk,hu⟩ := mem_iUnion₂.mp (hT (mem_iUnion₂.mpr
      ⟨m,hm,mem_range_self i⟩))
    exact mem_iUnion₂.mpr ⟨k,Finset.mem_insert_of_mem hk,hu⟩
  · exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_self _ _,hb (hN m (le_of_not_gt hm) i)⟩

theorem tensor_growth (m n : ℕ) (R : ℝ) (hr : 0 ≤ R) :
    ((m:ℝ)+1)^n * (R^m)^n ≤ ((2*R)^n)^m := by
  have hm : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  rw [pow_right_comm (2*R) n m,mul_pow 2,mul_pow]
  gcongr

structure Large (n K : ℕ) : Prop where
  base : 32 ≤ K
  real_bound : ((n:ℝ)+2+1)*(2*32)^(n+2) ≤ (K:ℝ)
  complex_bound : (2*6561)^(n+2) < (K:ℝ)
  sine : Real.exp (4*Real.pi) < (K:ℝ)

theorem exists_large (n : ℕ) : ∃ K, Large n K := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max (32:ℝ) (max (((n:ℝ)+2+1)*(2*32)^(n+2))
    (max ((2*6561)^(n+2)) (Real.exp (4*Real.pi)))))
  simp only [max_lt_iff] at hK
  exact ⟨K,by exact_mod_cast hK.1.le,hK.2.1.le,hK.2.2.1,hK.2.2.2⟩

theorem Large.gallery {n K : ℕ} (b : Large n K) (m : ℕ) (hm : 0 < m) :
    (Set.range (MO425614.gallery n m (K^m))).ncard = (K^m)^((m+1)^(n+2)) ∧
    ∀ v w, v ≠ w → 1/(4*((K^m:ℕ):ℝ)^12) ≤
      hausdorffDist (MO425614.gallery n m (K^m) v) (MO425614.gallery n m (K^m) w) := by
  have hk := b.base
  have hm' : m ≤ K^m := (Nat.lt_pow_self (by omega : 1 < K)).le
  have hK : 32 ≤ K^m := hk.trans (le_self_pow₀ (by omega) hm.ne')
  have hb : budget m (n+2) (32^m) ≤ ((K^m:ℕ):ℝ) := by
    unfold budget
    push_cast
    calc
      _ = ((n:ℝ)+2+1)*(((m:ℝ)+1)^(n+2)*((32:ℝ)^m)^(n+2)) := by ring
      _ ≤ ((n:ℝ)+2+1)^m * (((2:ℝ)*32)^(n+2))^m :=
        mul_le_mul (le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hm.ne')
          (tensor_growth m _ 32 (by norm_num)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) b.real_bound _
  exact ⟨gallery_size _ _ _ hm hm' hK hb,gallery_separated _ _ _ hm hm' hK hb⟩

end MO425614
end
end

-- ComplexInterp
section
open Real Finset
noncomputable section
namespace MO425614

def complexPart (m n : ℕ) (z : ℂ) := (∏ j ∈ range n, ((m:ℂ)*z-j)) / n.factorial

def cardComplex (m : ℕ) (i : Fin (m+1)) (z : ℂ) :=
  complexPart m i.val z * complexPart m (m-i.val) (1-z)

theorem cardComplex_real (m : ℕ) (i : Fin (m+1)) (x : ℝ) :
    cardComplex m i x = (cardPoly m i x : ℂ) := by
  simp [cardComplex,complexPart,cardPoly,cardinalPart,falling,Complex.ofReal_prod]

theorem cardComplex_diff (m : ℕ) (i : Fin (m+1)) : Differentiable ℂ (cardComplex m i) := by
  unfold cardComplex complexPart
  fun_prop

private theorem complexPart_bound (m n : ℕ) (hn : n ≤ m) {z : ℂ}
    (hz : ‖z‖ ≤ 3) : ‖complexPart m n z‖ ≤ (81:ℝ)^m := by
  have hb (j : ℕ) (hj : j ∈ range n) : ‖(m:ℂ)*z-j‖ ≤ 4*(m:ℝ) := by
    have ha : (j:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le.trans hn
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  unfold complexPart
  rw [norm_div,Complex.norm_natCast]
  have he : ‖∏ j ∈ range n, ((m:ℂ)*z-j)‖ ≤ (4*(m:ℝ))^n := by
    apply (Finset.norm_prod_le ..).trans
    simpa using prod_le_prod (fun _ _ => norm_nonneg _) hb
  apply (div_le_div_of_nonneg_right he (by positivity)).trans
  apply (pow_div_factorial_le_exp _ (by positivity) _).trans
  rw [show (4:ℝ)*m = (m:ℝ)*(4*1) by ring, exp_nat_mul, show exp (4*1) = exp 1 ^ 4 by exact_mod_cast exp_nat_mul 1 4]
  apply pow_le_pow_left₀ (by positivity)
  exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 4).trans_eq (by norm_num)

theorem cardComplex_bound (m : ℕ) (i : Fin (m+1)) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖cardComplex m i z‖ ≤ (6561:ℝ)^m := by
  have h : ‖1-z‖ ≤ 3 := (norm_sub_le ..).trans (by rw [norm_one];linarith)
  rw [cardComplex,norm_mul]
  exact (mul_le_mul (complexPart_bound m i.val (by omega) (le_trans hz (by norm_num)))
    (complexPart_bound m (m-i.val) (by omega) h) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [← mul_pow];norm_num)

end MO425614
end
end

-- ComplexCube
section
open Finset
noncomputable section
namespace MO425614

abbrev CBox (n : ℕ) := ℂ × (Fin n → ℂ) × ℂ

variable {n m q : ℕ}

def liftReal (x : Box (Mid n)) : CBox n :=
  (x.1,fun i => x.2.1 i,x.2.2)

def caxis : Axes n → CBox n → ℂ
  | none => fun z => z.1
  | some none => fun z => z.2.2
  | some (some i) => fun z => z.2.1 i

theorem caxis_real (i : Axes n) (x : Box (Mid n)) :
    caxis i (liftReal x) = (axis i x : ℂ) := by
  rcases i with _|(_|i) <;> rfl

theorem caxis_norm (i : Axes n) (z : CBox n) : ‖caxis i z‖ ≤ ‖z‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  rcases i with _|(_|i)
  · exact le_max_left _ _
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (norm_le_pi_norm z.2.1 i).trans ((le_max_left _ _).trans (le_max_right _ _))

def complexTensor (σ : ℝ) (v : (Axes n → Fin (m+1)) → Fin q) (z : CBox n) : ℂ :=
  ∑ j : Axes n → Fin (m+1), ((v j).val:ℂ)*σ *
    ∏ i, cardComplex m (j i) (caxis i z)

theorem complexTensor_real (σ : ℝ) (v : (Axes n → Fin (m+1)) → Fin q)
    (x : Box (Mid n)) :
    complexTensor σ v (liftReal x) = (tensor axis (cardPoly m) σ v x : ℂ) := by
  simp [complexTensor,tensor,caxis_real,cardComplex_real,Complex.ofReal_prod,Complex.ofReal_sum]

theorem complexTensor_diff (σ : ℝ) (v : (Axes n → Fin (m+1)) → Fin q) :
    Differentiable ℂ (complexTensor σ v) := by
  have hd (i : Axes n) : Differentiable ℂ (caxis i) := by
    rcases i with _|(_|i) <;> simp only [caxis] <;> fun_prop
  have hp := cardComplex_diff m
  unfold complexTensor
  fun_prop

theorem complexTensor_bound {σ : ℝ} (hs : 0 ≤ σ) (hq : (q:ℝ)*σ ≤ 1)
    (v : (Axes n → Fin (m+1)) → Fin q) {z : CBox n} (hz : ‖z‖ ≤ 2) :
    ‖complexTensor σ v z‖ ≤ ((m:ℝ)+1)^(n+2) * ((6561:ℝ)^m)^(n+2) := by
  have hn : Fintype.card (Axes n) = n+2 := by simp [Axes]
  have hw (j : Axes n → Fin (m+1)) : ‖((v j).val:ℂ)*σ‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (v j).isLt.le :
      ((v j).val:ℝ) ≤ q) hs).trans hq
  unfold complexTensor
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j : Axes n → Fin (m+1), ((6561:ℝ)^m)^(n+2) := by
      apply sum_le_sum
      intro j _
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hw j)).trans
      apply (Finset.norm_prod_le ..).trans
      simpa only [prod_const,card_univ,hn] using
        prod_le_prod (s := univ) (fun i _ => norm_nonneg _)
          (fun i _ => cardComplex_bound m (j i) ((caxis_norm i z).trans hz))
    _ = _ := by simp [hn]

def complexEncode (a η σ : ℝ) (v : (Axes n → Fin (m+1)) → Fin q) (z : CBox n) : CBox n :=
  (z.2.2 + z.1/(4*m), z.2.1, a*(-Complex.sin ((Real.pi:ℂ)*(m*z.2.2))^2 +
    η*complexTensor σ v z))

theorem complexEncode_diff (a η σ : ℝ) (v : (Axes n → Fin (m+1)) → Fin q) :
    Differentiable ℂ (complexEncode a η σ v) := by
  have ht := complexTensor_diff σ v
  unfold complexEncode
  fun_prop

theorem complexEncode_real (a η σ : ℝ) (v : (Axes n → Fin (m+1)) → Fin q)
    (x : Box (Mid n)) :
    complexEncode a η σ v (liftReal x) =
      liftReal (encode m a η (tensor axis (cardPoly m) σ v) x) := by
  unfold complexEncode
  rw [complexTensor_real]
  simp [liftReal,encode]

end MO425614
end
end

-- ComplexBound
section
open Real
namespace MO425614

private theorem sine_control (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  have h := (norm_sub_le (Complex.exp (-z*Complex.I)) (Complex.exp (z*Complex.I))).trans
    (add_le_add (Complex.norm_exp_le_exp_norm _) (Complex.norm_exp_le_exp_norm _))
  simp only [norm_mul,norm_neg,Complex.norm_I,mul_one] at h
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one]
  norm_num at h ⊢
  linarith

private theorem sine_scaled (m : ℕ) (u : ℂ) (hu : ‖u‖ ≤ 2) :
    ‖Complex.sin ((π:ℂ)*(m*u))^2‖ ≤ (Real.exp (4*π))^m := by
  have ht : ‖(π:ℂ)*(m*u)‖ ≤ π*((m:ℝ)*2) := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,Complex.norm_natCast]
    gcongr
  rw [norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) ((sine_control _).trans (Real.exp_le_exp.mpr ht)) 2).trans_eq
  rw [sq,← Real.exp_add,← Real.exp_nat_mul]
  congr 1
  ring

theorem complexEncode_bound {n m q : ℕ} {a η σ : ℝ} (ha : 0 ≤ a) (he : 0 ≤ η)
    (hs : 0 ≤ σ) (hq : (q:ℝ)*σ ≤ 1)
    (v : (Axes n → Fin (m+1)) → Fin q) {z : CBox n} (hz : ‖z‖ ≤ 2) :
    ‖complexEncode a η σ v z - (z.2.2,z.2.1,0)‖ ≤
      2/(4*(m:ℝ)) + a*((Real.exp (4*π))^m + η * (((m:ℝ)+1)^(n+2) * ((6561:ℝ)^m)^(n+2))) := by
  have ht : ‖z.1‖ ≤ 2 := (caxis_norm none z).trans hz
  have hu : ‖z.2.2‖ ≤ 2 := (caxis_norm (some none) z).trans hz
  unfold complexEncode
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,add_sub_cancel_left,sub_self,norm_zero,sub_zero]
  refine max_le ?_ (max_le (by positivity) ?_)
  · rw [norm_div,norm_mul,Complex.norm_natCast]
    norm_num
    exact (div_le_div_of_nonneg_right ht (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    apply (norm_add_le ..).trans
    rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact add_le_add (sine_scaled m _ hu)
      (mul_le_mul_of_nonneg_left (complexTensor_bound hs hq v hz) he)

end MO425614
end

-- Compact
section
open Set Metric Filter Topology
noncomputable section
namespace MO425614

abbrev Disc (n : ℕ) := ↥(closedBall (0:CBox n) 2)
abbrev Labels (n K m : ℕ) := (Axes n → Fin (m+1)) → Fin (K^m)

def limitMap (n : ℕ) : C(Disc n,CBox n) :=
  ⟨fun z => (z.val.2.2,z.val.2.1,0),by fun_prop⟩

def levelMap (n K m : ℕ) (v : Labels n K m) : C(Disc n,CBox n) :=
  ⟨fun z => complexEncode (1/((K^m:ℕ):ℝ)) (1/((K^m:ℕ):ℝ)^10)
      (1/((K^m:ℕ):ℝ)) v z.val,
    (complexEncode_diff _ _ _ v).continuous.comp continuous_subtype_val⟩

def decay (n K m : ℕ) : ℝ :=
  (1/2)/(m:ℝ) + ((Real.exp (4*Real.pi))/(K:ℝ))^m +
    (((2*6561:ℝ)^(n+2))/(K:ℝ))^m

theorem Large.decay_zero {n K : ℕ} (b : Large n K) :
    Tendsto (decay n K) atTop (𝓝 0) := by
  have hk := b.base
  have hp : (0:ℝ) < K := by exact_mod_cast (show 0<K by omega)
  have h₁ : Tendsto (fun m : ℕ => (1/2:ℝ)/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one hp).mpr b.sine)
  have h₃ := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one hp).mpr b.complex_bound)
  simpa only [zero_add] using! (h₁.add h₂).add h₃

theorem Large.compact_family {n K : ℕ} (b : Large n K) :
    IsCompact (insert (limitMap n) (⋃ m, Set.range (levelMap n K m))) := by
  have : CompactSpace (Disc n) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:CBox n) 2)
  have hk := b.base
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1≤K by omega)
  apply compact_levels
  intro ε he
  filter_upwards [b.decay_zero.eventually (gt_mem_nhds he)] with m hm
  intro v
  apply lt_of_le_of_lt _ hm
  have hc : 0 ≤ decay n K m := by unfold decay; positivity
  apply (ContinuousMap.dist_le hc).mpr
  intro z
  have hz : ‖z.val‖ ≤ 2 := by simpa only [dist_zero_right] using (mem_closedBall.mp z.property)
  have hL : (1:ℝ) ≤ ((K^m:ℕ):ℝ) := by simpa using one_le_pow₀ (n := m) hk'
  have hp : (0:ℝ) < ((K^m:ℕ):ℝ) := by linarith
  have hq : ((K^m:ℕ):ℝ)*(1/((K^m:ℕ):ℝ)) ≤ 1 := by field_simp; exact le_rfl
  rw [dist_eq_norm]
  apply (complexEncode_bound (a := 1/((K^m:ℕ):ℝ)) (η := 1/((K^m:ℕ):ℝ)^10)
    (by positivity) (by positivity) (by positivity) hq v hz).trans
  have ht := tensor_growth m (n+2) 6561 (by norm_num)
  have hx : 1/((K^m:ℕ):ℝ)^10 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hL)
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hx |>.trans ht))
    (by positivity : 0 ≤ 1/((K^m:ℕ):ℝ)))).trans_eq
  unfold decay
  rw [Nat.cast_pow,div_pow,div_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end MO425614
end
end

-- Family
section
open Set Metric
noncomputable section
namespace MO425614

theorem lift_mem {n : ℕ} (x : Box (Mid n)) (hx : x ∈ domain (unitMid n)) :
    liftReal x ∈ closedBall (0:CBox n) 2 := by
  have h (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : ‖(a:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1]
    linarith [ha.2]
  rw [mem_closedBall,dist_zero_right]
  simp only [liftReal,Prod.norm_def,max_le_iff]
  exact ⟨h _ hx.1,(pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    (fun i => h _ ⟨hx.2.1.1 i,hx.2.1.2 i⟩),h _ hx.2.2⟩

def realCube (n : ℕ) : Set (Disc n) :=
  {z | z.val ∈ liftReal '' domain (unitMid n)}

theorem actual_ranges (n K m : ℕ) (v : Labels n K m) :
    levelMap n K m v '' realCube n = liftReal '' gallery n m (K^m) v := by
  ext y
  constructor
  · rintro ⟨z,⟨x,hx,he⟩,rfl⟩
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    change _ = complexEncode _ _ _ v z.val
    rw [← he,complexEncode_real]
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨⟨liftReal x,lift_mem x hx⟩,⟨x,hx,rfl⟩,?_⟩
    exact complexEncode_real _ _ _ v x

theorem entire_extensions (n K : ℕ) (F : C(Disc n,CBox n))
    (hF : F ∈ insert (limitMap n) (⋃ m, Set.range (levelMap n K m))) :
    ∃ G : CBox n → CBox n, Differentiable ℂ G ∧ ∀ z : Disc n, G z.val = F z := by
  rcases hF with rfl|hf
  · exact ⟨fun z => (z.2.2,z.2.1,0),by fun_prop,fun _ => rfl⟩
  · obtain ⟨m,v,rfl⟩ := mem_iUnion.mp hf
    exact ⟨_,complexEncode_diff (1/((K^m:ℕ):ℝ)) (1/((K^m:ℕ):ℝ)^10)
      (1/((K^m:ℕ):ℝ)) v,fun _ => rfl⟩

end MO425614
end
end

-- ConvexPacking
section
open Set Metric
noncomputable section
namespace MO425614.Packing

variable {d N : ℕ}

def step (N : ℕ) : ℝ := 1/(2*((N:ℝ)+1))
def pos (j : Fin N) : ℝ := (j.val+1:ℝ)*step N

theorem pos_limits (j : Fin N) : step N ≤ pos j ∧ pos j ≤ 1/2 := by
  have hj : (j.val:ℝ)<N := by exact_mod_cast j.isLt
  have hj' : 0≤(j.val:ℝ) := by positivity
  unfold pos step
  constructor <;> field_simp <;> linarith

private theorem gap {i j : Fin N} (h : i≠j) : step N ^ 2 ≤ (pos i-pos j)^2 := by
  have hs : 0 ≤ step N := by unfold step; positivity
  rw [← sq_abs (pos i-pos j)]
  apply pow_le_pow_left₀ hs _ 2
  rcases lt_or_gt_of_ne h with hl|hl
  · have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1≤j.val from hl)
    apply le_trans _ (neg_le_abs _)
    unfold pos
    nlinarith [mul_le_mul_of_nonneg_right hi hs]
  · have hi : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from hl)
    apply le_trans _ (le_abs_self _)
    unfold pos
    nlinarith [mul_le_mul_of_nonneg_right hi hs]

variable (a b : Fin d)
def mark (t : ℝ) (j : Fin d) : ℝ := if j=a then t else if j=b then t^2 else 0

def cloud (u : Fin N → Bool) : Set (Fin d → ℝ) :=
  insert 0 ((fun j => mark a b (pos j)) '' {j | u j = true})

def body (u : Fin N → Bool) : Set (Fin d → ℝ) := convexHull ℝ (cloud a b u)

theorem compact_body (u : Fin N → Bool) : IsCompact (body a b u) :=
  (((toFinite {j | u j = true}).image (fun j => mark a b (pos j))).insert 0).isCompact_convexHull ℝ

theorem body_nonempty (u : Fin N → Bool) : (body a b u).Nonempty :=
  ⟨0,subset_convexHull ℝ _ (mem_insert _ _)⟩

theorem small_body (u : Fin N → Bool) {x : Fin d → ℝ} (hx : x∈body a b u) :
    x ∈ closedBall 0 1 ∧ ∑ i, x i ^ 2 ≤ 1 := by
  let r (i : Fin d) : ℝ := (if i=a then 1/2 else 0)+(if i=b then 1/2 else 0)
  have hr (i : Fin d) : 0≤r i ∧ r i ≤ 1 := by unfold r; split_ifs <;> norm_num
  have hb (i : Fin d) : x i ∈ Icc (0:ℝ) (r i) := by
    let f : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    refine convexHull_min ?_ ((convex_Icc (0:ℝ) (r i)).linear_preimage f) hx
    rintro _ (rfl|⟨j,_,rfl⟩)
    · exact ⟨le_rfl,(hr i).1⟩
    · change mark a b (pos j) i ∈ Icc (0:ℝ) (r i)
      have ht := pos_limits j
      have hs : 0 ≤ step N := by unfold step; positivity
      unfold mark r
      split_ifs <;> constructor <;> nlinarith [ht.1,ht.2]
  constructor
  · apply (dist_pi_le_iff zero_le_one).mpr
    intro i
    rw [Real.dist_eq,Pi.zero_apply,sub_zero,abs_of_nonneg (hb i).1]
    exact (hb i).2.trans (hr i).2
  · apply le_trans (b:=∑ i,r i)
    · exact Finset.sum_le_sum fun i _ => by nlinarith [(hb i).1,(hb i).2,(hr i).2]
    · simp [r,Finset.sum_add_distrib]
      norm_num

private theorem support (hab : a≠b) (u : Fin N → Bool) (j : Fin N) (hj : u j=false)
    {x : Fin d → ℝ} (hx : x∈body a b u) :
    step N ^ 2 ≤ x b-2*pos j*x a+pos j^2 := by
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj b - (2*pos j) • LinearMap.proj a
  suffices step N^2-pos j^2 ≤ L x by
    change step N^2-pos j^2 ≤ x b-2*pos j*x a at this
    linarith
  refine convexHull_min ?_ (convex_halfSpace_ge L.isLinear _) hx
  rintro _ (rfl|⟨i,hi,rfl⟩)
  · change step N^2-pos j^2 ≤ L 0
    rw [map_zero]
    exact sub_nonpos.mpr (pow_le_pow_left₀ (by unfold step; positivity) (pos_limits j).1 2)
  · have hne : i≠j := by
      intro he
      subst i
      exact Bool.false_ne_true (hj.symm.trans hi)
    change step N^2-pos j^2 ≤ mark a b (pos i) b-2*pos j*mark a b (pos i) a
    simp [mark,Ne.symm hab]
    nlinarith [gap hne]

private theorem separated (hab : a≠b) (u v : Fin N → Bool) (j : Fin N)
    (hu : u j=true) (hv : v j=false) :
    step N ^ 2 / 2 ≤ hausdorffDist (body a b u) (body a b v) := by
  by_contra! h
  have hm : mark a b (pos j) ∈ body a b u :=
    subset_convexHull ℝ _ (Or.inr ⟨j,hu,rfl⟩)
  obtain ⟨x,hx,hd⟩ := exists_dist_lt_of_hausdorffDist_lt hm h
    (hausdorffEDist_ne_top_of_nonempty_of_bounded (body_nonempty _ _ _) (body_nonempty _ _ _)
      (compact_body _ _ _).isBounded (compact_body _ _ _).isBounded)
  have h₁ := (dist_le_pi_dist _ _ a).trans_lt hd
  have h₂ := (dist_le_pi_dist _ _ b).trans_lt hd
  simp only [Real.dist_eq,mark,if_true,Ne.symm hab,if_false,abs_lt] at h₁ h₂
  have ht := pos_limits j
  have hs : 0 ≤ step N := by unfold step; positivity
  have h₃ := mul_le_mul_of_nonneg_left h₁.2.le (hs.trans ht.1)
  nlinarith [support a b hab v j hv hx,h₂.1,mul_le_mul_of_nonneg_right ht.2 (sq_nonneg (step N))]

theorem convex_packing (d N : ℕ) (hd : 2≤d) :
    ∃ K : (Fin N → Bool) → Set (Fin d → ℝ),
      (∀ u, (K u).Nonempty ∧ IsCompact (K u) ∧ Convex ℝ (K u) ∧
        ∀ x∈K u, x ∈ closedBall 0 1 ∧ ∑ i, x i ^ 2 ≤ 1) ∧
      ∀ u v, u≠v → 1/(8*((N:ℝ)+1)^2) ≤ hausdorffDist (K u) (K v) := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have hab : a≠b := by simp [a,b]
  refine ⟨body a b,fun u => ⟨body_nonempty _ _ _,compact_body _ _ _,convex_convexHull _ _,
    fun _ hx => small_body a b u hx⟩,?_⟩
  intro u v h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rw [show 1/(8*((N:ℝ)+1)^2) = step N ^ 2/2 by unfold step; field_simp; ring]
  cases hu : u j <;> cases hv : v j
  · exact (hj (hu.trans hv.symm)).elim
  · rw [hausdorffDist_comm]
    exact separated a b hab v u j hv hu
  · exact separated a b hab u v j hu hv
  · exact (hj (hu.trans hv.symm)).elim

end MO425614.Packing
end
end

-- Upper
section
open Set Metric
noncomputable section
namespace MO425614

structure LocalModel {P X : Type*} {d : ℕ} (F : P → X → Fin d → ℝ) (S : Set X)
    (J I : Type*) [Fintype I] (M ε : ℝ) where
  piece : X → J
  basis : X → I → ℝ
  coef : P → J → Fin d → I → ℝ
  err_nonneg : 0 ≤ ε
  basis_le : ∀ x ∈ S, ∀ n, |basis x n| ≤ 1
  coef_le : ∀ p j b n, |coef p j b n| ≤ M
  approx_le : ∀ p, ∀ x ∈ S, ∀ b,
    |F p x b - ∑ n, coef p (piece x) b n * basis x n| ≤ ε

namespace LocalModel
variable {P X J I : Type*} [Fintype I] {d : ℕ} {F : P → X → Fin d → ℝ}
    {S : Set X} {M ε τ : ℝ}

private def bin (ht : 0<τ) (x : ℝ) (hx : |x| ≤ M) : Fin (⌊2*M/τ⌋₊+1) :=
  ⟨⌊(x+M)/τ⌋₊,Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) ht.le))⟩

private theorem same_bin (ht : 0<τ) {x y : ℝ} {hx : |x| ≤ M} {hy : |y| ≤ M}
    (he : bin ht x hx = bin ht y hy) : |x-y| ≤ τ := by
  have he' : ⌊(x+M)/τ⌋₊ = ⌊(y+M)/τ⌋₊ := congrArg Fin.val he
  have hx' := Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hx).1] : 0≤x+M) ht.le)
  have hy' := Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hy).1] : 0≤y+M) ht.le)
  have h₁ := Nat.lt_floor_add_one ((x+M)/τ)
  have h₂ := Nat.lt_floor_add_one ((y+M)/τ)
  rw [he'] at hx' h₁
  rw [le_div_iff₀ ht] at hx' hy'
  rw [div_lt_iff₀ ht] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def code (L : LocalModel F S J I M ε) (ht : 0<τ) (p : P) :
    J → Fin d → I → Fin (⌊2*M/τ⌋₊+1) :=
  fun j b n => bin ht _ (L.coef_le p j b n)

theorem same_code (L : LocalModel F S J I M ε) (ht : 0<τ) {p q : P}
    (he : L.code ht p = L.code ht q) {x : X} (hx : x∈S) :
    dist (F p x) (F q x) ≤ 2*ε+Fintype.card I*τ := by
  have := L.err_nonneg
  apply (dist_pi_le_iff (by positivity)).mpr
  intro b
  rw [Real.dist_eq]
  have hs : |(∑ n, L.coef p (L.piece x) b n * L.basis x n) -
      ∑ n, L.coef q (L.piece x) b n * L.basis x n| ≤ Fintype.card I*τ := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _n : I, τ)
    · apply Finset.sum_le_sum
      intro n _
      have hc : |L.coef p (L.piece x) b n-L.coef q (L.piece x) b n| ≤ τ :=
        same_bin ht (hx:=L.coef_le _ _ _ _) (hy:=L.coef_le _ _ _ _)
          (congrFun (congrFun (congrFun he (L.piece x)) b) n)
      rw [← sub_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (L.basis_le x hx n)).trans hc
    · simp
  obtain ⟨hp,hp'⟩ := abs_le.mp (L.approx_le p x hx b)
  obtain ⟨hq,hq'⟩ := abs_le.mp (L.approx_le q x hx b)
  obtain ⟨h,h'⟩ := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem same_range_bound (L : LocalModel F S J I M ε) (ht : 0<τ) {p q : P}
    (he : L.code ht p = L.code ht q) :
    hausdorffDist (F p '' S) (F q '' S) ≤ 2*ε+Fintype.card I*τ := by
  have := L.err_nonneg
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,mem_image_of_mem _ hx,L.same_code ht he hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,mem_image_of_mem _ hx,L.same_code ht he.symm hx⟩

theorem cover [Fintype J] (L : LocalModel F S J I M ε) (ht : 0<τ) :
    ∃ T : Finset P, T.card ≤ (⌊2*M/τ⌋₊+1)^(Fintype.card J*d*Fintype.card I) ∧
      ∀ p, ∃ q ∈ T, hausdorffDist (F p '' S) (F q '' S) ≤ 2*ε+Fintype.card I*τ := by
  classical
  let R := range (L.code ht)
  let repr : R → P := fun r => Classical.choose r.property
  refine ⟨Finset.univ.image repr,?_,?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ]
    apply le_trans (Fintype.card_le_of_injective (fun r : R => r.val) Subtype.val_injective)
    simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul]
    rw [show Fintype.card I*d*Fintype.card J=Fintype.card J*d*Fintype.card I by ring]
  · intro p
    let r : R := ⟨L.code ht p,p,rfl⟩
    exact ⟨repr r,Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩,
      L.same_range_bound ht (Classical.choose_spec r.property).symm⟩

end LocalModel
end MO425614
end
end

-- Missing
section
open Set Metric
namespace MO425614

theorem LocalModel.missing {P X J I : Type*} [Fintype I] [Fintype J]
    {d : ℕ} {F : P → X → Fin d → ℝ} {S : Set X} {M ε τ : ℝ}
    (L : LocalModel F S J I M ε) (hd : 2≤d) (hs : S.Nonempty)
    (hc : ∀ p, IsCompact (F p '' S)) (N : ℕ) (ht : 0<τ)
    (herr : 2*ε+Fintype.card I*τ ≤ 1/(16*((N:ℝ)+1)^2))
    (hsize : (⌊2*M/τ⌋₊+1)^(Fintype.card J*d*Fintype.card I) < 2^N) :
    ∃ K : Set (Fin d → ℝ), K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
      (∀ x∈K, x ∈ closedBall 0 1 ∧ ∑ i, x i ^ 2 ≤ 1) ∧
      ∀ p, 1/(32*((N:ℝ)+1)^2) ≤ hausdorffDist K (F p '' S) := by
  classical
  obtain ⟨K,hK,hsep⟩ := Packing.convex_packing d N hd
  by_contra hn
  have hnear (u : Fin N → Bool) : ∃ p, hausdorffDist (K u) (F p '' S) < 1/(32*((N:ℝ)+1)^2) := by
    by_contra! h
    exact hn ⟨K u,(hK u).1,(hK u).2.1,(hK u).2.2.1,(hK u).2.2.2,h⟩
  choose p hp using hnear
  have hfin (u : Fin N → Bool) : hausdorffEDist (K u) (F (p u) '' S) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hK u).1 (hs.image _) (hK u).2.1.isBounded
      (hc _).isBounded
  have hinj : Function.Injective (fun u => L.code ht (p u)) := by
    intro u v he
    by_contra hne
    have h₁ := hausdorffDist_triangle (u:=K v) (hfin u)
    have h₂ := hausdorffDist_triangle (u:=F (p u) '' S) (hfin v)
    rw [hausdorffDist_comm (s:=F (p u) '' S) (t:=K v)] at h₁
    have h₃ := (L.same_range_bound ht (show L.code ht (p u)=L.code ht (p v) from he).symm).trans herr
    have heq : 1/(8*((N:ℝ)+1)^2) =
        1/(16*((N:ℝ)+1)^2)+2*(1/(32*((N:ℝ)+1)^2)) := by field_simp; ring
    linarith only [h₁,h₂,h₃,heq,hp u,hp v,hsep u v hne]
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul] at hcard
  rw [show Fintype.card I*d*Fintype.card J=Fintype.card J*d*Fintype.card I by ring] at hcard
  exact hsize.not_ge hcard

end MO425614
end

-- EntropySizes
section
open Filter Topology
namespace MO425614

private theorem poly_small (C : ℝ) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^p ≤ 2^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt p
    (by norm_num : (1:ℝ)<2)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hn
  exact hn

theorem model_sizes (M K : ℝ) (hM : 0≤M) (hK : 0≤K) (m d : ℕ) :
    ∃ B : ℕ, ∀ᶠ n : ℕ in atTop,
      (⌊2*M/(1/(2:ℝ)^(2*n))⌋₊+1)^(m*d*(2*n)^d) ≤ 2^(B*n^(d+1)) ∧
      2*(K/(2:ℝ)^(2*n))+((2*n:ℕ)^d:ℕ)*(1/(2:ℝ)^(2*n)) ≤ 1/(2:ℝ)^n ∧
      1/(2:ℝ)^n ≤ 1/(16*(((B*n^(d+1)+1:ℕ):ℝ)+1)^2) := by
  let B := 3*m*d*2^d
  refine ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop 1,poly_small (2*M+1) 0,
    poly_small (2*K+2^d) d,poly_small (16*((B:ℝ)+2)^2) ((d+1)*2)] with n hn h₁ h₂ h₃
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  simp only [pow_zero,mul_one] at h₁
  have he : ⌊2*M/(1/(2:ℝ)^(2*n))⌋₊+1 ≤ 2^(3*n) := by
    have hf := Nat.floor_le (by positivity : 0 ≤ 2*M/(1/(2:ℝ)^(2*n)))
    have hx : (1:ℝ) ≤ 2^(2*n) := one_le_pow₀ (by norm_num)
    have hg : ((⌊2*M/(1/(2:ℝ)^(2*n))⌋₊:ℝ)+1) ≤ 2^(3*n) := by
      rw [show 3*n=n+2*n by omega,pow_add]
      have hf' : (⌊2*M/(1/(2:ℝ)^(2*n))⌋₊:ℝ) ≤ 2*M*2^(2*n) := hf.trans_eq (by field_simp)
      nlinarith [mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ 2^(2*n))]
    exact_mod_cast hg
  refine ⟨(Nat.pow_le_pow_left he _).trans_eq ?_,?_,?_⟩
  · rw [← pow_mul]
    congr 1
    unfold B
    rw [mul_pow,pow_succ]
    ring
  · push_cast
    rw [mul_pow,show 2*n=n+n by omega,pow_add]
    have hx : 2*K+2^d*(n:ℝ)^d ≤ 2^n := by
      have hb : (1:ℝ) ≤ (n:ℝ)^d := one_le_pow₀ hn'
      nlinarith [mul_nonneg hK (sub_nonneg.mpr hb)]
    field_simp
    linarith
  · apply one_div_le_one_div_of_le (by positivity)
    push_cast
    rw [pow_mul] at h₃
    have hb : (1:ℝ) ≤ (n:ℝ)^(d+1) := one_le_pow₀ hn'
    apply le_trans _ h₃
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num)

end MO425614
end

-- Entropy
section
open Set Filter Metric
namespace MO425614

variable {P X J : Type*} [Fintype J] {d : ℕ}
    {F : P → X → Fin d → ℝ} {S : Set X} {M K : ℝ}

/-- Uniform local expansions with exponentially small truncation errors
give an internal Hausdorff cover at every sufficiently fine dyadic scale. -/
theorem entropy_upper (hM : 0≤M) (hK : 0≤K)
    (hm : ∀ L : ℕ, 0<L → Nonempty (LocalModel F S J (Fin d → Fin L) M (K/2^L))) :
    ∃ B : ℕ, ∀ᶠ n : ℕ in atTop, ∃ T : Finset P,
      T.card ≤ 2^(B*n^(d+1)) ∧
      ∀ p, ∃ q ∈ T, hausdorffDist (F p '' S) (F q '' S) ≤ 1/(2:ℝ)^n := by
  obtain ⟨B,hB⟩ := model_sizes M K hM hK (Fintype.card J) d
  refine ⟨B,?_⟩
  filter_upwards [hB,eventually_ge_atTop 1] with n h hn
  obtain ⟨A⟩ := hm (2*n) (by omega)
  obtain ⟨T,ht,hc⟩ := A.cover (by positivity : 0 < 1/(2:ℝ)^(2*n))
  simp only [Fintype.card_fun,Fintype.card_fin] at ht hc
  refine ⟨T,ht.trans h.1,fun p => ?_⟩
  obtain ⟨q,hq,hpq⟩ := hc p
  exact ⟨q,hq,hpq.trans h.2.1⟩

/-- The same approximation hypothesis excludes a whole Hausdorff ball
around some compact convex subset of the unit ball. -/
theorem convex_gap (hd : 2≤d) (hs : S.Nonempty) (hc : ∀ p, IsCompact (F p '' S))
    (hM : 0≤M) (hK : 0≤K)
    (hm : ∀ L : ℕ, 0<L → Nonempty (LocalModel F S J (Fin d → Fin L) M (K/2^L))) :
    ∃ D : Set (Fin d → ℝ), D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧
      (∀ x∈D, x ∈ closedBall 0 1 ∧ ∑ i, x i ^ 2 ≤ 1) ∧
      ∃ r : ℝ, 0<r ∧ ∀ p, r ≤ hausdorffDist D (F p '' S) := by
  obtain ⟨B,hB⟩ := model_sizes M K hM hK (Fintype.card J) d
  obtain ⟨n,h,hn⟩ := (hB.and (eventually_ge_atTop 1)).exists
  obtain ⟨A⟩ := hm (2*n) (by omega)
  have hsize := lt_of_le_of_lt h.1
    (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) (Nat.lt_succ_self _))
  obtain ⟨D,h₀,h₁,h₂,h₃,h₄⟩ := A.missing hd hs hc (B*n^(d+1)+1)
    (by positivity : 0 < 1/(2:ℝ)^(2*n))
    (by simpa only [Fintype.card_fun,Fintype.card_fin] using h.2.1.trans h.2.2)
    (by simpa only [Fintype.card_fun,Fintype.card_fin] using hsize)
  exact ⟨D,h₀,h₁,h₂,h₃,_,by positivity,h₄⟩

end MO425614
end

-- SeriesModel
section
open Set Filter Metric Topology
noncomputable section
namespace MO425614

/-- The normalized coordinates on each piece lie in the unit cube.
A fourfold larger polydisc gives the displayed Cauchy coefficient bound. -/
structure Expansion {P X : Type*} {d : ℕ} (F : P → X → Fin d → ℝ) (S : Set X)
    (J : Type*) (M : ℝ) where
  piece : X → J
  coord : X → Fin d → ℝ
  coef : P → J → Fin d → (Fin d → ℕ) → ℝ
  nonneg : 0 ≤ M
  normalized : ∀ x ∈ S, ∀ i, |coord x i| ≤ 1
  cauchy : ∀ p j b a, |coef p j b a| ≤ M * (1/4:ℝ)^(∑ i, a i)
  expansion : ∀ p, ∀ x ∈ S, ∀ b, HasSum
    (fun a => coef p (piece x) b a * ∏ i, coord x i ^ a i) (F p x b)

namespace Expansion
variable {P X J : Type*} {d : ℕ} {F : P → X → Fin d → ℝ} {S : Set X} {M : ℝ}

private def liftIndex {L : ℕ} (a : Fin d → Fin L) : Fin d → ℕ := fun i => a i

private theorem lift_inj (d L : ℕ) : Function.Injective (@liftIndex d L) :=
  fun _ _ h => funext fun i => Fin.ext (congrFun h i)

private def cube (d L : ℕ) := Finset.univ.image (@liftIndex d L)

private theorem mem_cube {L : ℕ} {a : Fin d → ℕ} (h : ∀ i, a i < L) :
    a ∈ cube d L :=
  Finset.mem_image.mpr ⟨fun i => ⟨a i,h i⟩,Finset.mem_univ _,rfl⟩

private theorem coord_le (a : Fin d → ℕ) (i : Fin d) : a i ≤ ∑ j, a j :=
  Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem geometric_box (T : Finset (Fin d → ℕ)) :
    ∑ a ∈ T, (1/2:ℝ)^(∑ i, a i) ≤ 2^d := by
  let L := T.sup (fun a => ∑ i, a i) + 1
  have hs : T ⊆ cube d L := by
    intro a ha
    exact mem_cube fun i => Nat.lt_succ_of_le ((coord_le a i).trans
      (Finset.le_sup (f:=fun a => ∑ j, a j) ha))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans ?_
  have hg : (∑ i : Fin L, (1/2:ℝ)^i.val) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (1/2:ℝ)^i),geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ)-1 < 0)]
    linarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) L]
  rw [cube,Finset.sum_image (lift_inj d L).injOn]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  change (∑ a : Fin d → Fin L, ∏ i, (1/2:ℝ)^(a i).val) ≤ 2^d
  rw [← Fintype.prod_sum (fun _ : Fin d => fun j : Fin L => (1/2:ℝ)^j.val)]
  simpa using pow_le_pow_left₀ (by positivity) hg d

private theorem monomial (A : Expansion F S J M) {x : X} (hx : x ∈ S) (a : Fin d → ℕ) :
    |∏ i, A.coord x i ^ a i| ≤ 1 := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (A.normalized x hx i)

/-- Rectangular Taylor truncation, including a uniform bound on the whole omitted tail. -/
def model (A : Expansion F S J M) (L : ℕ) :
    LocalModel F S J (Fin d → Fin L) M (M*2^d/2^L) where
  piece := A.piece
  basis x n := ∏ i, A.coord x i ^ (n i).val
  coef p j b n := A.coef p j b (liftIndex n)
  err_nonneg := by have := A.nonneg; positivity
  basis_le _ hx n := A.monomial hx (liftIndex n)
  coef_le p j b n := (A.cauchy p j b (liftIndex n)).trans
    (mul_le_of_le_one_right A.nonneg (pow_le_one₀ (by norm_num) (by norm_num)))
  approx_le := by
    intro p x hx b
    have hm := A.nonneg
    let term (a : Fin d → ℕ) := A.coef p (A.piece x) b a * ∏ i, A.coord x i ^ a i
    have ht : Tendsto (fun T : Finset (Fin d → ℕ) => ∑ a ∈ T, term a) atTop
        (𝓝 (F p x b)) := A.expansion p x hx b
    have he : (∑ a ∈ cube d L, term a) = ∑ n : Fin d → Fin L, term (liftIndex n) :=
      Finset.sum_image (lift_inj d L).injOn
    change |F p x b - ∑ n : Fin d → Fin L, term (liftIndex n)| ≤ _
    rw [← he]
    apply le_of_tendsto (ht.sub_const _).abs
    filter_upwards [eventually_ge_atTop (cube d L)] with T hT
    rw [← Finset.sum_sdiff (show cube d L ⊆ T from hT),add_sub_cancel_right]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ a ∈ T \ cube d L, (M * (1/2:ℝ)^L) * (1/2:ℝ)^(∑ i, a i) := by
        apply Finset.sum_le_sum
        intro a ha
        have hl : L ≤ ∑ i, a i := le_of_not_gt fun h =>
          (Finset.mem_sdiff.mp ha).2 (mem_cube fun i => (coord_le a i).trans_lt h)
        dsimp only [term]
        rw [abs_mul]
        apply (mul_le_of_le_one_right (abs_nonneg _) (A.monomial hx a)).trans
        apply (A.cauchy _ _ _ _).trans
        rw [show (1/4:ℝ) = 1/2 * (1/2) by norm_num,mul_pow,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl) hm) (by positivity)
      _ ≤ (M * (1/2:ℝ)^L) * 2^d := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geometric_box _) (by positivity)
      _ = _ := by rw [div_pow,one_pow]; ring

theorem models (A : Expansion F S J M) :
    ∀ L : ℕ, 0<L → Nonempty (LocalModel F S J (Fin d → Fin L) M (M*2^d/2^L)) :=
  fun L _ => ⟨A.model L⟩

end Expansion
end MO425614
end
end

-- Package
section
theorem OMA.solution : type_of% @OMA.S_mo_425614.main := by
  constructor
  · intro S I inst s m a η M σ ρ h q b hs grid hx hj g hc hb hl hv
    have scales : MO425614.Scales m a η M σ ρ h :=
      ⟨b.hm, b.ha, b.he, b.hM, b.hs, b.hr, b.hh, b.small, b.height, b.cost, b.lip⟩
    exact MO425614.range_packing scales hs grid hx hj g hc hb hl hv
  · intro P X J I fi fj d F S M ε τ L ht
    let model : MO425614.LocalModel F S J I M ε :=
      ⟨L.piece, L.basis, L.coef, L.err_nonneg, L.basis_le, L.coef_le, L.approx_le⟩
    exact model.cover ht
end

import OMAStatements.S_mo_508792
import Mathlib

/-!
# A local obstruction for Talagrand partitions of the simplex

Source: Daan, MathOverflow question 508792
https://mathoverflow.net/questions/508792

The statement is @KKKkr-coder’s original contribution in upstream PR #176731.
Proof and additional formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- LocalGap
section
open OMA.S_mo_508792 Filter Topology Set
open scoped ENNReal
namespace MO508792
variable {X : Type*} [MetricSpace X]

theorem level_le_cost (p : Labels X) (n : ℕ) (x : X) :
    ENNReal.ofReal ((Real.sqrt 2)^n) * Metric.ediam (cell p n x) ≤ cost p := by
  unfold cost
  exact le_trans (ENNReal.le_tsum (f := fun j => ENNReal.ofReal ((Real.sqrt 2)^j) *
    Metric.ediam (cell p j x)) n) (le_iSup (fun y => ∑' j : ℕ, ENNReal.ofReal ((Real.sqrt 2)^j) * Metric.ediam (cell p j y)) x)

theorem same_label_small (p : Labels X) (hp : cost p < 1)
    (n : ℕ) (x y : X) (he : p n x = p n y) :
    (Real.sqrt 2)^n * dist x y < 1 := by
  by_contra! h
  have hh := ENNReal.one_le_ofReal.mpr h
  rw [ENNReal.ofReal_mul (by positivity),← edist_dist] at hh
  have hd := Metric.edist_le_ediam_of_mem (s := cell p n x)
    (show x ∈ cell p n x from rfl) (show y ∈ cell p n x from he.symm)
  exact hp.not_ge (hh.trans ((mul_le_mul le_rfl hd (by positivity) (by positivity)).trans (level_le_cost p n x)))

/-- The inner labelling may depend on the whole outer cell. Index it by the
outer label, so equal labels select exactly the same inner partition. -/
theorem large_local (p : Labels X) (n : ℕ)
    (pack : ∀ f : X → Fin (maxCells n) × Fin (maxCells n),
      ∃ x y, f x = f y ∧ 1 ≤ (Real.sqrt 2)^n * dist x y) :
    ∃ x, 1 ≤ gammaTwo (cell p n x) := by
  classical
  by_contra! h
  let J := range (p n)
  let fiber (j : J) := {x | p n x = j.val}
  have exists_inner (j : J) : ∃ q : Labels (fiber j), cost q < 1 := by
    rcases j with ⟨_,x,rfl⟩
    obtain ⟨q,hq⟩ := iInf_lt_iff.mp (show gammaTwo (cell p n x) < 1 from h x)
    exact ⟨q.val,hq⟩
  choose q hq using exists_inner
  let j : X → J := fun x => ⟨p n x,x,rfl⟩
  let tag := fun x => q (j x) n ⟨x,rfl⟩
  obtain ⟨x,y,he,hd⟩ := pack (fun x => (p n x,tag x))
  have hxy : p n x = p n y := congrArg Prod.fst he
  have hj : j y = j x := Subtype.ext hxy.symm
  have change_tag (k : J) (hk : j y = k) :
      tag y = q k n ⟨y,show p n y = k.val from congrArg Subtype.val hk⟩ := by
    subst k
    rfl
  have ht : tag x = tag y := congrArg Prod.snd he
  exact hd.not_gt (same_label_small (q (j x)) (hq _) n ⟨x,rfl⟩ ⟨y,hxy.symm⟩
    (ht.trans (change_tag _ hj)))

end MO508792
end

-- Growth
section
open Filter Topology
namespace MO508792

private theorem log_factor (k : ℕ) (hk : 0 < k) :
    Real.sqrt (Real.log ((256*2^(2*k) : ℕ) : ℝ) + 1) ≤ 20*k := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have h₃ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 256 by norm_num)
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ k by positivity)]

theorem choose_level (C : ℝ) (hc : 0 < C) :
    ∃ k : ℕ, 0 < k ∧ 2*k+9 ≤ 2^k ∧
      C * Real.sqrt (Real.log ((256*2^(2*k) : ℕ) : ℝ) + 1) *
        (2 * ((10*(k:ℝ)+50)*(Real.sqrt 2)^k)) < (Real.sqrt 2)^(2*k) := by
  have hr : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₁ := (tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 2 by norm_num)).eventually_lt_const (show (0:ℝ) < 1/11 by norm_num)
  have h₂ := (tendsto_pow_const_div_const_pow_of_one_lt 2 hr).eventually_lt_const
    (show (0:ℝ) < 1/(2400*C) by positivity)
  obtain ⟨k,hk,ha,hb⟩ := ((eventually_gt_atTop 0).and (h₁.and h₂)).exists
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ha' : (k:ℝ)^1 * 11 < 1 * 2^k := (div_lt_div_iff₀ (by positivity) (by norm_num)).mp ha
  have hb' : (k:ℝ)^2 * (2400*C) < 1 * (Real.sqrt 2)^k :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).mp hb
  refine ⟨k,hk,?_,?_⟩
  · have ht : 2*(k:ℝ)+9 ≤ 2^k := by linarith
    exact_mod_cast ht
  · rw [show (Real.sqrt 2)^(2*k) = (Real.sqrt 2)^k * (Real.sqrt 2)^k by rw [← pow_add, two_mul]]
    calc
      _ ≤ C * (20*k) * (2 * ((60*(k:ℝ))*(Real.sqrt 2)^k)) := by
        gcongr
        · exact log_factor k hk
        · linarith
      _ = ((k:ℝ)^2 * (2400*C)) * (Real.sqrt 2)^k := by ring
      _ < _ := mul_lt_mul_of_pos_right (by simpa using hb') (by positivity)

end MO508792
end

-- Obstruction
section
open OMA.S_mo_508792
open scoped ENNReal
namespace MO508792

theorem obstruction {X : Type*} [MetricSpace X] (p : Labels X) (n : ℕ)
    (pack : ∀ f : X → Fin (maxCells n) × Fin (maxCells n),
      ∃ x y, f x = f y ∧ 1 ≤ (Real.sqrt 2)^n * dist x y)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : gammaTwo X ≤ ENNReal.ofReal B)
    (hc : cost p ≤ 2 * gammaTwo X)
    (hl : ∀ x, gammaTwo (cell p n x) ≤ ENNReal.ofReal A * Metric.ediam (cell p n x)) :
    (Real.sqrt 2)^n ≤ A * (2*B) := by
  obtain ⟨x,hx⟩ := large_local p n pack
  let w := ENNReal.ofReal ((Real.sqrt 2)^n)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A*(2*B))).mp
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  calc
    w = w * 1 := (mul_one w).symm
    _ ≤ w * (ENNReal.ofReal A * Metric.ediam (cell p n x)) := by
      gcongr
      exact hx.trans (hl x)
    _ = ENNReal.ofReal A * (w * Metric.ediam (cell p n x)) := mul_left_comm _ _ _
    _ ≤ ENNReal.ofReal A * (2 * ENNReal.ofReal B) := by
      have h : w * Metric.ediam (cell p n x) ≤ 2 * ENNReal.ofReal B :=
        (level_le_cost p n x).trans (hc.trans (by gcongr))
      gcongr

end MO508792
end

-- Code
section
open OMA.S_mo_508792 Finset
noncomputable section
namespace MO508792
variable {d : ℕ}

def changed (x y : Fin d → Fin 256) := univ.filter (fun i => x i ≠ y i)

/-- Attach to each word its label and the positions where it differs from the
chosen representative of that label. Within a fiber, those positions encode it. -/
theorem word_pair (hd : 0 < d) {C : Type*} [Fintype C] (hc : Fintype.card C ≤ 4^d)
    (f : (Fin d → Fin 256) → C) :
    ∃ x y, f x = f y ∧ d ≤ 2 * (changed x y).card := by
  classical
  let r := Function.invFun f
  let bucket := fun x => (f x, changed x (r (f x)))
  have hb : Fintype.card (C × Finset (Fin d)) * 16^d < Fintype.card (Fin d → Fin 256) := by
    simp only [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Fintype.card_fun]
    calc
      _ ≤ 4^d * 2^d * 16^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ < 256^d := by
        rw [← mul_pow,← mul_pow]
        exact Nat.pow_lt_pow_left (by decide) hd.ne'
  obtain ⟨⟨c,s⟩,hs⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := bucket) hb
  let B := univ.filter (fun x => bucket x = (c,s))
  have he (x : ↥B) : f x.val = c ∧ changed x.val (r c) = s := by
    have h := Prod.mk.inj (mem_filter.mp x.property).2
    exact ⟨h.1,h.1 ▸ h.2⟩
  let g := fun x : ↥B => fun i : ↥s => x.val i
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact congrFun h ⟨i,hi⟩
    have aux (z : ↥B) : z.val i = r c i := by
      by_contra hn
      exact hi ((he z).2 ▸ (mem_filter.mpr ⟨mem_univ i,hn⟩ : i ∈ changed z.val (r c)))
    exact (aux x).trans (aux y).symm
  have hcard := Fintype.card_le_of_injective g hg
  have hlt : 16^d < 256^s.card := by
    apply lt_of_lt_of_le (show 16^d < B.card from hs)
    simpa [Fintype.card_fun] using hcard
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card from lt_trans (by positivity) hs)
  have he' := he ⟨x,hx⟩
  change f x = c ∧ changed x (r c) = s at he'
  refine ⟨x,r c,he'.1.trans (Function.invFun_eq ⟨x,he'.1⟩).symm,?_⟩
  rw [he'.2]
  by_contra! hn
  have h := Nat.pow_le_pow_right (show 0 < 16 by decide) hn.le
  rw [pow_mul] at h
  exact hlt.not_ge h

def wordIndex (d : ℕ) : (Fin 256 × Fin d) ≃ Fin (256*d) :=
  Fintype.equivFinOfCardEq (by simp)

def oneHot (hd : 0 < d) (x : Fin d → Fin 256) : Simplex (256*d) :=
  let b := fun p : Fin 256 × Fin d => if p.1 = x p.2 then (d:ℝ)⁻¹ else 0
  ⟨WithLp.toLp 2 (b ∘ (wordIndex d).symm), by
    constructor
    · intro i
      change 0 ≤ b _
      unfold b
      split <;> positivity
    · change ∑ i, b ((wordIndex d).symm i) = 1
      rw [(wordIndex d).symm.sum_comp b,Fintype.sum_prod_type,sum_comm]
      simp [b,hd.ne']⟩

private theorem oneHot_block (x y : Fin 256) (r : ℝ) :
    (∑ i, dist (if i=x then r else 0) (if i=y then r else 0)^2) =
      if x = y then 0 else 2*r^2 := by
  by_cases h : x=y
  · simp [h]
  rw [if_neg h]
  have he (i : Fin 256) :
      dist (if i=x then r else 0) (if i=y then r else 0)^2 =
        (if i=x then r^2 else 0) + (if i=y then r^2 else 0) := by
    by_cases hx : i=x
    · subst i
      simp [h]
    · by_cases hy : i=y <;> simp [hx,hy,Ne.symm h]
  simp_rw [he,sum_add_distrib]
  simp [two_mul]

theorem word_dist_sq (hd : 0 < d) (x y : Fin d → Fin 256) :
    dist (oneHot hd x) (oneHot hd y)^2 = (changed x y).card * (2*((d:ℝ)⁻¹)^2) := by
  rw [Subtype.dist_eq,EuclideanSpace.dist_sq_eq]
  let b := fun p : Fin 256 × Fin d =>
    dist (if p.1=x p.2 then (d:ℝ)⁻¹ else 0) (if p.1=y p.2 then (d:ℝ)⁻¹ else 0)^2
  change (∑ i, b ((wordIndex d).symm i)) = _
  rw [(wordIndex d).symm.sum_comp b,Fintype.sum_prod_type,sum_comm]
  unfold b
  simp_rw [oneHot_block]
  rw [changed,card_filter,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : x i = y i <;> simp [h]

theorem same_color_far (k : ℕ) (hk : 0 < k)
    (f : Simplex (256*2^(2*k)) → Fin (maxCells (2*k)) × Fin (maxCells (2*k))) :
    ∃ x y, f x = f y ∧ 1 ≤ (Real.sqrt 2)^(2*k) * dist x y := by
  let d := 2^(2*k)
  have hd : 0 < d := by unfold d; positivity
  have hm : maxCells (2*k) = 2^d := by
    unfold d
    generalize hn : 2*k = n
    cases n with
    | zero => omega
    | succ n => rfl
  have hc : Fintype.card (Fin (maxCells (2*k)) × Fin (maxCells (2*k))) ≤ 4^d := by
    rw [Fintype.card_prod,Fintype.card_fin,hm,← mul_pow]
    exact le_rfl
  obtain ⟨x,y,hxy,h⟩ := word_pair hd hc (fun w => f (oneHot hd w))
  refine ⟨_,_,hxy,?_⟩
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hr : (d:ℝ) ≤ 2*(changed x y).card := by exact_mod_cast h
  have he : ((Real.sqrt 2)^(2*k))^2 = (d:ℝ) := by
    rw [← pow_mul,mul_comm (2*k),pow_mul,Real.sq_sqrt (by norm_num)]
    simp [d]
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_pow,mul_pow,he,word_dist_sq]
  change (1:ℝ) ≤ (d:ℝ) * ((changed x y).card * (2*((d:ℝ)⁻¹)^2))
  field_simp
  linarith
end MO508792
end
end

-- Refutation
section
open OMA.S_mo_508792
open scoped ENNReal
namespace MO508792

theorem refute_of_upper
    (upper : ∀ k : ℕ, 0 < k → 2*k+9 ≤ 2^k →
      gammaTwo (Simplex (256*2^(2*k))) ≤ ENNReal.ofReal ((10*(k:ℝ)+50)*(Real.sqrt 2)^k)) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      ∃ labels : Labels (Simplex m), Refines labels ∧
        cost labels ≤ 2 * gammaTwo (Simplex m) ∧
        ∀ n (x : Simplex m),
          gammaTwo (cell labels n x) ≤ ENNReal.ofReal (C * Real.sqrt (Real.log (m : ℝ) + 1)) *
            Metric.ediam (cell labels n x)) := by
  rintro ⟨C,hC,h⟩
  obtain ⟨k,hk,hb,hlt⟩ := choose_level C hC
  obtain ⟨p,_,hc,hl⟩ := h (256*2^(2*k)) (by positivity)
  exact hlt.not_ge (obstruction p (2*k) (same_color_far k hk) (by positivity)
    (by positivity) (upper k hk hb) hc (hl _))

end MO508792
end

-- Quant
section
open Set
open OMA.S_mo_508792
noncomputable section
namespace MO508792

variable {m : ℕ}

private def quant (L : ℕ) (x : Simplex m) (i : Fin m) : ℕ := ⌊(L:ℝ)*x.val i⌋₊

private theorem quant_sum (L : ℕ) (x : Simplex m) : ∑ i, quant L x i ≤ L := by
  have he : ∑ i, (quant L x i:ℝ) ≤ L := by
    calc
      _ ≤ ∑ i, (L:ℝ)*x.val i := Finset.sum_le_sum fun i _ =>
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (x.property.1 i))
      _ = L := by rw [← Finset.mul_sum,x.property.2,mul_one]
  exact_mod_cast he

-- Each mass unit occupies one slot labelled by its coordinate.
-- Choosing the embedding from the counts alone makes labels consistent.
private def arrange (L : ℕ) (q : Fin m → ℕ) (h : ∑ i, q i ≤ L) :
    (Σ i, Fin (q i)) ↪ Fin L :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h))

private abbrev slots (L : ℕ) (x : Simplex m) := arrange L (quant L x) (quant_sum L x)

private def encode (L : ℕ) (q : Fin m → ℕ) (h : ∑ i, q i ≤ L) : Fin L → Option (Fin m) :=
  Function.extend (arrange L q h) (fun p => some p.1) (fun _ => none)

private theorem encode_eq {L : ℕ} {p q : Fin m → ℕ} (hp : ∑ i, p i ≤ L)
    (hq : ∑ i, q i ≤ L) (he : p=q) : encode L p hp=encode L q hq := by
  subst q
  rfl

private def record (L : ℕ) (x : Simplex m) : Fin L → Option (Fin m) :=
  encode L (quant L x) (quant_sum L x)

private theorem recover_le {L : ℕ} {x y : Simplex m} (h : record L x=record L y) (i : Fin m) :
    quant L x i ≤ quant L y i := by
  have ha (j : Fin (quant L x i)) : ∃ k : Fin (quant L y i), slots L y ⟨i,k⟩ = slots L x ⟨i,j⟩ := by
    let b := slots L x ⟨i,j⟩
    have hb : record L y b = some i := by
      rw [← h]
      exact (slots L x).injective.extend_apply (fun p => some p.1) (fun _ => none) ⟨i,j⟩
    by_cases hex : ∃ p, slots L y p = b
    · obtain ⟨⟨u,k⟩,hk⟩ := hex
      rw [← hk,record,encode,(slots L y).injective.extend_apply] at hb
      have hu : u=i := Option.some.inj hb
      subst u
      exact ⟨k,hk⟩
    · rw [record,encode,Function.extend_apply' _ _ _ hex] at hb
      contradiction
  choose f hf using ha
  have hinj : Function.Injective f := by
    intro j k he
    have heq : (⟨i,j⟩ : Σ u, Fin (quant L x u)) = ⟨i,k⟩ := (slots L x).injective
      (by rw [← hf j,← hf k,he])
    simpa using heq
  simpa using Fintype.card_le_of_injective f hinj

private theorem rec_eq {L : ℕ} {x y : Simplex m} :
    record L x=record L y ↔ quant L x=quant L y := by
  refine ⟨fun h => funext fun i => le_antisymm (recover_le h i) (recover_le h.symm i),?_⟩
  intro h
  exact encode_eq (quant_sum L x) (quant_sum L y) h

private theorem quant_down (L : ℕ) (x : Simplex m) (i : Fin m) :
    quant (2*L) x i / 2 = quant L x i := by
  unfold quant
  rw [← Nat.floor_div_natCast]
  push_cast
  congr 1
  ring

private theorem count_codes {k n : ℕ} (hk : 0<k) (hm : m+1 ≤ 2^(2^k)) (hn : k ≤ n) :
    Fintype.card (Fin (2^(n-k)) → Option (Fin m)) ≤ Fintype.card (Fin (maxCells n)) := by
  simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin]
  have he : maxCells n = 2^(2^n) := by
    cases n with
    | zero => omega
    | succ => rfl
  rw [he]
  exact (Nat.pow_le_pow_left hm _).trans_eq (by
    rw [← pow_mul,← pow_add,Nat.add_sub_of_le hn])

private def codeEmb {k : ℕ} (hk : 0<k) (hm : m+1 ≤ 2^(2^k)) (n : ℕ) (hn : k≤n) :
    (Fin (2^(n-k)) → Option (Fin m)) ↪ Fin (maxCells n) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (count_codes hk hm hn))

def gridLabels {k : ℕ} (hk : 0<k) (hm : m+1 ≤ 2^(2^k)) : Labels (Simplex m) :=
  fun n x => if h : k≤n then codeEmb hk hm n h (record (2^(n-k)) x)
    else ⟨0,by cases n <;> simp [maxCells]⟩

private theorem grid_eq {k n : ℕ} {hk : 0<k} {hm : m+1 ≤ 2^(2^k)} {x y : Simplex m}
    (hn : k≤n) : gridLabels hk hm n x = gridLabels hk hm n y ↔
    quant (2^(n-k)) x = quant (2^(n-k)) y := by
  simp only [gridLabels,dif_pos hn,(codeEmb hk hm n hn).injective.eq_iff,rec_eq]

theorem grid_refines {k : ℕ} (hk : 0<k) (hm : m+1 ≤ 2^(2^k)) : Refines (gridLabels hk hm) := by
  intro n x y he
  by_cases hn : k≤n
  · rw [grid_eq (by omega : k≤n+1),show n+1-k=n-k+1 by omega,pow_succ'] at he
    apply (grid_eq hn).mpr
    funext i
    rw [← quant_down _ x,← quant_down _ y,he]
  · simp [gridLabels,hn]

private theorem coord_le_one (x : Simplex m) (i : Fin m) : x.val i ≤ 1 := by
  apply le_trans _ x.property.2.le
  exact Finset.single_le_sum (f:=fun j => x.val j) (fun j _ => x.property.1 j) (Finset.mem_univ i)

theorem grid_coord {k n : ℕ} {hk : 0<k} {hm : m+1 ≤ 2^(2^k)} {x y : Simplex m}
    (h : gridLabels hk hm n x = gridLabels hk hm n y) (i : Fin m) :
    |x.val i-y.val i| ≤ 1/(2:ℝ)^(n-k) := by
  by_cases hn : k≤n
  · let L := 2^(n-k)
    have he : quant L x i = quant L y i := congrFun ((grid_eq hn).mp h) i
    have hx : (quant L x i : ℝ) ≤ L*x.val i :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (x.property.1 i))
    have hy : (quant L y i : ℝ) ≤ L*y.val i :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (y.property.1 i))
    have hx' : L*x.val i < (quant L x i : ℝ)+1 := Nat.lt_floor_add_one _
    have hy' : L*y.val i < (quant L y i : ℝ)+1 := Nat.lt_floor_add_one _
    rw [he] at hx hx'
    have hp : 0 < (L:ℝ) := by unfold L; positivity
    rw [show (2:ℝ)^(n-k)=(L:ℝ) by unfold L; norm_num,le_div_iff₀ hp,
      ← abs_of_pos hp,← abs_mul]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn),pow_zero,div_one]
    exact abs_le.mpr ⟨by linarith [x.property.1 i,coord_le_one y i],
      by linarith [y.property.1 i,coord_le_one x i]⟩

end MO508792
end
end

-- GridCost
section
open OMA.S_mo_508792
open scoped ENNReal
noncomputable section
namespace MO508792

private theorem root_power (n : ℕ) : ((Real.sqrt 2)^n)^2 = (2:ℝ)^n := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]

private theorem grid_dist {m k n : ℕ} {hk : 0<k} {hm : m+1 ≤ 2^(2^k)}
    {x y : Simplex m} (h : gridLabels hk hm n x = gridLabels hk hm n y) :
    dist x y ^ 2 ≤ 2/(2:ℝ)^(n-k) ∧ dist x y ^ 2 ≤ (m:ℝ)/((2:ℝ)^(n-k))^2 := by
  rw [Subtype.dist_eq,EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq]
  constructor
  · calc
      _ ≤ ∑ i, (1/(2:ℝ)^(n-k))*(x.val i+y.val i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [sq]
        have ha : |x.val i-y.val i| ≤ x.val i+y.val i :=
          abs_le.mpr ⟨by linarith [x.property.1 i], by linarith [y.property.1 i]⟩
        exact mul_le_mul (grid_coord h i) ha (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,x.property.2,y.property.2]
        ring
  · calc
      _ ≤ ∑ _i : Fin m, (1/(2:ℝ)^(n-k))^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (grid_coord h i) 2
      _ = _ := by simp [div_eq_mul_inv]

theorem grid_front {m k n : ℕ} {hk : 0<k} {hm : m+1 ≤ 2^(2^k)}
    {x y : Simplex m} (h : gridLabels hk hm n x = gridLabels hk hm n y) :
    (Real.sqrt 2)^n * dist x y ≤ 2*(Real.sqrt 2)^k := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,root_power,root_power]
  have hp : (2:ℝ)^n ≤ 2^k*2^(n-k) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (2:ℝ)^k*2^(n-k)*(2/2^(n-k)) := mul_le_mul hp (grid_dist h).1 (sq_nonneg _) (by positivity)
    _ = 2*(2:ℝ)^k := by field_simp
    _ ≤ _ := by gcongr; norm_num

theorem grid_tail {k j : ℕ} {hk : 0<k} {hm : 256*2^(2*k)+1 ≤ 2^(2^k)}
    {x y : Simplex (256*2^(2*k))}
    (h : gridLabels hk hm (j+(k+(2*k+8))) x = gridLabels hk hm (j+(k+(2*k+8))) y) :
    (Real.sqrt 2)^(j+(k+(2*k+8))) * dist x y ≤ (Real.sqrt 2)^k*((Real.sqrt 2)⁻¹)^j := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,root_power,root_power,inv_pow,inv_pow,root_power]
  apply le_trans (mul_le_mul_of_nonneg_left (grid_dist h).2 (by positivity))
  rw [show j+(k+(2*k+8))-k=j+(2*k+8) by omega]
  push_cast
  simp only [pow_add]
  apply le_of_eq
  field_simp
  ring

theorem weighted_cell {X : Type*} [MetricSpace X] (labels : Labels X) (n : ℕ) (x : X) (B : ℝ)
    (h : ∀ y z, labels n y = labels n z → (Real.sqrt 2)^n * dist y z ≤ B) :
    ENNReal.ofReal ((Real.sqrt 2)^n) * Metric.ediam (cell labels n x) ≤ ENNReal.ofReal B := by
  have hp : 0 < (Real.sqrt 2)^n := by positivity
  have hd : Metric.ediam (cell labels n x) ≤ ENNReal.ofReal (B/(Real.sqrt 2)^n) := by
    apply Metric.ediam_le
    intro y hy z hz
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hp,mul_comm]
    exact h y z ((show labels n y=labels n x from hy).trans (show labels n z=labels n x from hz).symm)
  apply le_trans (mul_le_mul le_rfl hd (by positivity) (by positivity))
  rw [← ENNReal.ofReal_mul hp.le,mul_div_cancel₀ _ hp.ne']

end MO508792
end
end

-- Series
section
open scoped ENNReal
namespace MO508792

private theorem split_sum (N : ℕ) (f : ℕ → ℝ≥0∞) (w r : ℝ)
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hu : r < 1)
    (hfront : ∀ n, f n ≤ ENNReal.ofReal (2*w))
    (htail : ∀ j, f (j+N) ≤ ENNReal.ofReal (w*r^j)) :
    (∑' n, f n) ≤ ENNReal.ofReal ((N:ℝ)*(2*w) + w*(1-r)⁻¹) := by
  have hg := (hasSum_geometric_of_lt_one hr hu).mul_left w
  have h₁ : (∑ i ∈ Finset.range N, f i) ≤ ∑ _i ∈ Finset.range N, ENNReal.ofReal (2*w) :=
    Finset.sum_le_sum fun i _ => hfront i
  have h₂ : (∑' j, f (j+N)) ≤ ∑' j : ℕ, ENNReal.ofReal (w*r^j) :=
    ENNReal.tsum_le_tsum htail
  have hsum : HasSum (fun j => f (j+N)) (∑' j, f (j+N)) := ENNReal.summable.hasSum
  rw [hsum.sum_range_add.tsum_eq]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hw (pow_nonneg hr j)) hg.summable,
    hg.tsum_eq, Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ENNReal.ofReal_add (by positivity : 0 ≤ (N:ℝ)*(2*w)) (mul_nonneg hw (inv_nonneg.mpr (sub_nonneg.mpr hu.le))),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ)),ENNReal.ofReal_natCast]

theorem grid_series (k : ℕ) (f : ℕ → ℝ≥0∞)
    (hfront : ∀ n, f n ≤ ENNReal.ofReal (2*(Real.sqrt 2)^k))
    (htail : ∀ j, f (j+(k+(2*k+8))) ≤ ENNReal.ofReal ((Real.sqrt 2)^k*((Real.sqrt 2)⁻¹)^j)) :
    (∑' n, f n) ≤ ENNReal.ofReal ((10*(k:ℝ)+50)*(Real.sqrt 2)^k) := by
  let N := k+(2*k+8)
  let r := (Real.sqrt 2)⁻¹
  let w := (Real.sqrt 2)^k
  have hw : 0 ≤ w := by unfold w; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hu : r ≤ 3/4 := by
    apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 2))).mpr
    have h : 4/3 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hb : (1-r)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-r)).mpr (by linarith)
  refine (split_sum N f w r hw hr (by linarith) hfront htail).trans ?_
  apply ENNReal.ofReal_le_ofReal
  change (N:ℝ)*(2*w) + w*(1-r)⁻¹ ≤ (10*(k:ℝ)+50)*w
  unfold N
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hb hw, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hw]

end MO508792
end

-- SimplexUpper
section
open OMA.S_mo_508792
open scoped ENNReal
namespace MO508792

theorem simplex_upper (k : ℕ) (hk : 0<k) (hb : 2*k+9 ≤ 2^k) :
    gammaTwo (Simplex (256*2^(2*k))) ≤ ENNReal.ofReal ((10*(k:ℝ)+50)*(Real.sqrt 2)^k) := by
  have hm : 256*2^(2*k)+1 ≤ 2^(2^k) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) hb)
    rw [pow_add]
    have : 0 < 2^(2*k) := by positivity
    norm_num
    omega
  unfold gammaTwo
  apply le_trans (iInf_le _ ⟨gridLabels hk hm,grid_refines hk hm⟩)
  change cost (gridLabels hk hm) ≤ _
  apply iSup_le
  intro x
  apply grid_series k
  · intro n
    exact weighted_cell _ _ _ _ fun _ _ h => grid_front h
  · intro j
    exact weighted_cell _ _ _ _ fun _ _ h => grid_tail h

end MO508792
end

-- Entry
section
open OMA.S_mo_508792
open scoped ENNReal
namespace MO508792

theorem refute :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      ∃ labels : Labels (Simplex m), Refines labels ∧
        cost labels ≤ 2 * gammaTwo (Simplex m) ∧
        ∀ n (x : Simplex m),
          gammaTwo (cell labels n x) ≤ ENNReal.ofReal (C * Real.sqrt (Real.log (m : ℝ) + 1)) *
            Metric.ediam (cell labels n x)) :=
  refute_of_upper simplex_upper

end MO508792
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508792.main) := MO508792.refute

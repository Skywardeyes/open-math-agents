import OMAStatements.S_mo_365121
import Mathlib

/-!
# Counterexamples to both original activity identities

Source: https://mathoverflow.net/questions/365121
Credit: @Skywardeyes with OpenAI Codex.
The original question uses the sum of appearance and disappearance counts.
The journal version uses their difference. These proofs retain the original sign.
-/

section
open Finset Filter Classical
open scoped Topology
noncomputable section
namespace MO365121



def literalWeight {s : ℕ} (q t : ℝ) (w : Config s) : ℝ := q ^ energy w * t ^ (2*marks w)

def swapPrefix (s k i : ℕ) : ℕ := if i<k then ground (s+1) i else ground s i

theorem swapPrefix_admissible (s k : ℕ) (hk : ground s k = 1) :
    ∀ i, 0 < swapPrefix s k i ∨ 0 < swapPrefix s k (i+1) := by
  intro i
  by_cases h : i<k
  · by_cases h' : i+1<k
    · simp only [swapPrefix,if_pos h,if_pos h',ground]
      omega
    · have hi : i+1=k := by omega
      right
      rw [hi]
      simp [swapPrefix,hk]
  · have h' : ¬ i+1<k := by omega
    simp only [swapPrefix,if_neg h,if_neg h',ground]
    omega

def swapped (s k : ℕ) (hk : ground s k = 1) : Config s :=
  ⟨swapPrefix s k, swapPrefix_admissible s k hk, k, fun i h => if_neg (by omega)⟩

theorem cutoff_swapped (s k : ℕ) (hk : ground s k = 1) : cutoff (swapped s k hk) = k := by
  apply Nat.le_antisymm
  · change Nat.find (swapped s k hk).property.2 ≤ k
    apply Nat.find_min'
    intro i hi
    exact if_neg (Nat.not_lt.mpr hi)
  · by_contra! h
    obtain eq := Nat.find_spec (swapped s k hk).property.2 _ (le_refl _)
    change swapPrefix s k (cutoff (swapped s k hk)) = ground s (cutoff (swapped s k hk)) at eq
    simp only [swapPrefix,if_pos h,ground] at eq
    omega

theorem marks_swapped (s k : ℕ) (hk : ground s k = 1) : marks (swapped s k hk) = k := by
  unfold marks
  rw [cutoff_swapped]
  calc
    _ = ∑ i ∈ range k, (1:ℕ) := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      simp only [localMarks,swapped,swapPrefix,if_pos h,ground]
      split <;> split <;> omega
    _ = _ := by simp

def flipEnergy (s k : ℕ) : ℤ :=
  ∑ i ∈ range k, ((i+1:ℕ):ℤ) * ((ground (s+1) i:ℤ) - ground s i)

theorem energy_swapped (s k : ℕ) (hk : ground s k = 1) : energy (swapped s k hk) = flipEnergy s k := by
  simp only [energy,cutoff_swapped,flipEnergy]
  apply sum_congr rfl
  intro i hi
  simp [localEnergy,swapped,swapPrefix,mem_range.mp hi]

theorem flipEnergy_add_two (s k : ℕ) (hk : ground s k=1) :
    flipEnergy s (k+2) = flipEnergy s k + 1 := by
  have h₁ : ground (s+1) k = 0 := by unfold ground at *; omega
  have h₂ : ground s (k+1) = 0 := by unfold ground at *; omega
  have h₃ : ground (s+1) (k+1) = 1 := by unfold ground at *; omega
  unfold flipEnergy
  rw [sum_range_succ,sum_range_succ]
  simp [hk,h₁,h₂,h₃]
  ring

theorem flipEnergy_oddBackground (m : ℕ) : flipEnergy 1 (2*m) = m := by
  induction m with
  | zero => simp [flipEnergy]
  | succ m ih =>
    have h : ground 1 (2*m) = 1 := by unfold ground; omega
    rw [Nat.mul_succ,flipEnergy_add_two _ _ h,ih]
    simp

theorem flipEnergy_evenBackground (m : ℕ) : flipEnergy 0 (2*m+1) = (m:ℤ)+1 := by
  induction m with
  | zero => norm_num [flipEnergy,ground]
  | succ m ih =>
    have h : ground 0 (2*m+1)=1 := by unfold ground; omega
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega,flipEnergy_add_two _ _ h,ih]
    simp

def oddWitness (m : ℕ) : Config 1 := swapped 1 (2*m) (by unfold ground; omega)
def evenWitness (m : ℕ) : Config 0 := swapped 0 (2*m+1) (by unfold ground; omega)

theorem oddWitness_weight (q t : ℝ) (m : ℕ) : literalWeight q t (oddWitness m) = (q*t^4)^m := by
  simp only [literalWeight,oddWitness,energy_swapped,flipEnergy_oddBackground,marks_swapped,zpow_natCast,mul_pow]
  rw [←pow_mul]
  congr 2
  omega

theorem evenWitness_weight (q t : ℝ) (m : ℕ) :
    literalWeight q t (evenWitness m) = (q*t^2)*(q*t^4)^m := by
  simp only [literalWeight,evenWitness,energy_swapped,flipEnergy_evenBackground,marks_swapped,
    show (m:ℤ)+1=((m+1:ℕ):ℤ) by simp,zpow_natCast,mul_pow,pow_succ q]
  rw [←pow_mul,show 2*(2*m+1)=2+4*m by omega,pow_add]
  ring

theorem oddWitness_injective : Function.Injective oddWitness := by
  intro i j e
  have h := congrArg cutoff e
  simp only [oddWitness,cutoff_swapped] at h
  omega

theorem evenWitness_injective : Function.Injective evenWitness := by
  intro i j e
  have h := congrArg cutoff e
  simp only [evenWitness,cutoff_swapped] at h
  omega

theorem literal_odd_diverges {q t : ℝ} (h : 1 ≤ q*t^4) : ¬ Summable (literalWeight (s:=1) q t) := by
  intro hs
  have hh := (hs.comp_injective oddWitness_injective).tendsto_atTop_zero
  have he := hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨m,hm⟩ := he.exists
  change literalWeight q t (oddWitness m) < 1 at hm
  rw [oddWitness_weight] at hm
  exact (one_le_pow₀ h).not_gt hm

theorem literal_even_diverges {q t : ℝ} (hq : 0<q) (ht : 0<t) (h : 1 ≤ q*t^4) :
    ¬ Summable (literalWeight (s:=0) q t) := by
  intro hs
  have hh := (hs.comp_injective evenWitness_injective).tendsto_atTop_zero
  have hp : 0<q*t^2 := by positivity
  have he := hh.eventually (gt_mem_nhds hp)
  obtain ⟨m,hm⟩ := he.exists
  change literalWeight q t (evenWitness m) < q*t^2 at hm
  rw [evenWitness_weight] at hm
  exact (le_mul_of_one_le_right hp.le (one_le_pow₀ h)).not_gt hm

theorem original_odd_even_counterexample :
    ¬ Summable (literalWeight (s:=1) (1/2) 2) ∧
    ¬ Summable (literalWeight (s:=0) (1/2) 2) :=
  ⟨literal_odd_diverges (by norm_num),literal_even_diverges (by norm_num) (by norm_num) (by norm_num)⟩

end MO365121
end
end

section
open Finset
noncomputable section
namespace MO365121.ProductSupport



/-- Only the second factor at site zero can supply one mark without any q-degree. -/
theorem marks_le_degree_add_one (a b : Mode) : marks a b ≤ degree a b + 1 := by
  have ha : (∑ i ∈ a.support, if a i=1 then 1 else 0) ≤ ∑ i ∈ a.support, (i+1)*a i := by
    apply sum_le_sum
    intro i _
    by_cases h : a i=1 <;> simp [h]
  have hb : (∑ i ∈ b.support, if b i=1 then 1 else 0) ≤
      ∑ i ∈ b.support, (i*b i + (if i=0 then 1 else 0)) := by
    apply sum_le_sum
    intro i _
    by_cases hi : i=0
    · subst i
      by_cases h : b 0=1 <;> simp [h]
    · by_cases h : b i=1 <;> simp [h,hi]
      omega
  rw [sum_add_distrib] at hb
  have hzero : (∑ i ∈ b.support, if i=0 then 1 else 0) ≤ 1 := by
    by_cases h : 0 ∈ b.support <;> simp [h]
  unfold degree marks
  omega

/-- Actual monomial choices contributing to a given q,t,z coefficient
of the infinite product. Replacing t by -t only changes its sign. -/
def Fiber (n k : ℕ) (z : ℤ) := ↥(Selections n k z)

theorem vanishes_above_degree (a b : Mode) {i : ℕ} (hi : degree a b < i) :
    a i=0 ∧ b i=0 := by
  unfold degree at hi
  constructor
  · by_contra hn
    have hm := Finsupp.mem_support_iff.mpr hn
    have h := Finset.single_le_sum (f:=fun j => (j+1)*a j) (fun j _ => Nat.zero_le _) hm
    have hs : i+1 ≤ (i+1)*a i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)
    omega
  · by_contra hn
    have hm := Finsupp.mem_support_iff.mpr hn
    have h := Finset.single_le_sum (f:=fun j => j*b j) (fun j _ => Nat.zero_le _) hm
    have hs : i ≤ i*b i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)
    omega

instance (n k : ℕ) (z : ℤ) : Finite (Fiber n k z) := by
  let code (p : Fiber n k z) (i : Fin (n+1)) : Fin 3 × Fin 3 :=
    (⟨p.val.1 i, Nat.lt_succ_of_le (p.property.1.1 i)⟩,
     ⟨p.val.2 i, Nat.lt_succ_of_le (p.property.1.2 i)⟩)
  apply Finite.of_injective code
  intro p q he
  apply Subtype.ext
  apply Prod.ext
  · ext i
    by_cases hi : i < n+1
    · exact congrArg (fun v : Fin 3 × Fin 3 => v.1.val) (congrFun he ⟨i,hi⟩)
    · exact (vanishes_above_degree _ _ (p.property.2.1.trans_lt (by omega : n < i))).1.trans
        (vanishes_above_degree _ _ (q.property.2.1.trans_lt (by omega : n < i))).1.symm
  · ext i
    by_cases hi : i < n+1
    · exact congrArg (fun v : Fin 3 × Fin 3 => v.2.val) (congrFun he ⟨i,hi⟩)
    · exact (vanishes_above_degree _ _ (p.property.2.1.trans_lt (by omega : n < i))).2.trans
        (vanishes_above_degree _ _ (q.property.2.1.trans_lt (by omega : n < i))).2.symm

theorem fiber_empty (n k : ℕ) (z : ℤ) (h : n+1 < k) : IsEmpty (Fiber n k z) := by
  refine ⟨fun p => ?_⟩
  have hd := p.property.2.1
  have hk := p.property.2.2.1
  have hb := marks_le_degree_add_one p.val.1 p.val.2
  omega

theorem census_zero (n k : ℕ) (z : ℤ) (h : n+1 < k) : Nat.card (Fiber n k z) = 0 := by
  let := fiber_empty n k z h
  exact Nat.card_of_isEmpty

theorem encard_zero (n k : ℕ) (z : ℤ) (h : n+1 < k) : (Selections n k z).encard = 0 := by
  rw [Set.encard_eq_zero]
  apply Set.eq_empty_iff_forall_notMem.mpr
  exact fun p hp => (fiber_empty n k z h).false ⟨p,hp⟩

theorem odd_obstruction (z : ℤ) : Nat.card (Fiber 1 5 z) = 0 := census_zero 1 5 z (by decide)

theorem even_obstruction (z : ℤ) : Nat.card (Fiber 2 6 z) = 0 := census_zero 2 6 z (by decide)

end MO365121.ProductSupport
end
end

section
open Classical Set
noncomputable section
namespace MO365121



theorem even_identity_false : ¬ EvenIdentity := by
  intro h
  have hz := h 0 2 6
  rw [ProductSupport.encard_zero _ _ _ (by decide),Set.encard_eq_zero] at hz
  apply Set.Nonempty.ne_empty _ hz
  refine ⟨evenWitness 1, ?_⟩
  change energy (evenWitness 1) + _ = _ ∧ 2*marks (evenWitness 1)=6
  norm_num [evenWitness,energy_swapped,marks_swapped,flipEnergy,ground,Finset.sum_range_succ]

theorem odd_identity_false : ¬ OddIdentity := by
  intro h
  have hz := h (-1) 1 5
  rw [ProductSupport.encard_zero _ _ _ (by decide),Set.encard_eq_zero] at hz
  apply Set.Nonempty.ne_empty _ hz
  refine ⟨oddWitness 1, ?_⟩
  change energy (oddWitness 1) + _ = _ ∧ 2*marks (oddWitness 1)+1=5
  norm_num [oddWitness,energy_swapped,marks_swapped,flipEnergy,ground,Finset.sum_range_succ]

theorem both_formal_identities_refuted : ¬ (EvenIdentity ∨ OddIdentity) :=
  fun h => h.elim even_identity_false odd_identity_false

end MO365121
end
end

section
open Finset Filter Classical
open scoped Topology
noncomputable section
namespace MO365121

def prefixEnergy {s : ℕ} (w : Config s) (N : ℕ) : ℤ := ∑ i ∈ range N, localEnergy s w.val i

def prefixMarks {s : ℕ} (w : Config s) (N : ℕ) : ℕ := ∑ i ∈ range N, localMarks s w.val i

theorem prefixEnergy_eq {s : ℕ} (w : Config s) {N : ℕ} (h : cutoff w ≤ N) :
    prefixEnergy w N = energy w := by
  symm
  apply sum_subset (range_mono h)
  intro i _ hi
  have hg := Nat.find_spec w.property.2 i (show cutoff w ≤ i by simpa using hi)
  simp [localEnergy,hg]

theorem prefixMarks_eq {s : ℕ} (w : Config s) {N : ℕ} (h : cutoff w ≤ N) :
    prefixMarks w N = marks w := by
  symm
  apply sum_subset (range_mono h)
  intro i _ hi
  have hg := Nat.find_spec w.property.2 i (show cutoff w ≤ i by simpa using hi)
  by_cases hg' : ground s i = 0 <;> simp [localMarks,hg,hg']

theorem pair_bound {s : ℕ} (w : Config s) {j : ℕ} (hg : ground s j = 1) :
    (localMarks s w.val j : ℤ) + localMarks s w.val (j+1) ≤
      2*(localEnergy s w.val j + localEnergy s w.val (j+1)) := by
  have hg' : ground s (j+1) = 0 := by unfold ground at *; omega
  have hc := w.property.1 j
  have hsum : 1 ≤ (w.val j:ℤ) + w.val (j+1) := by omega
  have ha : 0 ≤ (((j+1:ℕ):ℤ)) * ((w.val j:ℤ) + w.val (j+1) - 1) :=
    mul_nonneg (by positivity) (by omega)
  simp only [localMarks,localEnergy,hg,hg',one_ne_zero,if_false,if_true,Nat.cast_one,
    Nat.cast_add,Nat.cast_zero,sub_zero] at *
  split <;> split <;> push_cast <;> nlinarith

theorem paired_bound {s : ℕ} (w : Config s) (j : ℕ) (hg : ground s j=1)
    (hh : (prefixMarks w j:ℤ) ≤ 2*prefixEnergy w j) (k : ℕ) :
    (prefixMarks w (j+2*k):ℤ) ≤ 2*prefixEnergy w (j+2*k) := by
  induction k with
  | zero => simpa using hh
  | succ k ih =>
    have hg' : ground s (j+2*k)=1 := by unfold ground at *; omega
    have hb := pair_bound w hg'
    rw [show j+2*(k+1)=(j+2*k)+2 by omega]
    dsimp only [prefixMarks,prefixEnergy] at *
    simp only [sum_range_succ,Nat.cast_add] at *
    omega

/-- The literal activity exponent never exceeds four times the physical energy. -/
theorem marks_le_twice_energy {s : ℕ} (w : Config s) : (marks w:ℤ) ≤ 2*energy w := by
  by_cases h : ground s 0=1
  · have := paired_bound w 0 h (by simp [prefixMarks,prefixEnergy]) (cutoff w)
    rwa [prefixMarks_eq w (by omega),prefixEnergy_eq w (by omega)] at this
  · have hz : ground s 0 = 0 := by unfold ground at *; omega
    have ho : ground s 1 = 1 := by unfold ground at *; omega
    have hinit : (prefixMarks w 1 : ℤ) ≤ 2*prefixEnergy w 1 := by
      simp [prefixMarks,prefixEnergy,localEnergy,localMarks,hz]
      split <;> omega
    have := paired_bound w 1 ho hinit (cutoff w)
    rwa [prefixMarks_eq w (by omega),prefixEnergy_eq w (by omega)] at this

theorem energy_nonneg {s : ℕ} (w : Config s) : 0 ≤ energy w := by
  have := marks_le_twice_energy w
  omega

theorem weight_majorant {s : ℕ} (w : Config s) {q t : ℝ} (hq : 0<q) (ht : 1≤t) :
    literalWeight q t w ≤ (q*t^4)^(energy w).toNat := by
  have he : ((energy w).toNat:ℤ) = energy w := Int.toNat_of_nonneg (energy_nonneg w)
  unfold literalWeight
  rw [← he,zpow_natCast,mul_pow,←pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_right₀ ht
  have := marks_le_twice_energy w
  omega

theorem summable_of_ground_activity {s : ℕ} {q t : ℝ} (hq : 0<q) (ht : 1≤t)
    (hs : Summable (fun w : Config s => (q*t^4)^(energy w).toNat)) :
    Summable (literalWeight (s:=s) q t) := by
  apply Summable.of_nonneg_of_le _ (fun w => weight_majorant w hq ht) hs
  intro w
  unfold literalWeight
  positivity

end MO365121
end
end

section
open Polynomial
namespace MO365121

/-- The first Dickson polynomial in the normalization D_n(a + a⁻¹) = a^n + a⁻ⁿ. -/
noncomputable abbrev numerator (n : ℕ) : ℤ[X] := dickson 1 1 n

private noncomputable abbrev second (n : ℕ) : ℤ[X] := dickson 2 1 n

private theorem step (k n : ℕ) :
    dickson k (1:ℤ) (n+2) = X * dickson k 1 (n+1) - dickson k 1 n := by
  simp only [dickson_add_two,C_1,one_mul]

private theorem second_top (n : ℕ) :
    (second n).coeff n = 1 ∧ ∀ k > n, (second n).coeff k = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    norm_num [second,Polynomial.coeff_one]
    omega
  | one =>
    refine ⟨by simp [second],?_⟩
    intro k hk
    simp [second,coeff_X,show 1≠k by omega]
  | more n hn hn1 =>
    constructor
    · rw [show second (n+2) = X * second (n+1) - second n from step 2 n,
        coeff_sub,coeff_X_mul,hn1.1,hn.2 _ (by omega),sub_zero]
    · intro k hk
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      rw [show second (n+2) = X * second (n+1) - second n from step 2 n,
        coeff_sub,coeff_X_mul,hn1.2 _ (by omega),hn.2 _ (by omega),sub_zero]

/-- A nonzero-parity coefficient of the second Dickson polynomial. -/
private theorem second_coeff (m r : ℕ) :
    (second (m+2*r)).coeff m = (-1:ℤ)^r * (m+r).choose r := by
  induction r generalizing m with
  | zero => simpa using (second_top m).1
  | succ r old =>
    induction m with
    | zero =>
      rw [show 0+2*(r+1)=0+2*r+2 by omega,show second (0+2*r+2) =
        X*second (0+2*r+1) - second (0+2*r) from step 2 _,coeff_sub,coeff_X_mul_zero,old]
      simp [pow_succ]
    | succ m ih =>
      rw [show m+1+2*(r+1)=(m+1+2*r)+2 by omega,show second (m+1+2*r+2) =
        X*second (m+1+2*r+1) - second (m+1+2*r) from step 2 _,coeff_sub,coeff_X_mul,
        show m+1+2*r+1=m+2*(r+1) by omega,ih,old,
        show m+1+(r+1)=(m+(r+1))+1 by omega,Nat.choose_succ_succ]
      have h : m+1+r = m+(r+1) := by omega
      rw [h]
      push_cast
      ring

private theorem first_eq (n : ℕ) : numerator (n+2) = second (n+2) - second n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [numerator,second,dickson]; ring
  | one => norm_num [numerator,second,dickson]; ring
  | more n h h' =>
    rw [show numerator (n+2+2)=X*numerator (n+1+2)-numerator (n+2) from step 1 _,h',h]
    rw [show second (n+2+2)=X*second (n+1+2)-second (n+2) from step 2 _,
      show second (n+2)=X*second (n+1)-second n from step 2 n]
    ring

private theorem numerator_top (m : ℕ) (hm : 0 < m) : (numerator m).coeff m = 1 := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp [numerator]
    | succ m => rw [first_eq,coeff_sub,(second_top _).1,(second_top m).2 _ (by omega),sub_zero]

/-- Unified coefficient formula, with the denominator cleared and the degree written as k+2r. -/
theorem numerator_coeff (k r : ℕ) (hk : 0 < k) :
    (k : ℤ) * (numerator (k+2*r)).coeff k =
      (-1:ℤ)^r * (k+2*r : ℕ) * ((k+r-1).choose (k-1) : ℕ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  cases r with
  | zero => simp [numerator_top _ (by omega)]
  | succ r =>
    rw [show k+1+2*(r+1)=(k+1+2*r)+2 by omega,first_eq,coeff_sub,
      show k+1+2*r+2=k+1+2*(r+1) by omega,second_coeff,second_coeff]
    have hsym : (k+1+(r+1)-1).choose (k+1-1) = (k+r+1).choose (r+1) := by
      simp only [Nat.add_sub_cancel]
      rw [show k+1+(r+1)-1=k+r+1 by omega]
      simpa using (Nat.choose_symm_of_eq_add (n:=k+r+1) (a:=k) (b:=r+1) (by omega))
    rw [hsym,show k+1+(r+1)=(k+r+1)+1 by omega,Nat.choose_succ_succ,
      show k+1+r=k+r+1 by omega]
    have h := Nat.choose_succ_right_eq (k+r+1) r
    rw [show k+r+1-r=k+1 by omega] at h
    have h' : (((k+r+1).choose (r+1) : ℕ) : ℤ) * (r+1) =
        (((k+r+1).choose r : ℕ) : ℤ) * (k+1) := by exact_mod_cast h
    push_cast
    rw [pow_succ]
    linear_combination (2*(-1:ℤ)^r)*h'

theorem numerator_constant (n : ℕ) :
    (numerator (2*n)).coeff 0 = 2*(-1:ℤ)^n := by
  induction n with
  | zero => norm_num [numerator]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,
      show numerator (2*n+2)=X*numerator (2*n+1)-numerator (2*n) from step 1 _,
      coeff_sub,coeff_X_mul_zero,ih,pow_succ]
    ring

theorem numerator_vanish (n k : ℕ) (h : n < k ∨ n%2 ≠ k%2) : (numerator n).coeff k = 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    have hk : k≠0 := by omega
    have hzero : numerator 0 = Polynomial.C (2:ℤ) := by norm_num [numerator]
    rw [hzero,coeff_C,if_neg hk]
  | one =>
    have hk : k≠1 := by omega
    simp [numerator,coeff_X,Ne.symm hk]
  | more n hn hn1 =>
    rw [show numerator (n+2)=X*numerator (n+1)-numerator n from step 1 _,coeff_sub]
    cases k with
    | zero => rw [coeff_X_mul_zero,hn 0 (by omega),sub_zero]
    | succ k => rw [coeff_X_mul,hn1 k (by omega),hn (k+1) (by omega),sub_zero]

theorem bfj_even_coeff (n i : ℕ) (hi : 0 < i) (hin : i≤n) :
    (i:ℤ)*(numerator (2*n)).coeff (2*i) =
      (-1:ℤ)^(n-i)*n*((n+i-1).choose (2*i-1) : ℕ) := by
  have h := numerator_coeff (2*i) (n-i) (by omega)
  rw [show 2*i+2*(n-i)=2*n by omega,show 2*i+(n-i)-1=n+i-1 by omega] at h
  push_cast at h
  linarith only [h]

theorem bfj_odd_coeff (n i : ℕ) (hin : i≤n) :
    (2*i+1:ℕ)*(numerator (2*n+1)).coeff (2*i+1) =
      (-1:ℤ)^(n-i)*(2*n+1:ℕ)*((n+i).choose (2*i) : ℕ) := by
  have h := numerator_coeff (2*i+1) (n-i) (by omega)
  simpa only [show 2*i+1+2*(n-i)=2*n+1 by omega,
    show 2*i+1+(n-i)-1=n+i by omega,Nat.add_sub_cancel] using h


theorem numerator_eval {R : Type*} [CommRing R] (x y : R) (h : x*y=1) (m : ℕ) :
    ((numerator m).map (Int.castRingHom R)).eval (x+y) = x^m+y^m := by
  rw [numerator,Polynomial.map_dickson,map_one]
  exact dickson_one_one_eval_add_inv _ _ h _

end MO365121
end

section
namespace MO365121.Transfer

structure Weights where
  C : ℝ
  A : ℝ
  V : ℝ

/- Each pair records the occupation of the ground-one site and then the ground-zero site. -/
abbrev Pair := Bool × Bool

def permitted (prev : Bool) (x : Pair) : Prop :=
  (prev = true ∨ x.1 = true) ∧ (x.1 = true ∨ x.2 = true)

instance (prev : Bool) (x : Pair) : Decidable (permitted prev x) := by
  unfold permitted
  infer_instance

def freeWeight (a : Weights) (x : Pair) : ℝ :=
  if x.1 then (if x.2 then a.C*a.A else a.C) else a.V

def cell (a : Weights) (prev : Bool) (x : Pair) : ℝ :=
  if permitted prev x then freeWeight a x else 0

def History : ℕ → Type
  | 0 => Bool
  | n+1 => History n × Pair

instance histories : (n : ℕ) → Fintype (History n)
  | 0 => (inferInstance : Fintype Bool)
  | n+1 => @instFintypeProd _ _ (histories n) inferInstance

def last : (n : ℕ) → History n → Bool
  | 0, h => h
  | _+1, h => h.2.2

def legal : (n : ℕ) → History n → Prop
  | 0, _ => True
  | n+1, h => legal n h.1 ∧ permitted (last n h.1) h.2

def weight (initial : Bool → ℝ) (a : ℕ → Weights) : (n : ℕ) → History n → ℝ
  | 0, h => initial h
  | n+1, h => weight initial a n h.1 * cell (a n) (last n h.1) h.2

def unconstrained (initial : Bool → ℝ) (a : ℕ → Weights) : (n : ℕ) → History n → ℝ
  | 0,h => initial h
  | n+1,h => unconstrained initial a n h.1 * freeWeight (a n) h.2

theorem weight_legal (initial : Bool → ℝ) (a : ℕ → Weights) (n : ℕ) (h : History n) :
    (legal n h → weight initial a n h = unconstrained initial a n h) ∧
    (¬legal n h → weight initial a n h = 0) := by
  induction n with
  | zero => simp [legal, weight, unconstrained]
  | succ n ih =>
    obtain ⟨p,x⟩ := h
    by_cases hp : legal n p <;> by_cases hx : permitted (last n p) x <;>
      simp_all [legal, weight, unconstrained, cell]

noncomputable def total (initial : Bool → ℝ) (a : ℕ → Weights) (n : ℕ) : ℝ :=
  ∑ h : History n, weight initial a n h

noncomputable def positive (initial : Bool → ℝ) (a : ℕ → Weights) (n : ℕ) : ℝ :=
  ∑ h : History n, if last n h then weight initial a n h else 0

private theorem cell_total (a : Weights) (b : Bool) :
    (∑ x : Pair, cell a b x) = a.C*(1+a.A)+(if b then a.V else 0) := by
  cases b <;> simp [Fintype.sum_prod_type, cell, permitted, freeWeight] <;> ring

private theorem cell_positive (a : Weights) (b : Bool) :
    (∑ x : Pair, if x.2 then cell a b x else 0) = a.C*a.A+(if b then a.V else 0) := by
  cases b <;> simp [Fintype.sum_prod_type, cell, permitted, freeWeight]

private theorem weighted_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) (b : ι → Bool) (c v : ℝ) :
    (∑ i, f i*(c+(if b i then v else 0))) =
      c*(∑ i, f i)+v*(∑ i, if b i then f i else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases b i <;> simp <;> ring

theorem transfer_count (initial : Bool → ℝ) (a : ℕ → Weights) (n : ℕ) :
    total initial a (n+1) =
      (a n).C*(1+(a n).A)*total initial a n+(a n).V*positive initial a n ∧
    positive initial a (n+1) =
      (a n).C*(a n).A*total initial a n+(a n).V*positive initial a n := by
  constructor
  · change (∑ h : History n × Pair,
      weight initial a n h.1*cell (a n) (last n h.1) h.2) = _
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, cell_total]
    exact weighted_sum _ _ _ _
  · change (∑ h : History n × Pair,
      if h.2.2 then weight initial a n h.1*cell (a n) (last n h.1) h.2 else 0) = _
    rw [Fintype.sum_prod_type]
    have h (b : Bool) (u v : ℝ) : (if b then u*v else 0) = u*(if b then v else 0) := by
      cases b <;> simp
    simp_rw [h, ← Finset.mul_sum, cell_positive]
    exact weighted_sum _ _ _ _

def gain (a : Weights) (w : ℝ) : ℝ := a.C*(1+a.A)+a.V*w
noncomputable def step (a : Weights) (w : ℝ) : ℝ := (a.C*a.A+a.V*w)/gain a w

noncomputable def fraction (w0 : ℝ) (a : ℕ → Weights) : ℕ → ℝ
  | 0 => w0
  | n+1 => step (a n) (fraction w0 a n)

theorem gain_pos {a : Weights} {w : ℝ} (hc : 0 < a.C) (ha : 0 ≤ a.A)
    (hv : 0 ≤ a.V) (hw : 0 ≤ w) : 0 < gain a w := by
  unfold gain
  positivity

theorem positive_scalar_product (initial : Bool → ℝ) (a : ℕ → Weights)
    (hinit : ∀ b, 0 ≤ initial b) (hz : 0 < initial true + initial false)
    (ha : ∀ n, 0 < (a n).C ∧ 0 ≤ (a n).A ∧ 0 ≤ (a n).V) :
    let z := initial true + initial false
    let w := fraction (initial true/z) a
    ∀ n, total initial a n = z*∏ i ∈ Finset.range n, gain (a i) (w i) ∧
      positive initial a n = total initial a n * w n ∧
      0 ≤ w n ∧ w n ≤ 1 ∧ 0 < gain (a n) (w n) := by
  dsimp only
  let z := initial true + initial false
  let w := fraction (initial true/z) a
  intro n
  change total initial a n = z*∏ i ∈ Finset.range n, gain (a i) (w i) ∧
      positive initial a n = total initial a n*w n ∧ 0 ≤ w n ∧ w n ≤ 1 ∧ 0 < gain (a n) (w n)
  induction n with
  | zero =>
    change _ = _ ∧ _ = _*(initial true/z) ∧ 0 ≤ initial true/z ∧ initial true/z ≤ 1 ∧ _
    have h₀ : total initial a 0 = z := by
      change (∑ b : Bool, initial b) = _
      simp [z]
    have h₁ : positive initial a 0 = initial true := by
      change (∑ b : Bool, if b then initial b else 0) = _
      simp
    have hw : 0 ≤ initial true/z := div_nonneg (hinit true) hz.le
    refine ⟨by simp [h₀], ?_, hw, ?_, gain_pos (ha 0).1 (ha 0).2.1 (ha 0).2.2 hw⟩
    · rw [h₀,h₁]
      field_simp [show z ≠ 0 from hz.ne']
    · exact (div_le_one hz).mpr (by linarith [hinit false])
  | succ n ih =>
    obtain ⟨hZ,hP,h0,_h1,hg⟩ := ih
    obtain ⟨hC,hA,hV⟩ := ha n
    have hc := transfer_count initial a n
    have hz' : total initial a (n+1) = total initial a n*gain (a n) (w n) := by
      rw [hc.1,hP]
      unfold gain
      ring
    have he : w (n+1) = ((a n).C*(a n).A+(a n).V*w n)/gain (a n) (w n) := rfl
    have hw : 0 ≤ w (n+1) := by rw [he]; positivity
    refine ⟨?_,?_,hw,?_,gain_pos (ha _).1 (ha _).2.1 (ha _).2.2 hw⟩
    · rw [hz',hZ,Finset.prod_range_succ]
      ring
    · rw [hc.2,hP,hz',he]
      field_simp [hg.ne']
    · rw [he, div_le_one hg]
      unfold gain
      nlinarith

def pairStart (odd : Bool) (k : ℕ) : ℕ := if odd then 2*k+1 else 2*k+2

noncomputable def literalWeights (q t : ℝ) (odd : Bool) (k : ℕ) : Weights :=
  let r := pairStart odd k
  ⟨1/(1-q^r), t^2*q^(r+1)/(1-q^(r+1)), t^4*q/(1-q^(r+1))⟩

noncomputable def literalInitial (q t : ℝ) (odd occupied : Bool) : ℝ :=
  if odd then (if occupied then 1 else 0)
  else (if occupied then t^2*q/(1-q) else 1)

theorem literal_positive_product {q t : ℝ} (hq : 0 < q) (h₁ : q < 1) (odd : Bool) :
    let b := literalInitial q t odd
    let a := literalWeights q t odd
    let z := b true + b false
    let w := fraction (b true/z) a
    ∀ n, total b a n = z*∏ i ∈ Finset.range n, gain (a i) (w i) ∧
      positive b a n = total b a n*w n ∧ 0 ≤ w n ∧ w n ≤ 1 ∧
      0 < gain (a n) (w n) := by
  apply positive_scalar_product
  · intro x
    have hs : 0 < 1-q := sub_pos.mpr h₁
    cases odd <;> cases x <;> simp [literalInitial]
    positivity
  · have he : 0 ≤ t^2*q/(1-q) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hq.le) (sub_nonneg.mpr h₁.le)
    cases odd <;> simp [literalInitial]
    linarith
  · intro k
    have hr : 0 < pairStart odd k := by cases odd <;> simp [pairStart]
    have hpow (i : ℕ) (hi : 0 < i) : 0 < 1-q^i :=
      sub_pos.mpr (pow_lt_one₀ hq.le h₁ (Nat.ne_of_gt hi))
    have hr₁ := hpow (pairStart odd k) hr
    have hr₂ := hpow (pairStart odd k+1) (by omega)
    simp only [literalWeights]
    exact ⟨by positivity, by positivity, by positivity⟩

end MO365121.Transfer
end

section
open Filter
open scoped Topology
namespace MO365121.Transfer

private theorem weight_bounds {q t : ℝ} (h0 : 0 < q) (h1 : q < 1) (odd : Bool) (k : ℕ) :
    let B := 1/(1-q)
    let a := literalWeights q t odd k
    a.C ≤ 1+B*q^k ∧ a.C*a.A ≤ t^2*B^2*q^k ∧
      a.V ≤ q*t^4+(q*t^4)*B*q^k := by
  let r := pairStart odd k
  have hr : 1 ≤ r ∧ k ≤ r := by cases odd <;> simp [r,pairStart] <;> omega
  let B := 1/(1-q)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have base (i : ℕ) (hi : 1 ≤ i) :
      0 < 1-q^i ∧ 1/(1-q^i) ≤ B := by
    have hp : q^i ≤ q := by simpa using pow_le_pow_of_le_one h0.le h1.le hi
    have hh : 0 < 1-q^i := by linarith
    refine ⟨hh,?_⟩
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hqk (i : ℕ) (hi : k ≤ i) : q^i ≤ q^k := pow_le_pow_of_le_one h0.le h1.le hi
  have sharpen (i : ℕ) (hi : 1 ≤ i) (hk : k ≤ i) : 1/(1-q^i) ≤ 1+B*q^k := by
    have h := base i hi
    have he : 1/(1-q^i) = 1+(1/(1-q^i))*q^i := by field_simp [h.1.ne']; ring
    rw [he]
    linarith only [mul_le_mul h.2 (hqk i hk) (by positivity : 0 ≤ q^i) hB]
  change 1/(1-q^r) ≤ 1+B*q^k ∧
      1/(1-q^r)*(t^2*q^(r+1)/(1-q^(r+1))) ≤ t^2*B^2*q^k ∧
      t^4*q/(1-q^(r+1)) ≤ q*t^4+(q*t^4)*B*q^k
  refine ⟨sharpen r hr.1 hr.2,?_,?_⟩
  · have ha := mul_le_mul (base r hr.1).2 (base (r+1) (by omega)).2
      (one_div_nonneg.mpr (base (r+1) (by omega)).1.le) hB
    have hb := mul_le_mul ha (hqk (r+1) (by omega)) (by positivity) (mul_nonneg hB hB)
    have hc := mul_le_mul_of_nonneg_left hb (sq_nonneg t)
    simp only [div_eq_mul_inv, one_mul] at hc ⊢
    linear_combination hc
  · have hh := mul_le_mul_of_nonneg_left (sharpen (r+1) (by omega) (by omega))
      (show 0 ≤ q*t^4 by positivity)
    simp only [div_eq_mul_inv, one_mul] at hh ⊢
    linear_combination hh

private theorem geometric_growth_bound {q K : ℝ} (hq : 0 < q) (h1 : q < 1)
    (hK : 0 ≤ K) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hstep : ∀ n, f (n+1) ≤ (1+K*q^n)*f n) :
    ∀ n, f n ≤ Real.exp (K/(1-q))*f 0 := by
  have hh (n : ℕ) : f n ≤ Real.exp (K*∑ i ∈ Finset.range n, q^i)*f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (hstep n).trans ?_
      calc
        _ ≤ Real.exp (K*q^n)*(Real.exp (K*∑ i ∈ Finset.range n,q^i)*f 0) := by
          apply mul_le_mul _ ih (hf n) (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (K*q^n)]
        _ = _ := by rw [Finset.sum_range_succ, mul_add, Real.exp_add]; ring
  intro n
  refine (hh n).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hf 0))
  have hs := (summable_geometric_of_lt_one hq.le h1).sum_le_tsum (Finset.range n)
    (fun i _ => pow_nonneg hq.le i)
  rw [tsum_geometric_of_lt_one hq.le h1] at hs
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hs hK

theorem literal_totals_bounded {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (_ht : 1 ≤ t)
    (hqt : q*t^4 < 1) (odd : Bool) :
    ∃ K : ℝ, ∀ n, total (literalInitial q t odd) (literalWeights q t odd) n ≤ K := by
  let a := literalWeights q t odd
  let b := literalInitial q t odd
  let Z := total b a
  let P := positive b a
  let v := q*t^4
  let B := 1/(1-q)
  let c := v/(1-v)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv1 : 0 < 1-v := sub_pos.mpr hqt
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hc : 0 ≤ c := div_nonneg hv hv1.le
  have hcv : (1+c)*v=c := by dsimp [c]; field_simp [hv1.ne']; ring
  let K := B+(1+c)*(t^2*B^2)+(1+c)*(v*B)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb : 0 ≤ b true+b false := by
    have hh : 0 ≤ t^2*q/(1-q) := div_nonneg (by positivity) (sub_nonneg.mpr hq1.le)
    cases odd <;> simp [b,literalInitial]
    linarith
  have hpositive (n : ℕ) : 0 ≤ Z n ∧ 0 ≤ P n ∧ P n ≤ Z n := by
    have h := literal_positive_product (t:=t) hq hq1 odd n
    change Z n = _ ∧ P n = Z n*_ ∧ _ at h
    have hZ : 0 ≤ Z n := by
      rw [h.1]
      exact mul_nonneg hb (Finset.prod_nonneg fun i _ =>
        (literal_positive_product (t:=t) hq hq1 odd i).2.2.2.2.le)
    refine ⟨hZ,?_,?_⟩
    · rw [h.2.1]; exact mul_nonneg hZ h.2.2.1
    · rw [h.2.1]; exact mul_le_of_le_one_right hZ h.2.2.2.1
  let W := fun n => Z n + c*P n
  have hW (n : ℕ) : 0 ≤ W n := add_nonneg (hpositive n).1 (mul_nonneg hc (hpositive n).2.1)
  have hZW (n : ℕ) : Z n ≤ W n := by dsimp [W]; linarith [mul_nonneg hc (hpositive n).2.1]
  have hPW (n : ℕ) : P n ≤ W n := (hpositive n).2.2.trans (hZW n)
  have hs (n : ℕ) : W (n+1) ≤ (1+K*q^n)*W n := by
    have H := transfer_count b a n
    have hbnd := weight_bounds (t:=t) hq hq1 odd n
    change (a n).C ≤ 1+B*q^n ∧ (a n).C*(a n).A ≤ t^2*B^2*q^n ∧
      (a n).V ≤ v+v*B*q^n at hbnd
    have h1 := mul_le_mul_of_nonneg_right hbnd.1 (hpositive n).1
    have h2 := mul_le_mul_of_nonneg_right hbnd.2.1 (mul_nonneg (show 0 ≤ 1+c by positivity) (hpositive n).1)
    have h3 := mul_le_mul_of_nonneg_right hbnd.2.2 (mul_nonneg (show 0 ≤ 1+c by positivity) (hpositive n).2.1)
    have h4 := mul_le_mul_of_nonneg_left (hZW n) (show 0 ≤ B*q^n by positivity)
    have h5 := mul_le_mul_of_nonneg_left (hZW n) (show 0 ≤ (1+c)*(t^2*B^2)*q^n by positivity)
    have h6 := mul_le_mul_of_nonneg_left (hPW n) (show 0 ≤ (1+c)*(v*B)*q^n by positivity)
    have H₁ : Z (n+1) = (a n).C*(1+(a n).A)*Z n + (a n).V*P n := H.1
    have H₂ : P (n+1) = (a n).C*(a n).A*Z n + (a n).V*P n := H.2
    have hbase : W (n+1) ≤ W n + K*q^n*W n := by
      change Z (n+1)+c*P (n+1) ≤ Z n+c*P n+K*q^n*W n
      rw [H₁,H₂]
      dsimp only [K]
      nlinarith only [h1,h2,h3,h4,h5,h6,congrArg (fun x : ℝ => x*P n) hcv]
    linarith only [hbase]
  exact ⟨_, fun n => (hZW n).trans (geometric_growth_bound hq hq1 hK W hW hs n)⟩

theorem literal_total_monotone {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (odd : Bool) :
    Monotone (total (literalInitial q t odd) (literalWeights q t odd)) := by
  let a := literalWeights q t odd
  let b := literalInitial q t odd
  let z := b true + b false
  let w := fraction (b true/z) a
  have hz : 0 ≤ z := by
    have hh : 0 ≤ t^2*q/(1-q) := div_nonneg (by positivity) (sub_nonneg.mpr hq1.le)
    cases odd <;> simp [z,b,literalInitial]
    linarith
  have hs (n : ℕ) : total b a n = z*∏ i ∈ Finset.range n, gain (a i) (w i) :=
    (literal_positive_product (t:=t) hq hq1 odd n).1
  have hp (n : ℕ) : 0 ≤ w n :=
    (literal_positive_product (t:=t) hq hq1 odd n).2.2.1
  have hg (k : ℕ) : 1 ≤ gain (a k) (w k) := by
    let r := pairStart odd k
    have hr : 0 < r := by cases odd <;> simp [r,pairStart]
    have hd (i : ℕ) (hi : 0 < i) : 0 < 1-q^i :=
      sub_pos.mpr (pow_lt_one₀ hq.le hq1 hi.ne')
    have hc : 1 ≤ 1/(1-q^r) :=
      (le_div_iff₀ (hd r hr)).mpr (by linarith [pow_nonneg hq.le r])
    have hd' := hd (r+1) (by omega)
    change 1 ≤ (1/(1-q^r))*(1+t^2*q^(r+1)/(1-q^(r+1))) + t^4*q/(1-q^(r+1))*w k
    have ha : 1 ≤ 1+t^2*q^(r+1)/(1-q^(r+1)) := by
      linarith [show 0 ≤ t^2*q^(r+1)/(1-q^(r+1)) by positivity]
    have hh := mul_le_mul hc ha zero_le_one (zero_le_one.trans hc)
    have hw := hp k
    linarith [show 0 ≤ t^4*q/(1-q^(r+1))*w k by positivity]
  apply monotone_nat_of_le_succ
  intro n
  change total b a n ≤ total b a (n+1)
  rw [hs n,hs (n+1),Finset.prod_range_succ,← mul_assoc]
  exact le_mul_of_one_le_right (mul_nonneg hz (Finset.prod_nonneg fun i _ =>
    zero_le_one.trans (hg i))) (hg n)

theorem literal_total_converges {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (ht : 1 ≤ t)
    (hqt : q*t^4 < 1) (odd : Bool) :
    let Z := total (literalInitial q t odd) (literalWeights q t odd)
    Tendsto Z atTop (𝓝 (⨆ n, Z n)) := by
  obtain ⟨K,hK⟩ := literal_totals_bounded hq hq1 ht hqt odd
  exact tendsto_atTop_ciSup (literal_total_monotone hq hq1 odd)
    ⟨K,fun _ ⟨n,hn⟩ => hn ▸ hK n⟩

end MO365121.Transfer
end

section
namespace MO365121

theorem finiteEuler_exp {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (L K : ℕ) :
    (∑ x : Fin L → Fin (K+1), q^(∑ i : Fin L, (i.val+1)*(x i).val)) ≤
      Real.exp (q/(1-q)^2) := by
  have hqsum {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
      (∑ i : Fin N, x^i.val) ≤ (1-x)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun i => x^i)]
    have hs := (summable_geometric_of_lt_one hx hx1).sum_le_tsum (Finset.range N)
      (fun i _ => pow_nonneg hx i)
    rwa [tsum_geometric_of_lt_one hx hx1] at hs
  let factor (i : Fin L) (j : Fin (K+1)) := (q^(i.val+1))^j.val
  have hf (i : Fin L) : (∑ j, factor i j) ≤ 1+q^(i.val+1)/(1-q) := by
    let x := q^(i.val+1)
    have hx : 0 ≤ x := pow_nonneg hq.le _
    have hle : x ≤ q := by
      simpa [x] using pow_le_pow_of_le_one hq.le hq1.le (Nat.succ_le_succ (Nat.zero_le i.val))
    have hx1 : x < 1 := hle.trans_lt hq1
    have hd : 0 < 1-x := sub_pos.mpr hx1
    have hdq : 0 < 1-q := sub_pos.mpr hq1
    have he : (1-x)⁻¹ = 1+x/(1-x) := by field_simp [hd.ne']; ring
    apply (hqsum hx hx1 (K+1)).trans
    rw [he]
    change 1+x/(1-x) ≤ 1+x/(1-q)
    linarith only [div_le_div_of_nonneg_left hx hdq (show 1-q≤1-x by linarith)]
  have hprod :
      (∑ x : Fin L → Fin (K+1), q^(∑ i : Fin L, (i.val+1)*(x i).val)) =
        ∏ i, ∑ j, factor i j := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [factor, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  have hd : 0 < 1-q := sub_pos.mpr hq1
  calc
    _ = _ := hprod
    _ ≤ ∏ i : Fin L, (1+q^(i.val+1)/(1-q)) := by
      apply Finset.prod_le_prod _ (fun i _ => hf i)
      intro i _
      apply Finset.sum_nonneg
      intro j _
      dsimp [factor]
      positivity
    _ ≤ Real.exp (∑ i : Fin L,q^(i.val+1)/(1-q)) :=
      Real.prod_one_add_le_exp_sum _ (fun i => by positivity)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hs := mul_le_mul_of_nonneg_left (hqsum hq.le hq1 L) (div_nonneg hq.le hd.le)
      calc
        _ = q/(1-q) * (∑ i : Fin L, q^i.val) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_succ]
          ring
        _ ≤ _ := hs
        _ = _ := by field_simp

theorem finiteEuler_bound {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    ∃ B : ℝ, 0≤B ∧ ∀ L K : ℕ,
      (∑ x : Fin L → Fin (K+1), q^(∑ i : Fin L, (i.val+1)*(x i).val)) ≤ B :=
  ⟨_,(Real.exp_pos _).le,finiteEuler_exp hq hq1⟩

end MO365121
end

section
open Finset Classical
noncomputable section
namespace MO365121.ConfigCode
open Transfer

def phase (odd : Bool) : ℕ := if odd then 1 else 0
def length (odd : Bool) (n : ℕ) : ℕ := if odd then 2*n else 2*n+1
def bit (u : ℕ) : Bool := decide (0<u)
def extra (w : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, (i+1)*(w i-1)

theorem length_next (odd : Bool) (n : ℕ) : length odd (n+1)=length odd n+2 := by
  cases odd <;> simp [length] <;> omega

theorem physical_start (odd : Bool) (n : ℕ) : pairStart odd n=length odd n+1 := by
  cases odd <;> simp [pairStart,length]

theorem ground_pair (odd : Bool) (n : ℕ) :
    ground (phase odd) (length odd n)=1 ∧ ground (phase odd) (length odd n+1)=0 := by
  cases odd <;> simp [phase,ground,length] <;> omega

def history (odd : Bool) (w : ℕ→ℕ) : (n : ℕ) → History n
  | 0 => if odd then true else bit (w 0)
  | n+1 => (history odd w n,(bit (w (length odd n)),bit (w (length odd n+1))))

theorem history_allowed (odd : Bool) (w : Config (phase odd)) (n : ℕ) :
    permitted (last n (history odd w.val n))
      (bit (w.val (length odd n)),bit (w.val (length odd n+1))) := by
  have hb (i : ℕ) : bit (w.val i)=true ∨ bit (w.val (i+1))=true := by
    simpa [bit] using w.property.1 i
  refine ⟨?_,hb _⟩
  cases n with
  | zero => cases odd <;> simp [last,history,length,bit]
            exact w.property.1 0
  | succ k =>
    change bit (w.val (length odd k+1))=true ∨ bit (w.val (length odd (k+1)))=true
    rw [length_next]
    exact hb _

theorem history_bits {odd : Bool} {x y : ℕ→ℕ} {n : ℕ}
    (he : history odd x n = history odd y n) :
    ∀ i < length odd n, bit (x i)=bit (y i) := by
  induction n with
  | zero =>
    cases odd
    · intro i hi
      have : i=0 := by simpa [length] using hi
      simpa [History,history,this] using he
    · simp [length]
  | succ n ih =>
    obtain ⟨hp,hl,hr⟩ := (Prod.mk.inj he).imp_right Prod.mk.inj
    intro i hi
    rw [length_next] at hi
    by_cases h : i<length odd n
    · exact ih hp i h
    rcases (show i=length odd n ∨ i=length odd n+1 by omega) with rfl|rfl
    · exact hl
    · exact hr

def pairE (r : ℕ) (p : Pair) : ℕ := if p.1 then (if p.2 then r+1 else 0) else 1
def pairM (p : Pair) : ℕ := if p.1 then (if p.2 then 1 else 0) else 2
def initCost (odd b : Bool) : ℕ := if odd then 0 else if b then 1 else 0

def histE (odd : Bool) : (n : ℕ) → History n → ℕ
  | 0,h => initCost odd h
  | n+1,h => histE odd n h.1 + pairE (pairStart odd n) h.2
def histM (odd : Bool) : (n : ℕ) → History n → ℕ
  | 0,h => initCost odd h
  | n+1,h => histM odd n h.1 + pairM h.2

theorem pair_cost (r u v : ℕ) (huv : 0<u ∨ 0<v) :
    (r:ℤ)*((u:ℤ)-1)+((r:ℤ)+1)*v =
      (pairE r (bit u,bit v):ℤ)+(r:ℤ)*(u-1:ℕ)+((r:ℤ)+1)*(v-1:ℕ) ∧
    ((if u=0 then 1 else 0)+(if 0<v then 1 else 0):ℕ)=pairM (bit u,bit v) := by
  cases u <;> cases v <;> simp_all [bit,pairE,pairM] <;> ring

theorem history_cost (odd : Bool) (w : Config (phase odd)) (n : ℕ) :
    prefixEnergy w (length odd n) = (histE odd n (history odd w.val n):ℤ) + extra w.val (length odd n) ∧
    prefixMarks w (length odd n) = histM odd n (history odd w.val n) := by
  induction n with
  | zero =>
    cases odd with
    | true => simp [prefixEnergy,prefixMarks,length,extra,histE,histM,initCost]
    | false =>
      cases h : w.val 0 <;> simp [prefixEnergy,prefixMarks,localEnergy,localMarks,length,extra,
        histE,histM,initCost,history,ground,phase,h,bit]
      omega
  | succ n ih =>
    obtain ⟨hg,hg'⟩ := ground_pair odd n
    have hc := pair_cost (length odd n+1) _ _ (w.property.1 (length odd n))
    rw [length_next]
    simp only [prefixEnergy,prefixMarks,extra,sum_range_succ,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one,localEnergy,localMarks,hg,hg',Nat.cast_zero,sub_zero,one_ne_zero,
      if_false,if_true,history,histE,histM,physical_start] at *
    constructor <;> omega

end MO365121.ConfigCode
end
end

section
open Finset Classical
noncomputable section
namespace MO365121.ConfigCode
open Transfer

theorem div_lower {q a : ℝ} (hq : 0<q) (h1 : q<1) (ha : 0≤a) {m : ℕ} (hm : 0 < m) :
    a ≤ a/(1-q^m) := by
  apply (le_div_iff₀ (sub_pos.mpr (pow_lt_one₀ hq.le h1 (by omega)))).mpr
  nlinarith only [mul_nonneg ha (pow_nonneg hq.le m)]

theorem pair_compare {q t : ℝ} (hq : 0<q) (h1 : q<1) (odd : Bool) (n : ℕ)
    (prev : Bool) (p : Pair) (hp : permitted prev p) :
    q^(pairE (pairStart odd n) p) * t^(2*pairM p) ≤
      cell (literalWeights q t odd n) prev p := by
  let r := pairStart odd n
  have hr : 0<r := by cases odd <;> simp [r,pairStart]
  have hc := div_lower hq h1 (show (0:ℝ)≤1 by norm_num) hr
  have ha := div_lower hq h1 (show 0≤t^2*q^(r+1) by positivity) (by omega : 0<r+1)
  have hv := div_lower hq h1 (show 0≤t^4*q by positivity) (by omega : 0<r+1)
  have hca := mul_le_mul hc ha (by positivity : 0≤t^2*q^(r+1)) (by linarith)
  rw [cell,if_pos hp]
  obtain ⟨u,v⟩ := p
  cases u <;> cases v <;> simp_all [permitted,pairE,pairM,freeWeight,literalWeights,r,mul_comm]

theorem history_compare {q t : ℝ} (hq : 0<q) (h1 : q<1) (ht : 0≤t)
    (odd : Bool) (w : Config (phase odd)) (n : ℕ) :
    q^(histE odd n (history odd w.val n))*t^(2*histM odd n (history odd w.val n)) ≤
      weight (literalInitial q t odd) (literalWeights q t odd) n (history odd w.val n) := by
  induction n with
  | zero =>
    cases odd with
    | true => simp [history,histE,histM,initCost,literalInitial,weight]
    | false =>
      cases h : bit (w.val 0) <;> simp [history,histE,histM,initCost,literalInitial,weight,h]
      simpa [mul_comm] using div_lower hq h1 (show 0≤t^2*q by positivity) (m:=1) (by decide)
  | succ n ih =>
    let h := history odd w.val n
    let p := (bit (w.val (length odd n)),bit (w.val (length odd n+1)))
    have hb := pair_compare (t:=t) hq h1 odd n (last n h) p (history_allowed odd w n)
    have hi0 : 0 ≤ q ^ histE odd n h * t ^ (2*histM odd n h) := by positivity
    have hh := mul_le_mul ih hb (by positivity) (le_trans hi0 ih)
    change q^(histE odd n h+pairE (pairStart odd n) p)*t^(2*(histM odd n h+pairM p)) ≤ _
    rw [pow_add,Nat.mul_add,pow_add]
    calc
      _ = (q^histE odd n h*t^(2*histM odd n h)) * (q^pairE (pairStart odd n) p*t^(2*pairM p)) := by ring
      _ ≤ _ := hh

theorem weight_le_encoding {q t : ℝ} (hq : 0<q) (h1 : q<1) (ht : 0≤t)
    (odd : Bool) (w : Config (phase odd)) (n : ℕ) (hc : cutoff w ≤ length odd n) :
    literalWeight q t w ≤
      weight (literalInitial q t odd) (literalWeights q t odd) n (history odd w.val n) *
        q^(extra w.val (length odd n)) := by
  obtain ⟨he,hm⟩ := history_cost odd w n
  rw [prefixEnergy_eq w hc] at he
  rw [prefixMarks_eq w hc] at hm
  rw [literalWeight,he,hm,zpow_add₀ hq.ne',zpow_natCast,zpow_natCast]
  calc
    _ = (q ^ histE odd n (history odd w.val n) * t ^ (2*histM odd n (history odd w.val n))) *
          q ^ extra w.val (length odd n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (history_compare hq h1 ht odd w n) (by positivity)

end MO365121.ConfigCode
end
end

section
namespace MO365121

open Transfer ConfigCode

private theorem literalHistory_nonneg {q t : ℝ} (hq : 0<q) (hq1 : q<1)
    (odd : Bool) (n : ℕ) (h : History n) :
    0 ≤ weight (literalInitial q t odd) (literalWeights q t odd) n h := by
  induction n with
  | zero =>
    change 0 ≤ literalInitial q t odd h
    have hd := sub_pos.mpr hq1
    cases odd <;> cases h <;> simp [literalInitial]
    positivity
  | succ n ih =>
    obtain ⟨old, u, v⟩ := h
    apply mul_nonneg (ih old)
    have hr : 0 < pairStart odd n := by cases odd <;> simp [pairStart]
    have hd (i : ℕ) (hi : 0 < i) : 0 < 1-q^i :=
      sub_pos.mpr (pow_lt_one₀ hq.le hq1 hi.ne')
    have hd₁ := hd _ hr
    have hd₂ := hd (pairStart odd n+1) (by omega)
    have hw : 0 ≤ (literalWeights q t odd n).C ∧ 0 ≤ (literalWeights q t odd n).A ∧
        0 ≤ (literalWeights q t odd n).V := by
      simp only [literalWeights]
      exact ⟨by positivity, by positivity, by positivity⟩
    unfold cell
    split
    · cases u <;> cases v <;> first
        | exact hw.2.2
        | exact hw.1
        | exact mul_nonneg hw.1 hw.2.1
    · exact le_rfl

private theorem bit_pred_injective {a b : ℕ} (hb : bit a = bit b) (hp : a-1=b-1) : a=b := by
  by_cases ha : 0<a <;> by_cases hc : 0<b <;> simp_all [bit]
  omega

theorem literal_summable_of_lt {q t : ℝ} (hq : 0<q) (hq1 : q<1) (ht : 1≤t)
    (hqt : q*t^4<1) (odd : Bool) : Summable (literalWeight (s:=phase odd) q t) := by
  classical
  obtain ⟨B,hB⟩ := literal_totals_bounded hq hq1 ht hqt odd
  have ht₀ : 0≤t := by linarith
  apply summable_of_sum_le (c:=max B 0 * Real.exp (q/(1-q)^2))
    (fun w => by unfold literalWeight; positivity)
  intro S
  let n := ∑ w ∈ S, cutoff w
  let L := length odd n
  have hnL : n≤L := by change n ≤ (if odd then 2*n else 2*n+1); split <;> omega
  have hc (w : S) : cutoff w.val ≤ L :=
    (Finset.single_le_sum (f:=cutoff) (fun _ _ => Nat.zero_le _) w.property).trans hnL
  let K := ∑ w : S, ∑ i : Fin L, (w.val.val i-1)
  have hk (w : S) (i : Fin L) : w.val.val i-1 ≤ K := by
    calc
      _ ≤ ∑ j : Fin L, (w.val.val j-1) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ K := Finset.single_le_sum (f:=fun u : S => ∑ j : Fin L, (u.val.val j-1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  let enc (w : S) : History n × (Fin L → Fin (K+1)) :=
    (history odd w.val.val n,fun i => ⟨w.val.val i-1,Nat.lt_succ_of_le (hk w i)⟩)
  have hinj : Function.Injective enc := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i<L
    · apply bit_pred_injective (history_bits (congrArg Prod.fst e) i hi)
      exact congrArg (fun p : History n × (Fin L → Fin (K+1)) => (p.2 ⟨i,hi⟩).val) e
    · exact (Nat.find_spec x.val.property.2 i ((hc x).trans (by omega))).trans
        (Nat.find_spec y.val.property.2 i ((hc y).trans (by omega))).symm
  let field (v : Fin L → Fin (K+1)) : ℝ := q^(∑ i : Fin L, (i.val+1)*(v i).val)
  let F (p : History n × (Fin L → Fin (K+1))) : ℝ :=
    weight (literalInitial q t odd) (literalWeights q t odd) n p.1 * field p.2
  have hf (v : Fin L → Fin (K+1)) : 0≤field v := pow_nonneg hq.le _
  have hdom (w : S) : literalWeight q t w.val ≤ F (enc w) := by
    have he : extra w.val.val L = ∑ i : Fin L, (i.val+1)*(w.val.val i-1) :=
      (Fin.sum_univ_eq_sum_range (fun i => (i+1)*(w.val.val i-1)) L).symm
    change literalWeight q t w.val ≤ weight _ _ _ _ * q^(∑ i : Fin L, (i.val+1)*(w.val.val i-1))
    rw [← he]
    exact weight_le_encoding hq hq1 ht₀ odd w.val n (hc w)
  calc
    ∑ w ∈ S, literalWeight q t w = ∑ w : S, literalWeight q t w.val :=
      (Finset.sum_attach S (literalWeight q t)).symm
    _ ≤ ∑ w : S, F (enc w) := Finset.sum_le_sum (fun w _ => hdom w)
    _ = ∑ p ∈ Finset.univ.image enc, F p :=
      (Finset.sum_image (fun _ _ _ _ e => hinj e)).symm
    _ ≤ ∑ p, F p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun p _ _ => mul_nonneg (literalHistory_nonneg hq hq1 odd n p.1) (hf p.2))
    _ = total (literalInitial q t odd) (literalWeights q t odd) n * ∑ v, field v := by
      rw [Fintype.sum_prod_type]
      simp only [F, ← Finset.mul_sum, total, Finset.sum_mul]
    _ ≤ _ := mul_le_mul ((hB n).trans (le_max_left _ _)) (finiteEuler_exp hq hq1 L K)
      (Finset.sum_nonneg (fun v _ => hf v)) (le_max_right _ _)

theorem literal_summable_iff {q t : ℝ} (hq : 0<q) (hq1 : q<1) (ht : 1≤t)
    (odd : Bool) : Summable (literalWeight (s:=phase odd) q t) ↔ q*t^4<1 := by
  constructor
  · intro hs
    by_contra! h
    cases odd with
    | false => exact literal_even_diverges hq (by linarith) h hs
    | true => exact literal_odd_diverges h hs
  · intro h
    exact literal_summable_of_lt hq hq1 ht h odd

end MO365121
end

section
namespace MO365121

open ConfigCode

private theorem realWeight_abs {s : ℕ} (q t : ℝ) (w : Config s) :
    literalWeight q |t| w = literalWeight q t w := by
  unfold literalWeight
  rw [pow_mul,pow_mul,sq_abs]

theorem literal_summable_real_iff {q : ℝ} (hq : 0<q) (hq1 : q<1) (t : ℝ)
    (odd : Bool) : Summable (literalWeight (s:=phase odd) q t) ↔ q*t^4<1 := by
  have he : literalWeight (s:=phase odd) q |t| = literalWeight q t :=
    funext (realWeight_abs q t)
  rw [← he]
  by_cases h : 1 ≤ |t|
  · have h4 : |t|^4=t^4 := by rw [show 4=2*2 by decide,pow_mul,pow_mul,sq_abs]
    simpa [h4] using literal_summable_iff hq hq1 h odd
  · have hs := (literal_summable_iff (t:=1) hq hq1 le_rfl odd).2 (by simpa using hq1)
    have hsmall : |t|≤1 := le_of_not_ge h
    have hh : Summable (literalWeight (s:=phase odd) q |t|) := by
      apply Summable.of_nonneg_of_le _ _ hs
      · intro w; unfold literalWeight; positivity
      · intro w
        unfold literalWeight
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hsmall _) (by positivity)
    have h4 : t^4≤1 := by
      calc
        _ = |t|^4 := by rw [show 4=2*2 by decide,pow_mul,pow_mul,sq_abs]
        _ ≤ 1^4 := pow_le_pow_left₀ (abs_nonneg t) hsmall 4
        _ = _ := one_pow 4
    exact iff_of_true hh ((mul_le_of_le_one_right hq.le h4).trans_lt hq1)

end MO365121
end

section
namespace MO365121

open ConfigCode

noncomputable def complexLiteralWeight {s : ℕ} (q : ℝ) (t : ℂ) (w : Config s) : ℂ :=
  ((q^energy w : ℝ) : ℂ)*t^(2*marks w)

theorem complex_literal_absolute_iff {q : ℝ} (hq : 0<q) (hq1 : q<1) (t : ℂ)
    (odd : Bool) :
    Summable (fun w : Config (phase odd) => ‖complexLiteralWeight q t w‖) ↔ q*‖t‖^4<1 := by
  have h (w : Config (phase odd)) : ‖complexLiteralWeight q t w‖=literalWeight q ‖t‖ w := by
    simp only [complexLiteralWeight,literalWeight,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (zpow_nonneg hq.le _)]
  simp_rw [h]
  exact literal_summable_real_iff hq hq1 ‖t‖ odd

end MO365121
end

section
open Filter
noncomputable section
namespace MO365121.ThetaSplit

/-- The exponent in Jacobi's bilateral q-theta series. -/
def tri (k : ℤ) : ℤ := k*(k+1)/2

theorem twice_tri (k : ℤ) : 2*tri k = k*(k+1) := by
  have hd : 2 ∣ k*(k+1) := by
    rcases Int.even_or_odd k with h|h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    · obtain ⟨j,hj⟩ := h
      exact dvd_mul_of_dvd_right ⟨j+1, by omega⟩ _
  simpa [tri,mul_comm] using Int.ediv_mul_cancel hd

theorem even_degrees (m j : ℤ) : tri (m+j)+tri (m-j)=m*(m+1)+j^2 := by
  have h := twice_tri (m+j)
  have g := twice_tri (m-j)
  linarith only [show 2*(tri (m+j)+tri (m-j))=2*(m*(m+1)+j^2) by
    rw [mul_add,h,g]; ring]

theorem odd_degrees (m j : ℤ) :
    tri (m+1+j)+tri (m-j)=(m+1)^2+j*(j+1) := by
  have h := twice_tri (m+1+j)
  have g := twice_tri (m-j)
  linarith only [show 2*(tri (m+1+j)+tri (m-j))=2*((m+1)^2+j*(j+1)) by
    rw [mul_add,h,g]; ring]

/-- Laurent coefficient obtained by multiplying the two Jacobi theta numerators
with arguments az and a⁻¹z. -/
def convolution (q a : ℂ) (k : ℤ) : ℂ :=
  ∑' j : ℤ, (q^tri j * a^j) * (q^tri (k-j) * a^(-(k-j)))

def evenNumerator (q a : ℂ) : ℂ := ∑' j : ℤ, q^(j^2)*a^(2*j)
def oddNumerator (q a : ℂ) : ℂ := ∑' j : ℤ, q^(j*(j+1))*a^(2*j+1)

theorem convolution_even {q a : ℂ} (hq : q≠0) (ha : a≠0) (m : ℤ) :
    convolution q a (2*m)=q^(m*(m+1))*evenNumerator q a := by
  let f := fun (j : ℤ) => (q^tri j*a^j)*(q^tri (2*m-j)*a^(-(2*m-j)))
  change (∑' j : ℤ, f j) = _
  rw [← (Equiv.addLeft m).tsum_eq f,evenNumerator,←tsum_mul_left]
  apply tsum_congr
  intro j
  change (q^tri (m+j)*a^(m+j))*(q^tri (2*m-(m+j))*a^(-(2*m-(m+j)))) = _
  rw [show 2*m-(m+j)=m-j by ring]
  calc
    _ = q^(tri (m+j)+tri (m-j))*a^((m+j)+(-(m-j))) := by rw [zpow_add₀ hq (tri (m+j)) (tri (m-j)),zpow_add₀ ha (m+j) (-(m-j))]; ring
    _ = _ := by rw [even_degrees,zpow_add₀ hq,show (m+j)+(-(m-j))=2*j by ring]; ring

theorem convolution_odd {q a : ℂ} (hq : q≠0) (ha : a≠0) (m : ℤ) :
    convolution q a (2*m+1)=q^((m+1)^2)*oddNumerator q a := by
  let f := fun (j : ℤ) => (q^tri j*a^j)*(q^tri (2*m+1-j)*a^(-(2*m+1-j)))
  change (∑' j : ℤ, f j) = _
  rw [← (Equiv.addLeft (m+1)).tsum_eq f,oddNumerator,←tsum_mul_left]
  apply tsum_congr
  intro j
  change (q^tri (m+1+j)*a^(m+1+j))*(q^tri (2*m+1-(m+1+j))*a^(-(2*m+1-(m+1+j)))) = _
  rw [show 2*m+1-(m+1+j)=m-j by ring]
  calc
    _ = q^(tri (m+1+j)+tri (m-j))*a^((m+1+j)+(-(m-j))) := by rw [zpow_add₀ hq (tri (m+1+j)) (tri (m-j)),zpow_add₀ ha (m+1+j) (-(m-j))]; ring
    _ = _ := by rw [odd_degrees,zpow_add₀ hq,show (m+1+j)+(-(m-j))=2*j+1 by ring]; ring

end MO365121.ThetaSplit
end
end

section
open Finset Classical
noncomputable section
namespace MO365121.ConfigCode
open Transfer

/-- If the last background-zero site is occupied, the binary prefix has already
paid at least half its length. This includes a run of flipped bits at the origin. -/
theorem last_cost (odd : Bool) (w : Config (phase odd)) (n : ℕ)
    (h : last n (history odd w.val n)=true) :
    length odd n ≤ 2*histE odd n (history odd w.val n) := by
  induction n with
  | zero =>
    cases odd <;> simp_all [length,history,last,histE,initCost,bit]
  | succ n ih =>
    let j := length odd n
    let H := history odd w.val n
    let u := bit (w.val j)
    have hw := history_allowed odd w n
    have hv : bit (w.val (j+1))=true := h
    change (last n H=true ∨ u = true) ∧ _ at hw
    rw [length_next]
    change j+2 ≤ 2*(histE odd n H + pairE (pairStart odd n) (u,bit (w.val (j+1))))
    rw [hv,physical_start]
    change j+2 ≤ 2*(histE odd n H + pairE (j+1) (u,true))
    cases hu : u
    · have hpre := ih (hw.1.resolve_right (by simp [hu]))
      simp [pairE]
      change j ≤ 2*histE odd n H at hpre
      omega
    · simp [pairE]
      omega

theorem nonbackground_bit_cost (odd : Bool) (w : Config (phase odd)) (n : ℕ) :
    ∀ i < length odd n, bit (w.val i) ≠ bit (ground (phase odd) i) →
      i+1 ≤ 2*histE odd n (history odd w.val n) := by
  induction n with
  | zero =>
    cases odd
    · intro i hi h
      have : i=0 := by simpa [length] using hi
      subst i
      cases hbit : bit (w.val 0) <;> simp_all [history,length,histE,initCost,phase,ground,bit]
    · simp [length]
  | succ n ih =>
    intro i hi h
    let j := length odd n
    let H := history odd w.val n
    let P := (bit (w.val j),bit (w.val (j+1)))
    change i+1 ≤ 2*(histE odd n H+pairE (pairStart odd n) P)
    by_cases small : i<j
    · have hprev : i+1 ≤ 2*histE odd n H := ih _ small h
      omega
    have hj : i=j ∨ i=j+1 := by rw [length_next] at hi; change i<j+2 at hi; omega
    obtain ⟨hg,hg'⟩ := ground_pair odd n
    have hl : bit (w.val (j+1))=true := by
      rcases hj with rfl|rfl
      · have hu : ¬ 0<w.val j := by simpa [hg,j,bit] using h
        simpa [bit] using (w.property.1 j).resolve_left hu
      · have hn : w.val (j+1) ≠ 0 := by simpa [hg',j,bit] using h
        simpa [bit] using Nat.pos_of_ne_zero hn
    have hlast := last_cost odd w (n+1) hl
    rw [length_next] at hlast
    change j+2 ≤ 2*(histE odd n H+pairE (pairStart odd n) P) at hlast
    omega

/-- Any site differing from the ground has index at most twice the total energy
in the original, one-based site convention. -/
theorem support_le_twice_energy (odd : Bool) (w : Config (phase odd)) (i : ℕ)
    (hi : w.val i ≠ ground (phase odd) i) : (i:ℤ)+1 ≤ 2*energy w := by
  let n := cutoff w+i+1
  let j := length odd n
  have hcut : cutoff w ≤ j := by cases odd <;> simp [j,n,length] <;> omega
  have hsite : i<j := by cases odd <;> simp [j,n,length] <;> omega
  have he := (history_cost odd w n).1
  rw [prefixEnergy_eq w hcut] at he
  by_cases hbits : bit (w.val i) ≠ bit (ground (phase odd) i)
  · have hb := nonbackground_bit_cost odd w n i hsite hbits
    omega
  · have ground_le : ground (phase odd) i < 2 := Nat.mod_lt _ (by decide)
    have w₂ : 2 ≤ w.val i := by
      simp [bit] at hbits
      omega
    have hterm := single_le_sum (f:=fun k => (k+1)*(w.val k-1))
      (fun k _ => Nat.zero_le _) (mem_range.mpr hsite)
    have hstrong := Nat.le_mul_of_pos_right (i+1) (by omega : 0<w.val i-1)
    change _ ≤ extra w.val (length odd n) at hterm
    omega

end MO365121.ConfigCode
end
end

section
open Filter
open scoped Topology
noncomputable section
namespace MO365121.ThetaSplit

private theorem gaussianTail (q b : ℂ) (hq : ‖q‖<1) :
    Summable (fun n : ℕ => q^(n*n)*b^n) := by
  have hg := summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  apply hg.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖b‖
  have hh : ∀ᶠ n : ℕ in atTop, ‖q‖^n*‖b‖<1/2 := hlim.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hh] with n hn
  rw [norm_mul,norm_pow,norm_pow,pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) hn.le n

theorem gaussian_bilateral {q a : ℂ} (hq : ‖q‖<1) :
    Summable (fun j : ℤ => q^(j^2)*a^j) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have he (n : ℕ) : (n:ℤ)^2 = ((n*n:ℕ):ℤ) := by push_cast; ring
  constructor
  · simpa only [he,zpow_natCast] using gaussianTail q a hq
  · simpa only [neg_sq,he,zpow_neg,zpow_natCast,inv_pow] using gaussianTail q a⁻¹ hq

theorem even_summable {q a : ℂ} (hq : ‖q‖<1) :
    Summable (fun j : ℤ => q^(j^2)*a^(2*j)) := by
  simpa only [zpow_mul,zpow_ofNat] using gaussian_bilateral (a:=a^2) hq

theorem odd_summable {q a : ℂ} (hq : ‖q‖<1) (hqn : q≠0) (ha : a≠0) :
    Summable (fun j : ℤ => q^(j*(j+1))*a^(2*j+1)) := by
  have he (j : ℤ) : q^(j*(j+1))*a^(2*j+1) = (q^(j^2)*(q*a^2)^j)*a := by
    rw [show j*(j+1)=j^2+j by ring,zpow_add₀ hqn,zpow_add₀ ha,zpow_one,mul_zpow,
      zpow_mul,zpow_ofNat]
    ring
  simp_rw [he]
  exact (gaussian_bilateral (a:=q*a^2) hq).mul_right a

end MO365121.ThetaSplit
end
end

section
/-
Adapted for Lean 4.33.1 from AxiomMath/RogersRamanujan-artifacts, jacobi-triple-product/solution.lean.
MIT License

Copyright (c) 2026 Axiom Math.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace MO365121.AxiomJTP

noncomputable def qPochhammerInf {R : Type*} [TopologicalSpace R] [CommRing R] (a q : R) : R :=
  ∏'[SummationFilter.conditional ℕ] i, (1 - a * q ^ i)

abbrev R := PowerSeries (LaurentPolynomial ℤ)

noncomputable abbrev a : R := .C (.T 1)
noncomputable abbrev aI : R := .C (.T (-1))
noncomputable abbrev q : R := .X

instance : UniformSpace (LaurentPolynomial ℤ) := ⊥

open scoped PowerSeries.WithPiTopology in
noncomputable def lhs : R :=
  qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q * a) (q ^ 2) *
    qPochhammerInf (-q * aI) (q ^ 2)

open scoped PowerSeries.WithPiTopology in
noncomputable def rhs : R :=
  ∑' m : ℤ, .C (.T m) * q ^ m.natAbs ^ 2

noncomputable abbrev ι : R →+* HahnSeries ℤ (LaurentPolynomial ℤ) :=
  HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ)

noncomputable def qPoch {R' : Type*} [CommRing R'] (A Q : R') (n : ℕ) : R' :=
  ∏ i ∈ Finset.range n, (1 - A * Q ^ i)

noncomputable abbrev piTop : TopologicalSpace R :=
  PowerSeries.WithPiTopology.instTopologicalSpace (LaurentPolynomial ℤ)

open PowerSeries

noncomputable def qBinom (Q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom Q n k + Q ^ (k + 1) * qBinom Q n (k + 1)

lemma qBinom_eq_zero_of_lt (Q : R) : ∀ {n k : ℕ}, n < k → qBinom Q n k = 0
  | 0, _ + 1, _ => by simp [qBinom]
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    rw [qBinom, qBinom_eq_zero_of_lt Q (by omega : n < k),
        qBinom_eq_zero_of_lt Q (by omega : n < k + 1)]
    simp

@[simp] lemma qBinom_self (Q : R) : ∀ n, qBinom Q n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [qBinom, qBinom_self Q n, qBinom_eq_zero_of_lt Q (by omega)]
    simp

lemma qPoch_succ {R' : Type*} [CommRing R'] (A Q : R') (n : ℕ) :
    qPoch A Q (n + 1) = (1 - A) * qPoch (A * Q) Q n := by
  simp only [qPoch]
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_one]
  rw [mul_comm]
  exact congr_arg ((1 - A) * ·) (Finset.prod_congr rfl fun i _ => by ring)

lemma distribute_one_sub_A (A Q : R) (n : ℕ) :
    (1 - A) * ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 =
    ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 +
    ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 := by
  rw [show (1 - A) = 1 + (-A) by ring, add_mul, one_mul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [show (k + 1).choose 2 = k + k.choose 2 by simp [Nat.choose_succ_succ],
        pow_add, ← pow_add, pow_succ']
    ring

lemma split_S1 (A Q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 =
    1 + ∑ k ∈ Finset.range n,
      qBinom Q n (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1) * Q ^ (k + 1).choose 2 := by
  rw [Finset.sum_range_succ', show qBinom Q n 0 * (-A) ^ 0 * Q ^ 0 * Q ^ (0 : ℕ).choose 2 = 1
    by simp [qBinom], add_comm]

lemma split_S2 (A Q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 =
    (∑ k ∈ Finset.range n,
      qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2) +
    (-A) ^ (n + 1) * Q ^ (n + 1).choose 2 := by
  rw [Finset.sum_range_succ]
  simp [qBinom_self]

lemma combine_summand (A Q : R) (n k : ℕ) :
    qBinom Q n (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1) * Q ^ (k + 1).choose 2 +
    qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 =
    qBinom Q (n + 1) (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 := by
  show _ = (qBinom Q n k + Q ^ (k + 1) * qBinom Q n (k + 1)) * _ * _
  ring

lemma combine_inner_sums (A Q : R) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      qBinom Q n (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1) * Q ^ (k + 1).choose 2) +
    (∑ k ∈ Finset.range n,
      qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2) =
    ∑ k ∈ Finset.range n,
      qBinom Q (n + 1) (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => combine_summand A Q n k

lemma reassemble_sum (A Q : R) (n : ℕ) :
    1 + ∑ k ∈ Finset.range n,
      qBinom Q (n + 1) (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 +
    (-A) ^ (n + 1) * Q ^ (n + 1).choose 2 =
    ∑ k ∈ Finset.range (n + 2), qBinom Q (n + 1) k * (-A) ^ k * Q ^ k.choose 2 := by
  rw [Finset.sum_range_succ]
  simp only [qBinom_self, one_mul]
  rw [Finset.sum_range_succ']
  simp only [qBinom, pow_zero, one_mul]
  norm_num
  ring

lemma combine_sums (A Q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 +
    ∑ k ∈ Finset.range (n + 1),
      qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2 =
    ∑ k ∈ Finset.range (n + 2), qBinom Q (n + 1) k * (-A) ^ k * Q ^ k.choose 2 := by
  rw [split_S1, split_S2]
  set S1' := ∑ k ∈ Finset.range n,
    qBinom Q n (k + 1) * (-A) ^ (k + 1) * Q ^ (k + 1) * Q ^ (k + 1).choose 2
  set S2' := ∑ k ∈ Finset.range n,
    qBinom Q n k * (-A) ^ (k + 1) * Q ^ (k + 1).choose 2
  set last := (-A) ^ (n + 1) * Q ^ (n + 1).choose 2
  rw [show 1 + S1' + (S2' + last) = 1 + (S1' + S2') + last by ring, combine_inner_sums]
  exact reassemble_sum A Q n

lemma qBinom_theorem_succ (A Q : R) (n : ℕ)
    (ih : ∀ (A' : R), qPoch A' Q n =
      ∑ k ∈ Finset.range (n + 1), qBinom Q n k * (-A') ^ k * Q ^ k.choose 2) :
    qPoch A Q (n + 1) =
    ∑ k ∈ Finset.range (n + 2), qBinom Q (n + 1) k * (-A) ^ k * Q ^ k.choose 2 := by
  rw [qPoch_succ, ih (A * Q)]
  have key : ∀ k, qBinom Q n k * (-(A * Q)) ^ k * Q ^ k.choose 2 =
      qBinom Q n k * (-A) ^ k * Q ^ k * Q ^ k.choose 2 := by
    intro k
    rw [show -(A * Q) = -A * Q from (neg_mul A Q).symm, mul_pow]
    ring
  simp_rw [key]
  rw [distribute_one_sub_A, combine_sums]

lemma qBinom_theorem (A Q : R) (n : ℕ) :
    qPoch A Q n =
    ∑ k ∈ Finset.range (n + 1), qBinom Q n k * (-A) ^ k * Q ^ k.choose 2 := by
  induction n generalizing A with
  | zero => simp [qPoch, qBinom]
  | succ n ih => exact qBinom_theorem_succ A Q n ih

lemma order_q_pow_ge (m : ℕ) : (m : ℕ∞) ≤ (q ^ m : R).order := by simp

lemma order_lower_bound (x : R) (i : ℕ) :
    (-x * q).order + 2 * i ≤ ((-x * q) * (q ^ 2) ^ i).order :=
  calc (-x * q).order + 2 * (i : ℕ∞)
      _ ≤ (-x * q).order + (q ^ (2 * i) : R).order := by
          gcongr
          exact order_q_pow_ge (2 * i)
      _ ≤ (-x * q).order + ((q ^ 2) ^ i : R).order := by rw [pow_mul]
      _ ≤ _ := PowerSeries.order_mul_ge _ _

lemma enat_two_mul_tendsto_top :
    Filter.Tendsto (fun i : ℕ => 2 * (i : ℕ∞)) Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  filter_upwards [Filter.eventually_ge_atTop (n + 1)] with i hi
  exact ENat.natCast_lt_natCast.mpr (by nlinarith)

lemma enat_add_two_mul_tendsto_top (c : ℕ∞) :
    Filter.Tendsto (fun i : ℕ => c + 2 * (i : ℕ∞)) Filter.atTop (nhds ⊤) :=
  tendsto_nhds_top_mono' enat_two_mul_tendsto_top
    (fun _ => le_add_of_nonneg_left (zero_le))

lemma order_neg_factor_tendsto_top (x : R) : letI := piTop;
    Filter.Tendsto (fun i => ((-x * q) * (q ^ 2) ^ i).order) Filter.atTop (nhds ⊤) :=
  tendsto_nhds_top_mono' (enat_add_two_mul_tendsto_top (-x * q).order)
    (fun i => order_lower_bound x i)

lemma order_neg_q_aI_tendsto_top :
    Filter.Tendsto (fun n => ((-q * aI) * (q ^ 2) ^ n).order) Filter.atTop (nhds ⊤) := by
  simp_rw [show (-q * aI : R) = -aI * q by ring]
  exact tendsto_nhds_top_mono'
    (enat_add_two_mul_tendsto_top ((-aI * q).order)) (fun i => order_lower_bound aI i)

lemma factors_multipliable (x : R) : letI := piTop;
    Multipliable (fun i => 1 - (-x * q) * (q ^ 2) ^ i : ℕ → R) := by
  let := piTop
  rw [show (fun i => 1 - (-x * q) * (q ^ 2) ^ i : ℕ → R) =
      (fun i => 1 + (-((-x * q) * (q ^ 2) ^ i))) from funext fun i => by ring_nf]
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  simp_rw [PowerSeries.order_neg]
  exact order_neg_factor_tendsto_top x

lemma qPochhammerInf_eq_tprod (a Q : R)
    (hm : letI := piTop; Multipliable (fun n ↦ 1 - a * Q ^ n)) : letI := piTop;
    qPochhammerInf a Q = ∏' n, (1 - a * Q ^ n) := by
  let := piTop
  have : T2Space R := PowerSeries.WithPiTopology.instT2Space _
  exact tprod_eq_of_multipliable_unconditional hm

lemma qPoch_split (A Q : R) (n k : ℕ) :
    qPoch A Q (n + k) = qPoch A Q n * qPoch (A * Q ^ n) Q k := by
  rw [qPoch, qPoch, qPoch, Finset.prod_range_add]
  simp [pow_add, mul_assoc]

lemma factor_coeff_eq_ite (x : R) (j i : ℕ) (hji : j < 1 + 2 * i) :
    (1 - (-x * q) * (q ^ 2) ^ i : R).coeff j = if j = 0 then 1 else 0 := by
  have h_key : ∀ (x : R) (k : ℕ), j < k → (x * q ^ k).coeff j = 0 :=
    fun _ _ h => by grind only [coeff_mul_X_pow']
  have h_expr : (-x * q : R) * (q ^ 2 : R) ^ i = -x * (q : R) ^ (2 * i + 1 : ℕ) := by ring
  simp_all [show j < 2 * i + 1 by nlinarith]

lemma antidiag_sum_eq (f g : R) (m : ℕ)
    (hg : ∀ j ≤ m, g.coeff j = if j = 0 then 1 else 0) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, f.coeff p.1 * g.coeff p.2 = f.coeff m := by
  rw [Finset.sum_eq_single_of_mem (m, 0)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m))
    (fun b hb hne => ?_)]
  · simp [hg 0 (Nat.zero_le m)]
  · have hb_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
    rw [hg b.2 (by omega), if_neg (fun h => hne (by ext <;> simp_all)), mul_zero]

lemma tail_factor_delta (x : R) (m n : ℕ) (hmn : m < n) (i : ℕ)
    (j : ℕ) (hj : j ≤ m) :
    ((1 - ((-x * q) * (q ^ 2) ^ n) * (q ^ 2) ^ i : R)).coeff j =
    if j = 0 then 1 else 0 := by
  rw [show ((-x * q) * (q ^ 2) ^ n) * (q ^ 2) ^ i = (-x * q) * (q ^ 2) ^ (n + i) by ring]
  exact factor_coeff_eq_ite x j (n + i) (by omega)

lemma coeff_mul_of_trunc_one (f g : R) (m : ℕ)
    (hg : ∀ j ≤ m, g.coeff j = if j = 0 then 1 else 0) :
    (f * g).coeff m = f.coeff m := by
  rw [PowerSeries.coeff_mul]
  exact antidiag_sum_eq f g m hg

lemma prod_coeff_delta (m : ℕ) (f : ℕ → R) (k : ℕ)
    (hf : ∀ i < k, ∀ j ≤ m, (f i).coeff j = if j = 0 then 1 else 0)
    (j : ℕ) (hj : j ≤ m) :
    (∏ i ∈ Finset.range k, f i).coeff j = if j = 0 then 1 else 0 := by
  induction k with
  | zero => simp [PowerSeries.coeff_one]
  | succ k ih =>
    rw [Finset.prod_range_succ,
      coeff_mul_of_trunc_one _ _ j (fun j' hj' => hf k (Nat.lt_succ_self k) j' (le_trans hj' hj))]
    exact ih (fun i hi j' hj' => hf i (Nat.lt_succ_of_lt hi) j' hj')

lemma tail_coeff_eq_ite (x : R) (m n k : ℕ) (hmn : m < n) (j : ℕ) (hj : j ≤ m) :
    (qPoch ((-x * q) * (q ^ 2) ^ n) (q ^ 2) k : R).coeff j =
    if j = 0 then 1 else 0 := by
  unfold qPoch
  exact prod_coeff_delta m (fun i => 1 - ((-x * q) * (q ^ 2) ^ n) * (q ^ 2) ^ i) k
    (fun i _hi j hj => tail_factor_delta x m n hmn i j hj) j hj

lemma partial_prods_coeff_stable (x : R) (m n n' : ℕ) (hmn : m < n) (hnn' : n ≤ n') :
    (qPoch (-x * q) (q ^ 2) n' : R).coeff m =
    (qPoch (-x * q) (q ^ 2) n : R).coeff m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnn'
  rw [qPoch_split]
  exact coeff_mul_of_trunc_one _ _ m (tail_coeff_eq_ite x m n k hmn)

lemma coeff_tprod_eq_coeff_qPoch (x : R) (m n : ℕ) (hmn : m < n) :
    letI := piTop
    ((∏' i, (1 - (-x * q) * (q ^ 2) ^ i : R)) : R).coeff m =
    (qPoch (-x * q) (q ^ 2) n : R).coeff m := by
  let := piTop
  exact tendsto_nhds_unique
    ((PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto
      (LaurentPolynomial ℤ) _ _ _).mp (factors_multipliable x).tendsto_prod_tprod_nat m)
    (tendsto_atTop_of_eventually_const (i₀ := n) (fun k hk =>
      partial_prods_coeff_stable x m n k hmn hk))

lemma lhs_coeff_stable (x : R) (m n : ℕ) (hmn : m < n) :
    letI := piTop
    (qPochhammerInf (-x * q) (q ^ 2) : R).coeff m =
    (qPoch (-x * q) (q ^ 2) n : R).coeff m := by
  rw [qPochhammerInf_eq_tprod (-x * q) (q ^ 2) (factors_multipliable x)]
  exact coeff_tprod_eq_coeff_qPoch x m n hmn

lemma exponent_simp (x : R) (k : ℕ) :
    (-(-x * q)) ^ k * (q ^ 2) ^ k.choose 2 = q ^ (k ^ 2) * x ^ k := by
  have h1 : k + 2 * k.choose 2 = k ^ 2 := by
    have : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩ <;> simp [hm] <;> ring_nf <;> omega
    rw [Nat.choose_two_right, Nat.mul_div_cancel' this]
    rcases k with _ | n
    · simp [sq]
    · simp [sq]
      ring
  rw [show (-(-x * q)) ^ k = (x * q) ^ k by simp [neg_neg], mul_pow,
      show (q ^ 2) ^ k.choose 2 = q ^ (2 * k.choose 2) by rw [← pow_mul],
      mul_assoc, ← pow_add, h1]
  ring

lemma qbinom_sum_rewrite (x : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      qBinom (q ^ 2) n k * (-(-x * q)) ^ k * (q ^ 2) ^ k.choose 2 =
    ∑ k ∈ Finset.range (n + 1),
      qBinom (q ^ 2) n k * (q ^ (k ^ 2) * x ^ k) := by
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, exponent_simp]

lemma constantCoeff_qPoch_eq_one (k : ℕ) :
    PowerSeries.constantCoeff (qPoch (q ^ 2) (q ^ 2) k : R) = 1 := by
  simp [qPoch, map_prod, map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X]

lemma order_product_ge (x : R) (k : ℕ) :
    (k ^ 2 : ℕ∞) ≤ (q ^ (k ^ 2) * x ^ k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).order := by
  rw [mul_assoc]
  calc (k ^ 2 : ℕ∞) ≤ (q ^ (k ^ 2) : R).order := order_q_pow_ge _
    _ ≤ (q ^ (k ^ 2) : R).order + ((x ^ k : R).order +
        (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).order) :=
        le_add_of_nonneg_right (by positivity)
    _ ≤ _ := le_trans (by
        gcongr
        exact PowerSeries.le_order_mul ..) (PowerSeries.le_order_mul ..)

lemma tendsto_sq_enat_atTop :
    Filter.Tendsto (fun k : ℕ => (↑(k ^ 2) : ℕ∞)) Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  filter_upwards [Filter.eventually_ge_atTop (n + 1)] with k hk
  exact_mod_cast show (n : ℕ) < k ^ 2 by nlinarith

lemma series_summable (x : R) : letI := piTop;
    Summable fun k : ℕ => q ^ (k ^ 2) * x ^ k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 :=
  PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _
    (tendsto_nhds_top_mono' tendsto_sq_enat_atTop (fun k => order_product_ge x k))

lemma rhs_coeff_finite (x : R) (m : ℕ) : letI := piTop;
    (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m =
    ∑ k ∈ Finset.range (m + 1),
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m := by
  let := piTop
  rw [(series_summable x).map_tsum (PowerSeries.coeff m)
    (PowerSeries.WithPiTopology.continuous_coeff _ m)]
  exact tsum_eq_sum fun k hk => by
    simp only [Finset.mem_range, not_lt] at hk
    exact PowerSeries.coeff_of_lt_order _
      (lt_of_lt_of_le (by exact_mod_cast show m < k ^ 2 by nlinarith) (order_product_ge x k))

lemma qPoch_succ' {R' : Type*} [CommRing R'] (A Q : R') (n : ℕ) :
    qPoch A Q (n + 1) = qPoch A Q n * (1 - A * Q ^ n) := by
  simp [qPoch, Finset.prod_range_succ, mul_comm]

lemma algebraic_identity (Q : R) (n k : ℕ) (hk : k < n) :
    (1 - Q * Q ^ k) + Q ^ (k + 1) * (1 - Q * Q ^ (n - (k + 1))) = 1 - Q * Q ^ n := by
  have h1 : Q ^ (k + 1) * (Q * Q ^ (n - (k + 1))) = Q ^ (n + 1) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [show Q * Q ^ k = Q ^ (k + 1) by rw [← pow_succ'],
    show Q * Q ^ n = Q ^ (n + 1) by rw [← pow_succ'],
    show Q ^ (k + 1) * (1 - Q * Q ^ (n - (k + 1))) = Q ^ (k + 1) - Q ^ (n + 1) by
      rw [mul_sub, mul_one, h1]]
  ring

lemma ring_rearrangement (Q : R) (n k : ℕ)
    (P_n P_k P_nk1 a b : R)
    (ih1 : a * P_k * (P_nk1 * (1 - Q * Q ^ (n - (k + 1)))) = P_n)
    (ih2 : b * (P_k * (1 - Q * Q ^ k)) * P_nk1 = P_n)
    (h_alg : (1 - Q * Q ^ k) + Q ^ (k + 1) * (1 - Q * Q ^ (n - (k + 1))) = 1 - Q * Q ^ n) :
    (a + Q ^ (k + 1) * b) *
      (P_k * (1 - Q * Q ^ k)) *
      (P_nk1 * (1 - Q * Q ^ (n - (k + 1)))) =
    P_n * (1 - Q * Q ^ n) := by
  grind

lemma qBinom_mul_qPoch_core (Q : R) (n k : ℕ) (hk : k < n)
    (ih1 : qBinom Q n k * qPoch Q Q k * qPoch Q Q (n - k) = qPoch Q Q n)
    (ih2 : qBinom Q n (k + 1) * qPoch Q Q (k + 1) * qPoch Q Q (n - (k + 1)) = qPoch Q Q n) :
    (qBinom Q n k + Q ^ (k + 1) * qBinom Q n (k + 1)) *
      (qPoch Q Q k * (1 - Q * Q ^ k)) *
      (qPoch Q Q (n - (k + 1)) * (1 - Q * Q ^ (n - (k + 1)))) =
    qPoch Q Q n * (1 - Q * Q ^ n) := by
  have h_unfold_nk : qPoch Q Q (n - k) =
      qPoch Q Q (n - (k + 1)) * (1 - Q * Q ^ (n - (k + 1))) := by
    rw [show n - k = (n - (k + 1)) + 1 by omega]
    exact qPoch_succ' Q Q (n - (k + 1))
  rw [h_unfold_nk] at ih1
  rw [qPoch_succ' Q Q k] at ih2
  exact ring_rearrangement Q n k (qPoch Q Q n) (qPoch Q Q k) (qPoch Q Q (n - (k + 1)))
    (qBinom Q n k) (qBinom Q n (k + 1)) ih1 ih2 (algebraic_identity Q n k hk)

lemma qBinom_mul_qPoch_inductive_step (Q : R) (n k : ℕ) (hk : k < n)
    (ih1 : qBinom Q n k * qPoch Q Q k * qPoch Q Q (n - k) = qPoch Q Q n)
    (ih2 : qBinom Q n (k + 1) * qPoch Q Q (k + 1) * qPoch Q Q (n - (k + 1)) = qPoch Q Q n) :
    qBinom Q (n + 1) (k + 1) * qPoch Q Q (k + 1) * qPoch Q Q (n - k) = qPoch Q Q (n + 1) := by
  show (qBinom Q n k + Q ^ (k + 1) * qBinom Q n (k + 1)) *
    qPoch Q Q (k + 1) * qPoch Q Q (n - k) = qPoch Q Q (n + 1)
  rw [qPoch_succ' Q Q n, qPoch_succ' Q Q k,
      show n - k = (n - (k + 1)) + 1 by omega, qPoch_succ' Q Q (n - (k + 1))]
  exact qBinom_mul_qPoch_core Q n k hk ih1 ih2

lemma qBinom_mul_qPoch (Q : R) (n k : ℕ) (hkn : k ≤ n) :
    qBinom Q n k * qPoch Q Q k * qPoch Q Q (n - k) = qPoch Q Q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl := Nat.le_zero.mp hkn
    simp [qPoch, qBinom]
  | succ n ih =>
    match k, hkn with
    | 0, _ => simp [qBinom, qPoch]
    | k + 1, hkn =>
      have hkn' := Nat.succ_le_succ_iff.mp hkn
      obtain rfl | hk := eq_or_lt_of_le hkn'
      · simp [qBinom_self, qPoch]
      · rw [Nat.succ_sub_succ]
        exact qBinom_mul_qPoch_inductive_step Q n k hk (ih k hk.le) (ih (k + 1) hk)

lemma factor_coeff_eq_delta (m d : ℕ) (hd : m + 2 ≤ d) (j : ℕ) (hj : j ≤ m) :
    ((1 - (q : R) ^ (2 * d)) : R).coeff j = if j = 0 then 1 else 0 := by
  have h1 : ((q : R) ^ (2 * d)).coeff j = 0 := by
    have : j < 2 * d := by nlinarith
    grind only [coeff_X_pow]
  simp_all

lemma tail_qPoch_coeff_eq_ite (m k n : ℕ) (hn : m + k + 1 ≤ n) (j : ℕ) (hj : j ≤ m) :
    (qPoch (q ^ 2 * (q ^ 2) ^ (n - k)) (q ^ 2) k : R).coeff j =
    if j = 0 then 1 else 0 := by
  apply prod_coeff_delta m (fun i => 1 - q ^ 2 * (q ^ 2) ^ (n - k) * (q ^ 2) ^ i) k _ j hj
  intro i hi j' hj'
  show ((1 - q ^ 2 * (q ^ 2) ^ (n - k) * (q ^ 2) ^ i : R)).coeff j' = _
  rw [show q ^ 2 * (q ^ 2) ^ (n - k) * (q ^ 2) ^ i = (q : R) ^ (2 * (n - k + 1 + i)) by
    rw [← pow_mul q 2, ← pow_add, ← pow_mul q 2, ← pow_add]
    congr 1
    omega]
  exact factor_coeff_eq_delta m (n - k + 1 + i) (by omega) j' hj'

lemma coeff_tail_mul_inv (m k n : ℕ) (hn : m + k + 1 ≤ n) :
    (qPoch (q ^ 2 * (q ^ 2) ^ (n - k)) (q ^ 2) k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m =
    (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m := by
  rw [mul_comm]
  exact coeff_mul_of_trunc_one _ _ _ (tail_qPoch_coeff_eq_ite m k n hn)

lemma order_qpow_mul_xpow_ge (x : R) (k : ℕ) :
    (k ^ 2 : ℕ∞) ≤ (q ^ (k ^ 2) * x ^ k : R).order :=
  le_trans (le_trans (order_q_pow_ge _) (le_add_of_nonneg_right (zero_le))) (PowerSeries.order_mul_ge _ _)

lemma lhs_term_vanishes_of_gt (x : R) (m k : ℕ) (hk : m < k) :
    (qBinom (q ^ 2) (2 * m + 1) k * (q ^ (k ^ 2) * x ^ k) : R).coeff m = 0 := by
  apply PowerSeries.coeff_of_lt_order
  calc (m : ℕ∞) < k ^ 2 := by exact_mod_cast (show m < k ^ 2 by nlinarith)
    _ ≤ 0 + (k ^ 2 : ℕ∞) := by simp
    _ ≤ (qBinom (q ^ 2) (2 * m + 1) k).order + (q ^ (k ^ 2) * x ^ k : R).order :=
        add_le_add bot_le (order_qpow_mul_xpow_ge x k)
    _ ≤ _ := PowerSeries.order_mul_ge _ _

lemma qPoch_mul_invOfUnit_cancel (k : ℕ) :
    qPoch (q ^ 2) (q ^ 2) k * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp [constantCoeff_qPoch_eq_one])

lemma isUnit_qPoch (m : ℕ) : IsUnit (qPoch (q ^ 2) (q ^ 2) m : R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qPoch_eq_one]
  exact isUnit_one

lemma qBinom_mul_qPoch_k (n k : ℕ) (hkn : k ≤ n) :
    qBinom (q ^ 2) n k * qPoch (q ^ 2) (q ^ 2) k =
    qPoch (q ^ 2 * (q ^ 2) ^ (n - k)) (q ^ 2) k := by
  have h1 := qBinom_mul_qPoch (q ^ 2) n k hkn
  have h2 := qPoch_split (q ^ 2) (q ^ 2) (n - k) k
  rw [Nat.sub_add_cancel hkn] at h2
  rw [h2] at h1
  exact (isUnit_qPoch (n - k)).mul_right_cancel (by linear_combination h1)

lemma qBinom_eq_tail_mul_inv (n k : ℕ) (hkn : k ≤ n) :
    qBinom (q ^ 2) n k =
    qPoch (q ^ 2 * (q ^ 2) ^ (n - k)) (q ^ 2) k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 := by
  have h := qBinom_mul_qPoch_k n k hkn
  rw [show qBinom (q ^ 2) n k = qBinom (q ^ 2) n k * qPoch (q ^ 2) (q ^ 2) k *
    PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 by
    rw [mul_assoc, qPoch_mul_invOfUnit_cancel, mul_one], h]

lemma qBinom_coeff_eq_invOfUnit (m k n : ℕ) (_ : k ≤ m) (hn : m + k + 1 ≤ n) :
    (qBinom (q ^ 2) n k : R).coeff m =
    (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m := by
  rw [qBinom_eq_tail_mul_inv n k (by omega)]
  exact coeff_tail_mul_inv m k n hn

lemma qBinom_coeff_eq_invOfUnit_small (m k i : ℕ) (hk : k ≤ m) (hi : i < k)
    (_him : i ≤ m) :
    (qBinom (q ^ 2) (2 * m + 1) k : R).coeff i =
    (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff i := by
  rw [qBinom_eq_tail_mul_inv (2 * m + 1) k (by omega)]
  exact coeff_tail_mul_inv i k (2 * m + 1) (by omega)

lemma coeff_qBinom_eq_coeff_inv_on_antidiag (m k i j : ℕ) (hk : k ≤ m)
    (hij : i + j = m) (_hj : k ^ 2 ≤ j) :
    (qBinom (q ^ 2) (2 * m + 1) k : R).coeff i =
    (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff i := by
  by_cases hki : k ≤ i
  · exact qBinom_coeff_eq_invOfUnit i k (2 * m + 1) hki (by omega)
  · push Not at hki
    exact qBinom_coeff_eq_invOfUnit_small m k i hk hki (by omega)

lemma conv_sum_eq (x : R) (m k : ℕ) (hk : k ≤ m) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      (qBinom (q ^ 2) (2 * m + 1) k : R).coeff p.1 * (q ^ (k ^ 2) * x ^ k).coeff p.2 =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff p.1 *
      (q ^ (k ^ 2) * x ^ k).coeff p.2 := by
  apply Finset.sum_congr rfl
  intro ⟨i, j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  by_cases hj : k ^ 2 ≤ j
  · congr 1
    exact coeff_qBinom_eq_coeff_inv_on_antidiag m k i j hk hij hj
  · push Not at hj
    rw [PowerSeries.coeff_of_lt_order j (lt_of_lt_of_le (by exact_mod_cast hj)
      (order_qpow_mul_xpow_ge x k)), mul_zero, mul_zero]

lemma termwise_coeff_eq (x : R) (m k : ℕ) (hk : k ≤ m) :
    (qBinom (q ^ 2) (2 * m + 1) k * (q ^ (k ^ 2) * x ^ k) : R).coeff m =
    (q ^ (k ^ 2) * x ^ k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m := by
  rw [mul_comm (q ^ (k ^ 2) * x ^ k), PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact conv_sum_eq x m k hk

lemma finite_sums_agree (x : R) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1 + 1),
      (qBinom (q ^ 2) (2 * m + 1) k * (q ^ (k ^ 2) * x ^ k) : R).coeff m =
    ∑ k ∈ Finset.range (m + 1),
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m := by
  rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero fun k _ => lhs_term_vanishes_of_gt x m ((m + 1) + k) (by omega), add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  exact termwise_coeff_eq x m k (by omega)

lemma euler_product_coeff (x : R) (m : ℕ) :
    letI := piTop
    (qPochhammerInf (-x * q) (q ^ 2) : R).coeff m =
    (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 : R).coeff m := by
  let := piTop
  rw [lhs_coeff_stable x m (2 * m + 1) (by omega), rhs_coeff_finite,
    qBinom_theorem (-x * q) (q ^ 2) (2 * m + 1), qbinom_sum_rewrite, map_sum]
  exact finite_sums_agree x m

lemma euler_product (x : R) : letI := piTop;
    qPochhammerInf (-x * q) (q ^ 2) =
    ∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1 :=
  PowerSeries.ext fun m => euler_product_coeff x m

abbrev S := PowerSeries R
noncomputable abbrev t : S := PowerSeries.X
noncomputable abbrev CS : R →+* S := PowerSeries.C (R := R)
noncomputable abbrev P (m : ℕ) : R := qPoch (q ^ 2) (q ^ 2) m

noncomputable def aCoeff (ℓ : ℕ) : R :=
  (-1) ^ ℓ * PowerSeries.invOfUnit (P ℓ) 1

noncomputable def bCoeff (k : ℕ) : R :=
  (q ^ 2) ^ k.choose 2 * PowerSeries.invOfUnit (P k) 1

noncomputable abbrev piTopS : TopologicalSpace S :=
  @PowerSeries.WithPiTopology.instTopologicalSpace R piTop

noncomputable def A_S : S := letI := piTopS; ∑' ℓ, CS (aCoeff ℓ) * t ^ ℓ

noncomputable def B_S : S := letI := piTopS; ∑' k, CS (bCoeff k) * t ^ k

lemma hasSum_CS_mul_t_pow (c : ℕ → R) :
    letI := piTopS
    HasSum (fun k => CS (c k) * t ^ k) (PowerSeries.mk c) := by
  let : TopologicalSpace R := piTop
  let : TopologicalSpace S := piTopS
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  simp only [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mk]
  convert hasSum_ite_eq d (c d) using 1 <;> first | rfl | (funext k; split_ifs <;> simp_all)

lemma coeff_tsum_CS_mul_t_pow (c : ℕ → R) (n : ℕ) :
    @PowerSeries.coeff R _ n (letI := piTopS; ∑' k, CS (c k) * t ^ k) = c n := by
  let := piTopS
  have : T2Space S := @PowerSeries.WithPiTopology.instT2Space R piTop
    (@PowerSeries.WithPiTopology.instT2Space (LaurentPolynomial ℤ) ⊥ inferInstance)
  rw [(hasSum_CS_mul_t_pow c).tsum_eq, PowerSeries.coeff_mk]

lemma qPoch_one_eq_zero (Q : R) {n : ℕ} (hn : 0 < n) : qPoch 1 Q n = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp)

lemma constantCoeff_P_eq_one (k : ℕ) :
    PowerSeries.constantCoeff (P k) = 1 :=
  by simp [P, qPoch, map_prod, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X]

lemma inv_product_eq_qBinom_mul_inv {n k : ℕ} (hkn : k ≤ n) :
    PowerSeries.invOfUnit (P (n - k)) 1 * PowerSeries.invOfUnit (P k) 1 =
    qBinom (q ^ 2) n k * PowerSeries.invOfUnit (P n) 1 := by
  have hP_unit : ∀ m, IsUnit (P m) :=
    fun m ↦ PowerSeries.isUnit_iff_constantCoeff.mpr
      (by rw [constantCoeff_P_eq_one]; exact isUnit_one)
  have hcancel : ∀ m, PowerSeries.invOfUnit (P m) 1 * P m = 1 :=
    fun m ↦ PowerSeries.invOfUnit_mul _ _ (by rw [constantCoeff_P_eq_one]; rfl)
  apply (hP_unit k).mul (hP_unit (n - k)) |>.mul_right_cancel
  calc PowerSeries.invOfUnit (P (n - k)) 1 * PowerSeries.invOfUnit (P k) 1 *
      (P k * P (n - k))
      = PowerSeries.invOfUnit (P (n - k)) 1 * (PowerSeries.invOfUnit (P k) 1 * P k) *
          P (n - k) := by ring
    _ = 1 := by rw [hcancel k, mul_one, hcancel (n - k)]
    _ = qBinom (q ^ 2) n k * P k * P (n - k) * PowerSeries.invOfUnit (P n) 1 := by
          rw [qBinom_mul_qPoch _ _ _ hkn, qPoch_mul_invOfUnit_cancel n]
    _ = qBinom (q ^ 2) n k * PowerSeries.invOfUnit (P n) 1 *
          (P k * P (n - k)) := by ring

lemma summand_eq {n k : ℕ} (hkn : k ≤ n) :
    aCoeff (n - k) * bCoeff k =
    (-1) ^ n * PowerSeries.invOfUnit (P n) 1 *
      (qBinom (q ^ 2) n k * (-(1 : R)) ^ k * (q ^ 2) ^ k.choose 2) := by
  simp only [aCoeff, bCoeff]
  rw [show (-(1 : R)) ^ k = (-1 : R) ^ k by ring]
  conv_lhs => rw [show (-1 : R) ^ (n - k) * PowerSeries.invOfUnit (P (n - k)) 1 *
      ((q ^ 2) ^ k.choose 2 * PowerSeries.invOfUnit (P k) 1) =
      (-1) ^ (n - k) * (q ^ 2) ^ k.choose 2 *
        (PowerSeries.invOfUnit (P (n - k)) 1 * PowerSeries.invOfUnit (P k) 1) by ring]
  rw [inv_product_eq_qBinom_mul_inv hkn]
  have hkk : (-1 : R) ^ k * (-1) ^ k = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨k, rfl⟩
  rw [show (-1 : R) ^ (n - k) = (-1) ^ n * (-1) ^ k by
    calc (-1 : R) ^ (n - k) = (-1) ^ (n - k) * ((-1) ^ k * (-1) ^ k) := by rw [hkk, mul_one]
      _ = _ := by rw [← mul_assoc,
          show (-1 : R) ^ (n - k) * (-1) ^ k = (-1) ^ n from
            (pow_add (-1 : R) (n - k) k).symm ▸ congrArg ((-1 : R) ^ ·) (by omega)]]
  ring

lemma antidiag_to_range_sum {n : ℕ} :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, aCoeff p.1 * bCoeff p.2 =
    ∑ k ∈ Finset.range (n + 1), aCoeff (n - k) * bCoeff k := by
  have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, aCoeff p.1 * bCoeff p.2 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, aCoeff p.2 * bCoeff p.1 :=
    Finset.Nat.sum_antidiagonal_swap (f := fun p => aCoeff p.2 * bCoeff p.1)
  rw [h1]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => aCoeff b * bCoeff a) n

lemma sum_eq_factored {n : ℕ} :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, aCoeff p.1 * bCoeff p.2 =
    (-1) ^ n * PowerSeries.invOfUnit (P n) 1 *
    ∑ k ∈ Finset.range (n + 1),
      qBinom (q ^ 2) n k * (-(1 : R)) ^ k * (q ^ 2) ^ k.choose 2 := by
  rw [antidiag_to_range_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact summand_eq (by simp only [Finset.mem_range] at hk; omega)

lemma convolution_eq_zero {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      aCoeff p.1 * bCoeff p.2 = 0 := by
  rw [sum_eq_factored, show ∑ k ∈ Finset.range (n + 1),
      qBinom (q ^ 2) n k * (-(1 : R)) ^ k * (q ^ 2) ^ k.choose 2 = qPoch 1 (q ^ 2) n
      from (qBinom_theorem 1 (q ^ 2) n).symm,
    qPoch_one_eq_zero _ hn, mul_zero]

lemma AB_eq_one_in_S : A_S * B_S = 1 := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simp_rw [show ∀ n, @PowerSeries.coeff R _ n A_S = aCoeff n from coeff_tsum_CS_mul_t_pow aCoeff,
    show ∀ n, @PowerSeries.coeff R _ n B_S = bCoeff n from coeff_tsum_CS_mul_t_pow bCoeff]
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [Finset.HasAntidiagonal.antidiagonal_zero, aCoeff, bCoeff, P, qPoch,
      show PowerSeries.invOfUnit (1 : R) 1 = 1 by
        have := PowerSeries.invOfUnit_mul (1 : R) 1 (by simp)
        rwa [mul_one] at this]
  · rw [if_neg (by omega), convolution_eq_zero hn]

noncomputable def eval_x_fun (x : R) : S → R :=
  fun p => letI := piTop; ∑' n, p.coeff n * x ^ n

lemma instIsTopologicalSemiringPiTop : @IsTopologicalSemiring R piTop _ :=
  WithPiTopology.instIsTopologicalSemiring (LaurentPolynomial ℤ)

lemma order_coeff_mul_pow_ge {x : R} (hx : x.constantCoeff = 0) (p : S) (n : ℕ) :
    (n : ℕ∞) ≤ ((p.coeff n) * x ^ n).order := by
  have h1 : (1 : ℕ∞) ≤ x.order :=
    Order.one_le_iff_ne_zero.mpr (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr hx)
  calc (n : ℕ∞) = n • (1 : ℕ∞) := by simp
    _ ≤ n • x.order := nsmul_le_nsmul_right h1 n
    _ ≤ (x ^ n).order := PowerSeries.le_order_pow x n
    _ ≤ _ := le_trans le_add_self (PowerSeries.order_mul_ge _ _)

lemma order_tendsto_top {x : R} (hx : x.constantCoeff = 0) (p : S) :
    Filter.Tendsto (fun n : ℕ => ((p.coeff n) * x ^ n).order) Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro k
  rw [Filter.eventually_atTop]
  exact ⟨k + 1, fun m hm => lt_of_lt_of_le
    (by exact_mod_cast (by omega : k < m)) (order_coeff_mul_pow_ge hx p m)⟩

lemma summable_eval_series {x : R} (hx : x.constantCoeff = 0) (p : S) :
    letI := piTop; Summable (fun n => p.coeff n * x ^ n) :=
  PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _
    (order_tendsto_top hx p)

lemma laurentPoly_T3 :
    @T3Space (LaurentPolynomial ℤ) ((⊥ : UniformSpace (LaurentPolynomial ℤ)).toTopologicalSpace) :=
  { toT0Space := T4Space.instT35Space.toT0Space,
    toRegularSpace := CompletelyRegularSpace.instRegularSpace }

lemma piTop_T3 : @T3Space R piTop :=
  @instT3SpaceForall (Unit →₀ ℕ) (fun _ => LaurentPolynomial ℤ)
    (fun _ => (⊥ : UniformSpace (LaurentPolynomial ℤ)).toTopologicalSpace) (fun _ => laurentPoly_T3)

lemma tendsto_natCast_enat_atTop :
    Filter.Tendsto (fun n : ℕ => (n : ℕ∞)) Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  filter_upwards [Filter.eventually_ge_atTop (n + 1)] with b hb
  exact ENat.natCast_lt_natCast.mpr (by omega)

lemma exists_bound_for_order
    {f : ℕ → ℕ∞} (hf : Filter.Tendsto f Filter.atTop (nhds ⊤)) (d : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → (d : ℕ∞) < f n :=
  (ENat.tendsto_nhds_top_iff_natCast_lt.mp hf d).exists_forall_of_atTop

lemma coeff_mul_eq_zero_of_order_gt {d : ℕ} {φ ψ : R}
    (h : (d : ℕ∞) < φ.order ∨ (d : ℕ∞) < ψ.order) :
    (PowerSeries.coeff d) (φ * ψ) = 0 := by
  apply PowerSeries.coeff_of_lt_order
  calc (d : ℕ∞) < φ.order + ψ.order := by
        rcases h with h | h
        · exact lt_of_lt_of_le h (le_add_of_nonneg_right (zero_le))
        · exact lt_of_lt_of_le h (le_add_of_nonneg_left (zero_le))
    _ ≤ (φ * ψ).order := PowerSeries.order_mul_ge φ ψ

lemma summable_coeff_product_term {x : R} (hx : x.constantCoeff = 0)
    (p q : S) (d : ℕ) :
    Summable (fun (kl : ℕ × ℕ) =>
      (PowerSeries.coeff d)
        ((p.coeff kl.1 * x ^ kl.1) * (q.coeff kl.2 * x ^ kl.2))) := by
  have hp := order_tendsto_top hx p
  have hq := order_tendsto_top hx q
  obtain ⟨Np, hNp⟩ := exists_bound_for_order hp d
  obtain ⟨Nq, hNq⟩ := exists_bound_for_order hq d
  apply summable_of_ne_finset_zero (s := Finset.range Np ×ˢ Finset.range Nq)
  intro ⟨k, l⟩ hkl
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hkl
  apply coeff_mul_eq_zero_of_order_gt
  rcases hkl with hk | hl
  · exact Or.inl (hNp k hk)
  · exact Or.inr (hNq l hl)

lemma summable_product_term {x : R} (hx : x.constantCoeff = 0) (p q : S) :
    letI := piTop;
    Summable (fun (kl : ℕ × ℕ) => (p.coeff kl.1 * x ^ kl.1) * (q.coeff kl.2 * x ^ kl.2)) := by
  let := piTop
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  exact summable_coeff_product_term hx p q d

lemma eval_x_mul (x : R) (hx : x.constantCoeff = 0) (p q : S) :
    eval_x_fun x (p * q) = eval_x_fun x p * eval_x_fun x q := by
  show (letI := piTop; ∑' n, (p * q).coeff n * x ^ n) =
    (letI := piTop; ∑' n, p.coeff n * x ^ n) * (letI := piTop; ∑' n, q.coeff n * x ^ n)
  let : TopologicalSpace R := piTop
  have : T3Space R := piTop_T3
  have : IsTopologicalSemiring R := instIsTopologicalSemiringPiTop
  rw [(summable_eval_series hx p).tsum_mul_tsum_eq_tsum_sum_antidiagonal
    (summable_eval_series hx q) (summable_product_term hx p q)]
  apply tsum_congr
  intro n
  have hsimpl : ∀ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (p.coeff kl.1 * x ^ kl.1) * (q.coeff kl.2 * x ^ kl.2) =
      (p.coeff kl.1 * q.coeff kl.2) * x ^ n := fun kl hkl => by
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    subst hkl
    rw [pow_add]
    ring
  rw [Finset.sum_congr rfl hsimpl, ← Finset.sum_mul, PowerSeries.coeff_mul]

lemma eval_x_one (x : R) (_hx : x.constantCoeff = 0) :
    eval_x_fun x 1 = 1 := by
  show letI := piTop; ∑' n, (1 : S).coeff n * x ^ n = 1
  let := piTop
  rw [tsum_eq_single 0 (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn, zero_mul])]
  simp [PowerSeries.coeff_one]

lemma eval_x_tsum_coeff (x : R) (_hx : x.constantCoeff = 0) (c : ℕ → R) :
    eval_x_fun x (letI := piTopS; ∑' n, CS (c n) * t ^ n) =
    (letI := piTop; ∑' n, c n * x ^ n) := by
  show letI := piTop; ∑' d, (letI := piTopS; ∑' n, CS (c n) * t ^ n).coeff d * x ^ d =
    ∑' n, c n * x ^ n
  let := piTop
  congr 1
  funext d
  rw [coeff_tsum_CS_mul_t_pow c d]

lemma eval_A (x : R) (hx : x.constantCoeff = 0) : letI := piTop;
    eval_x_fun x A_S =
    ∑' ℓ, (-x) ^ ℓ * PowerSeries.invOfUnit (P ℓ) 1 := by
  show letI := piTop; eval_x_fun x A_S = ∑' ℓ, (-x) ^ ℓ * PowerSeries.invOfUnit (P ℓ) 1
  rw [show A_S = (letI := piTopS; ∑' ℓ, CS (aCoeff ℓ) * t ^ ℓ) from rfl,
      eval_x_tsum_coeff x hx aCoeff]
  let := piTop
  refine tsum_congr fun ℓ => ?_
  simp only [aCoeff]
  set_option maxRecDepth 1024 in
  rw [show (-x) ^ ℓ = (-1 : R) ^ ℓ * x ^ ℓ from neg_one_mul x ▸ mul_pow (-1) x ℓ]
  ring

lemma eval_B (x : R) (hx : x.constantCoeff = 0) : letI := piTop;
    eval_x_fun x B_S = qPochhammerInf (-x) (q ^ 2) := by
  rw [show B_S = (letI := piTopS; ∑' k, CS (bCoeff k) * t ^ k) from rfl,
      eval_x_tsum_coeff x hx bCoeff]
  obtain ⟨y, hxy⟩ := PowerSeries.X_dvd_iff.mpr hx
  show letI := piTop; (∑' k, bCoeff k * x ^ k) = qPochhammerInf (-x) (q ^ 2)
  conv_rhs => rw [show (-x : R) = -y * q by rw [hxy]; ring]
  rw [euler_product y]
  let := piTop
  refine tsum_congr fun k => ?_
  simp only [bCoeff]
  rw [hxy]
  have h := exponent_simp y k
  set_option maxRecDepth 1024 in
  rw [show (-(-y * q)) ^ k = (y * q) ^ k by simp [neg_neg]] at h
  rw [show (PowerSeries.X * y) ^ k = (y * q) ^ k by show (q * y) ^ k = _; rw [mul_comm],
      show (q ^ 2) ^ k.choose 2 * PowerSeries.invOfUnit (P k) 1 * (y * q) ^ k =
        (y * q) ^ k * (q ^ 2) ^ k.choose 2 * PowerSeries.invOfUnit (P k) 1 by ring, h]

lemma euler_inverse (x : R) (hx : x.constantCoeff = 0) : letI := piTop;
    (∑' ℓ : ℕ, (-x) ^ ℓ *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) *
    qPochhammerInf (-x) (q ^ 2) = 1 := by
  have h := eval_x_mul x hx A_S B_S
  rw [AB_eq_one_in_S, eval_x_one x hx] at h
  rw [← eval_A x hx, ← eval_B x hx]
  exact h.symm

lemma factor_shift_eq (n k : ℕ) :
    (1 : R) - q ^ 2 * (q ^ 2) ^ (n + k) = 1 - (q ^ 2 * (q ^ 2) ^ k) * (q ^ 2) ^ n := by ring

lemma multipliable_factors : letI := piTop;
    Multipliable (fun n ↦ 1 - q ^ 2 * (q ^ 2) ^ n) := by
  let := piTop
  exact (factors_multipliable (-q) |>.congr (fun n => by simp [neg_neg]; ring))

lemma order_shifted_tendsto_top (k : ℕ) :
    Filter.Tendsto (fun n ↦ (q ^ 2 * (q ^ 2) ^ k * (q ^ 2) ^ n).order)
      Filter.atTop (nhds ⊤) := by
  apply tendsto_nhds_top_mono' (f := fun n => ((2 + 2 * k + 2 * n : ℕ) : ℕ∞))
  · exact (enat_add_two_mul_tendsto_top ((2 + 2 * k : ℕ) : ℕ∞)).congr
      (fun n => by push_cast; ring)
  · intro n
    show ((2 + 2 * k + 2 * n : ℕ) : ℕ∞) ≤ (q ^ 2 * (q ^ 2) ^ k * (q ^ 2) ^ n).order
    rw [show q ^ 2 * (q ^ 2) ^ k * (q ^ 2) ^ n = q ^ (2 + 2 * k + 2 * n) by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]]
    exact order_q_pow_ge _

lemma multipliable_shifted (k : ℕ) : letI := piTop;
    Multipliable (fun n ↦ 1 - (q ^ 2 * (q ^ 2) ^ k) * (q ^ 2) ^ n) := by
  let := piTop
  have key : Filter.Tendsto
      (fun n ↦ (-(q ^ 2 * (q ^ 2) ^ k * (q ^ 2) ^ n)).order) Filter.atTop (nhds ⊤) := by
    simp only [PowerSeries.order_neg]
    exact order_shifted_tendsto_top k
  simpa only [sub_eq_add_neg] using
    (PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top (R := LaurentPolynomial ℤ) key)

lemma tprod_split_eq (k : ℕ) : letI := piTop;
    (∏' n, (1 - q ^ 2 * (q ^ 2) ^ n)) =
    (∏ i ∈ Finset.range k, (1 - q ^ 2 * (q ^ 2) ^ i)) *
    (∏' n, (1 - (q ^ 2 * (q ^ 2) ^ k) * (q ^ 2) ^ n)) := by
  let := piTop
  have hT2 : T2Space R := PowerSeries.WithPiTopology.instT2Space _
  have hCM : ContinuousMul R := instIsTopologicalSemiringPiTop.toContinuousMul
  have hshift : Multipliable (fun n ↦ (1 : R) - q ^ 2 * (q ^ 2) ^ (n + k)) :=
    (multipliable_shifted k).congr (fun n ↦ (factor_shift_eq n k).symm)
  have key := @Multipliable.prod_mul_tprod_nat_mul' R _ _ hT2 hCM
    (f := fun n ↦ 1 - q ^ 2 * (q ^ 2) ^ n) (k := k) hshift
  exact key.symm.trans (congrArg (fun a : R => (∏ i ∈ Finset.range k, (1 - q ^ 2 * (q ^ 2) ^ i)) * a)
    (tprod_congr (fun n ↦ factor_shift_eq n k)))

lemma qPochhammerInf_split (k : ℕ) : letI := piTop;
    qPochhammerInf (q ^ 2) (q ^ 2) =
    qPoch (q ^ 2) (q ^ 2) k *
    qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) := by
  let := piTop
  rw [qPochhammerInf_eq_tprod _ _ multipliable_factors, tprod_split_eq k,
      qPochhammerInf_eq_tprod _ _ (multipliable_shifted k)]
  rfl

lemma per_term_simplify (x : R) (k : ℕ) : letI := piTop;
    qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) =
    q ^ (k ^ 2) * x ^ k *
      qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) := by
  let := piTop
  rw [qPochhammerInf_split k]
  calc qPoch (q ^ 2) (q ^ 2) k * qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) *
        (q ^ k ^ 2 * x ^ k * (qPoch (q ^ 2) (q ^ 2) k).invOfUnit 1)
      = q ^ k ^ 2 * x ^ k * qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) *
        (qPoch (q ^ 2) (q ^ 2) k * (qPoch (q ^ 2) (q ^ 2) k).invOfUnit 1) := by ring
    _ = _ := by rw [qPoch_mul_invOfUnit_cancel, mul_one]

lemma product_term_coeff_vanishes (x : R) (m k : ℕ) (hk : m < k) : letI := piTop;
    (qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m = 0 := by
  apply coeff_mul_eq_zero_of_order_gt
  right
  calc (m : ℕ∞) < k := by exact_mod_cast hk
    _ ≤ k ^ 2 := by exact_mod_cast Nat.le_self_pow (by omega) k
    _ ≤ _ := order_product_ge x k

lemma summable_mul_series (x : R) : letI := piTop;
    Summable fun k : ℕ => qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) := by
  let := piTop
  have := instIsTopologicalSemiringPiTop
  exact (series_summable x).mul_left _

lemma mul_tsum_eq_tsum_mul (x : R) : letI := piTop;
    (qPochhammerInf (q ^ 2) (q ^ 2) *
      (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R) =
    (∑' k : ℕ, qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R) := by
  let := piTop
  have := instIsTopologicalSemiringPiTop
  have : @T2Space R piTop := PowerSeries.WithPiTopology.instT2Space _
  exact ((series_summable x).tsum_mul_left _).symm

lemma rhs_eq_finite_sum (x : R) (m : ℕ) : letI := piTop;
    (∑' k : ℕ, qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m =
    ∑ k ∈ Finset.range (m + 1),
      (qPochhammerInf (q ^ 2) (q ^ 2) *
        (q ^ (k ^ 2) * x ^ k *
          PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m := by
  let := piTop
  have hcomm := (summable_mul_series x).map_tsum
    (PowerSeries.coeff m : R →ₗ[_] _).toAddMonoidHom
    (PowerSeries.WithPiTopology.continuous_coeff _ m)
  simp only [LinearMap.toAddMonoidHom_coe] at hcomm
  rw [hcomm]
  exact tsum_eq_sum (fun k hk => product_term_coeff_vanishes x m k
    (by simp only [Finset.mem_range, not_lt] at hk; omega))

lemma lhs_eq_finite_sum (x : R) (m : ℕ) : letI := piTop;
    (qPochhammerInf (q ^ 2) (q ^ 2) *
      (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m =
    ∑ k ∈ Finset.range (m + 1),
      (qPochhammerInf (q ^ 2) (q ^ 2) *
        (q ^ (k ^ 2) * x ^ k *
          PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m := by
  rw [mul_tsum_eq_tsum_mul x]
  exact rhs_eq_finite_sum x m

lemma distribute_mul_tsum_coeff (x : R) (m : ℕ) : letI := piTop;
    (qPochhammerInf (q ^ 2) (q ^ 2) *
      (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m =
    (∑' k : ℕ, qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m := by
  rw [lhs_eq_finite_sum, rhs_eq_finite_sum]

lemma tsum_coeff_congr_of_per_term (x : R) (m : ℕ) : letI := piTop;
    (∑' k : ℕ, qPochhammerInf (q ^ 2) (q ^ 2) *
      (q ^ (k ^ 2) * x ^ k *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) k) 1) : R).coeff m =
    (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
      qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) : R).coeff m := by
  let := piTop
  congr 1
  exact tsum_congr (fun k => per_term_simplify x k)

lemma product_sum_expansion_coeff (x : R) (m : ℕ) : letI := piTop;
    (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-x * q) (q ^ 2) : R).coeff m =
    (∑' k : ℕ, q ^ (k ^ 2) * x ^ k *
      qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) : R).coeff m := by
  let := piTop
  rw [euler_product x, distribute_mul_tsum_coeff x m]
  exact tsum_coeff_congr_of_per_term x m

lemma product_sum_expansion (x : R) : letI := piTop;
    qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-x * q) (q ^ 2) =
    ∑' k : ℕ, q ^ (k ^ 2) * x ^ k * qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) :=
  PowerSeries.ext fun m => product_sum_expansion_coeff x m

lemma extract_sign (k ℓ : ℕ) :
    (-q ^ (2 * k + 1)) ^ ℓ = (-1) ^ ℓ * q ^ (ℓ * (2 * k + 1)) := by
  rw [show (-q ^ (2 * k + 1) : R) = (-1 : R) * q ^ (2 * k + 1) by ring_nf, mul_pow,
      show (q ^ (2 * k + 1)) ^ ℓ = q ^ (ℓ * (2 * k + 1)) by rw [← pow_mul]; ring_nf]

lemma expand_shifted_product (k : ℕ) : letI := piTop;
    qPochhammerInf (q ^ 2 * (q ^ 2) ^ k) (q ^ 2) =
    ∑' ℓ : ℕ, (-1) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 := by
  let := piTop
  rw [show q ^ 2 * (q ^ 2) ^ k = q ^ (2 + 2 * k) by ring,
      show q ^ (2 + 2 * k) = -(-q ^ (2 * k + 1)) * q by
        simp only [neg_neg]; rw [show (2 + 2 * k : ℕ) = 2 * k + 1 + 1 by omega, pow_succ],
      euler_product (-q ^ (2 * k + 1))]
  exact tsum_congr fun ℓ => by
    rw [extract_sign, show q ^ (ℓ ^ 2) * ((-1 : R) ^ ℓ * q ^ (ℓ * (2 * k + 1))) =
        (-1) ^ ℓ * (q ^ (ℓ ^ 2) * q ^ (ℓ * (2 * k + 1))) by ring, ← pow_add]
    congr 1
    ring

lemma a_pow_eq_C_T (k : ℕ) :
    (a : R) ^ k = PowerSeries.C (LaurentPolynomial.T (k : ℤ)) := by
  calc (a : R) ^ k
      = (PowerSeries.C (LaurentPolynomial.T 1) : R) ^ k := rfl
    _ = PowerSeries.C ((LaurentPolynomial.T 1) ^ k) := by rw [map_pow]
    _ = _ := by rw [LaurentPolynomial.T_pow]; simp

lemma summand_term_eq (k ℓ : ℕ) :
    q ^ (k ^ 2) * PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * q ^ ((k + ℓ) ^ 2 + ℓ)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 := by
  rw [show q ^ (k ^ 2) * PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
      PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * (q ^ (k ^ 2) * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ))) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 by ring_nf,
    show q ^ (k ^ 2) * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) = q ^ ((k + ℓ) ^ 2 + ℓ) by
      rw [← pow_add]
      congr 1
      ring]

lemma term_eq (k ℓ : ℕ) :
    (-1 : R) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 =
    q ^ (ℓ ^ 2) * (-(q ^ (1 + 2 * k))) ^ ℓ *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 := by
  have : ℓ ^ 2 + (1 + 2 * k) * ℓ = ℓ ^ 2 + ℓ + 2 * k * ℓ := by nlinarith
  have : (q : R) ^ (ℓ ^ 2) * (-(q : R) ^ (1 + 2 * k)) ^ ℓ =
      (-1 : R) ^ ℓ * (q : R) ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) := by rw [← this]; ring
  simp_all

lemma inner_series_summable (k : ℕ) :
    letI := piTop
    Summable fun ℓ : ℕ => (-1 : R) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 := by
  let := piTop
  exact (series_summable (-(q ^ (1 + 2 * k))) |>.congr (fun ℓ => (term_eq k ℓ).symm))

noncomputable abbrev piUnif : UniformSpace R :=
  PowerSeries.WithPiTopology.instUniformSpace (LaurentPolynomial ℤ)

lemma distribute_into_tsum (k : ℕ) : letI := piTop;
    q ^ (k ^ 2) * PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      (∑' ℓ : ℕ, (-1 : R) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    ∑' ℓ : ℕ,
      q ^ (k ^ 2) * PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) := by
  let := piTop
  have : T3Space R := piTop_T3
  have : IsTopologicalSemiring R := instIsTopologicalSemiringPiTop
  rw [(inner_series_summable k).tsum_mul_left]

lemma summand_rewrite (k : ℕ) : letI := piTop;
    q ^ (k ^ 2) * a ^ k *
      (∑' ℓ : ℕ, (-1) ^ ℓ * q ^ (ℓ ^ 2 + ℓ + 2 * k * ℓ) *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    ∑' ℓ : ℕ,
      PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * q ^ ((k + ℓ) ^ 2 + ℓ)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 := by
  let := piTop
  rw [a_pow_eq_C_T, distribute_into_tsum]
  exact tsum_congr fun ℓ => summand_term_eq k ℓ

lemma support_finset_bound (d : ℕ) :
    ∃ (S : Finset (ℕ × ℕ)), ∀ (k ℓ : ℕ),
      ((k + ℓ) ^ 2 + ℓ : ℕ) ≤ d → (k, ℓ) ∈ S :=
  ⟨Finset.range (d + 1) ×ˢ Finset.range (d + 1), fun k ℓ h => by
    simp only [Finset.mem_product, Finset.mem_range]
    constructor <;> nlinarith [Nat.zero_le k, Nat.zero_le ℓ]⟩

lemma isUnit_C_T (k : ℤ) : IsUnit (PowerSeries.C (LaurentPolynomial.T k) : R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]
  exact LaurentPolynomial.isUnit_T k

lemma order_summand_ge (k ℓ : ℕ) :
    ((k + ℓ) ^ 2 + ℓ : ℕ∞) ≤
      (PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
       ((-1 : R) ^ ℓ * q ^ ((k + ℓ) ^ 2 + ℓ)) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1).order := by
  calc ((k + ℓ) ^ 2 + ℓ : ℕ∞)
      ≤ 0 + (0 + (q ^ ((k + ℓ) ^ 2 + ℓ) : R).order) := by simp
    _ ≤ (PowerSeries.C (LaurentPolynomial.T (k : ℤ)) : R).order +
        (((-1 : R) ^ ℓ).order + (q ^ ((k + ℓ) ^ 2 + ℓ) : R).order) := by
          rw [PowerSeries.order_zero_of_unit (isUnit_C_T k),
              PowerSeries.order_zero_of_unit (IsUnit.pow ℓ (isUnit_one (M:=R)).neg)]
    _ ≤ _ := le_trans (by gcongr; exact PowerSeries.order_mul_ge _ _)
        (le_trans (PowerSeries.order_mul_ge _ _)
          (le_trans (le_add_of_nonneg_right (zero_le)) (PowerSeries.le_order_mul ..)))

lemma coeff_summand_vanishes (k ℓ d : ℕ) (h : d < (k + ℓ) ^ 2 + ℓ) :
    (PowerSeries.coeff d)
      (PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
       ((-1 : R) ^ ℓ * q ^ ((k + ℓ) ^ 2 + ℓ)) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) = 0 := by
  apply PowerSeries.coeff_of_lt_order
  exact Nat.cast_lt.mpr h |>.trans_le (order_summand_ge k ℓ)

lemma coeff_function_summable (d : ℕ) :
    Summable (fun (p : ℕ × ℕ) =>
      (PowerSeries.coeff d)
        (PowerSeries.C (LaurentPolynomial.T (p.1 : ℤ)) *
         ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
         PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1)) := by
  obtain ⟨S, hS⟩ := support_finset_bound d
  exact summable_of_ne_finset_zero (s := S) fun ⟨k, ℓ⟩ hkl =>
    coeff_summand_vanishes k ℓ d (by contrapose! hkl; exact hS k ℓ hkl)

lemma summable_F : letI := piUnif;
    Summable (fun p : ℕ × ℕ =>
      PowerSeries.C (LaurentPolynomial.T (p.1 : ℤ)) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff (LaurentPolynomial ℤ)]
  exact coeff_function_summable

lemma sum_interchange : letI := piTop;
    (∑' k : ℕ, ∑' ℓ : ℕ,
      PowerSeries.C (LaurentPolynomial.T (k : ℤ)) *
      ((-1 : R) ^ ℓ * q ^ ((k + ℓ) ^ 2 + ℓ)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    ∑' p : ℕ × ℕ,
      PowerSeries.C (LaurentPolynomial.T (p.1 : ℤ)) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1 := by
  let : UniformSpace R := piUnif
  have : IsUniformAddGroup R := PowerSeries.WithPiTopology.instIsUniformAddGroup _
  have : CompleteSpace R := PowerSeries.WithPiTopology.instCompleteSpace _
  have : T0Space R := PowerSeries.WithPiTopology.instT0Space _
  exact summable_F.tsum_prod.symm

lemma double_sum_expansion : letI := piTop;
    qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q * a) (q ^ 2) =
    ∑' p : ℕ × ℕ,
      PowerSeries.C (LaurentPolynomial.T (p.1 : ℤ)) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1 := by
  rw [show (-q * a : R) = -a * q by ring, product_sum_expansion a]
  simp_rw [expand_shifted_product]
  let := piTop
  rw [tsum_congr (fun k => summand_rewrite k), sum_interchange]

lemma constantCoeff_q_mul_aI : (q * aI : R).constantCoeff = 0 := by
  rw [map_mul, show (q : R).constantCoeff = 0 from PowerSeries.constantCoeff_X, zero_mul]

noncomputable def F (p : ℤ × ℕ) : R :=
  PowerSeries.C (LaurentPolynomial.T p.1) *
  ((-1 : R) ^ p.2 * q ^ ((p.1 + ↑p.2).natAbs ^ 2 + p.2)) *
  PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1

noncomputable def G (p : ℕ × ℕ) : R :=
  PowerSeries.C (LaurentPolynomial.T (↑p.1)) *
  ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
  PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1

private abbrev N_exp (j ℓ : ℕ) : ℕ := (-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ
private noncomputable abbrev S_hahn := HahnSeries ℤ (LaurentPolynomial ℤ)
private noncomputable def ι_hahn : R →+* S_hahn := HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ)
private noncomputable def Q₀ : S_hahn := HahnSeries.single (2 : ℤ) (1 : LaurentPolynomial ℤ)
private noncomputable def A_hahn (j : ℕ) : S_hahn :=
  HahnSeries.single ((-2 * ↑j : ℤ)) (1 : LaurentPolynomial ℤ)
private noncomputable def V (ℓ : ℕ) : S_hahn :=
  ι_hahn (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1)
private noncomputable def E_coeff (A : S_hahn) (b : ℤ) : LaurentPolynomial ℤ :=
  ∑ᶠ ℓ : ℕ, ((-A) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff b

noncomputable def negReindex : ℕ × ℕ ≃ {p : ℤ × ℕ // ¬(0 ≤ p.1)} where
  toFun p := ⟨(-(↑p.1 + 1), p.2), by omega⟩
  invFun p := ((-(p.1.1 : ℤ) - 1).toNat, p.1.2)
  left_inv := by
    intro ⟨j, ℓ⟩
    simp [Int.toNat_natCast]
  right_inv := by
    intro ⟨⟨z, ℓ⟩, hz⟩
    push Not at hz
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, trivial⟩

lemma order_first_factor_ge (m : ℤ) :
    (m.natAbs ^ 2 : ℕ∞) ≤
      (PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2 : R).order := by
  calc (m.natAbs ^ 2 : ℕ∞)
      ≤ 0 + (q ^ m.natAbs ^ 2 : R).order := by simp
    _ ≤ _ := by
      rw [← PowerSeries.order_zero_of_unit (isUnit_C_T m)]
      exact PowerSeries.le_order_mul ..

lemma coeff_C_T_mul_q_pow_eq_zero (d : ℕ) (m : ℤ) (hm : d < m.natAbs ^ 2) :
    (PowerSeries.coeff d) (PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2) = 0 := by
  apply PowerSeries.coeff_of_lt_order
  calc (↑d : ℕ∞) < ↑(m.natAbs ^ 2) := by exact_mod_cast hm
    _ ≤ (PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2 : R).order :=
        order_first_factor_ge m

lemma finite_natAbs_sq_le (d : ℕ) :
    {m : ℤ | m.natAbs ^ 2 ≤ d}.Finite :=
  (Set.finite_Icc (-(d : ℤ)) (d : ℤ)).subset fun m (hm : m.natAbs ^ 2 ≤ d) => by
    have habs : m.natAbs ≤ d := by nlinarith [Nat.le_self_pow (n := 2) (by omega) m.natAbs]
    constructor <;> (rcases abs_cases m with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)

lemma coeff_rhs_finite_support (d : ℕ) :
    (Function.support (fun m : ℤ =>
      (PowerSeries.coeff d) (PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2))).Finite :=
  (finite_natAbs_sq_le d).subset fun m hm => by
    simp only [Set.mem_ofPred_eq]
    by_contra h
    push Not at h
    exact hm (coeff_C_T_mul_q_pow_eq_zero d m h)

lemma summable_rhs_terms : letI := piTop;
    Summable (fun m : ℤ => PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2) := by
  let := piTop
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  exact fun d => summable_of_hasFiniteSupport (coeff_rhs_finite_support d)

lemma order_neg_q_aI_pow_ge (ℓ : ℕ) :
    (ℓ : ℕ∞) ≤ ((-(q * aI)) ^ ℓ : R).order := by
  calc (ℓ : ℕ∞) = ℓ • (1 : ℕ∞) := (nsmul_one ℓ).symm
    _ ≤ ℓ • ((-(q * aI) : R).order) := by
        apply nsmul_le_nsmul_right
        rw [Order.one_le_iff_ne_zero, PowerSeries.order_neg,
            PowerSeries.order_ne_zero_iff_constCoeff_eq_zero]
        exact constantCoeff_q_mul_aI
    _ ≤ ((-(q * aI)) ^ ℓ : R).order := PowerSeries.le_order_pow _ _

lemma order_E_term_ge_1 (ℓ : ℕ) :
    (ℓ : ℕ∞) ≤ ((-(q * aI)) ^ ℓ *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1).order :=
  le_trans
    (le_trans (by rw [add_zero]) (add_le_add (order_neg_q_aI_pow_ge ℓ) (zero_le)))
    (PowerSeries.order_mul_ge _ _)

lemma summable_E_terms : letI := piTop;
    Summable (fun ℓ : ℕ => (-(q * aI)) ^ ℓ *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) :=
  PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _
    (tendsto_nhds_top_mono' tendsto_natCast_enat_atTop order_E_term_ge_1)

lemma order_product_term_ge (m : ℤ) (ℓ : ℕ) :
    (m.natAbs ^ 2 + ℓ : ℕ∞) ≤
      ((PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2) *
       ((-(q * aI)) ^ ℓ * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1)).order := by
  calc (m.natAbs ^ 2 + ℓ : ℕ∞)
      = (m.natAbs ^ 2 : ℕ∞) + (ℓ : ℕ∞) := by norm_cast
    _ ≤ (PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2 : R).order +
        ((-(q * aI)) ^ ℓ * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 : R).order :=
        add_le_add (order_first_factor_ge m) (order_E_term_ge_1 ℓ)
    _ ≤ _ := PowerSeries.order_mul_ge _ _

lemma finite_support_set (d : ℕ) :
    Set.Finite {p : ℤ × ℕ | p.1.natAbs ^ 2 + p.2 ≤ d} := by
  apply ((Set.finite_Icc (-d : ℤ) d).prod (Set.finite_Iic d)).subset
  rintro ⟨m, ℓ⟩ (h : m.natAbs ^ 2 + ℓ ≤ d)
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
  have habs : m.natAbs ≤ d := by nlinarith
  have ha : |m| ≤ (d:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast habs
  exact ⟨abs_le.mp ha,by omega⟩

lemma summable_product_terms : letI := piTop;
    Summable (fun p : ℤ × ℕ =>
      (PowerSeries.C (LaurentPolynomial.T p.1) * q ^ p.1.natAbs ^ 2) *
      ((-(q * aI)) ^ p.2 *
        PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1)) := by
  change @Summable R (ℤ × ℕ) _ piTop _ _
  rw [show piTop = PowerSeries.WithPiTopology.instTopologicalSpace (LaurentPolynomial ℤ) from rfl,
    PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  apply summable_of_hasFiniteSupport
  apply (finite_support_set d).subset
  rintro ⟨m,ℓ⟩ hmem
  change m.natAbs^2+ℓ ≤ d
  by_contra! h
  have hh : (d : ℕ∞) < (m.natAbs^2 + ℓ : ℕ∞) := by exact_mod_cast h
  exact hmem (PowerSeries.coeff_of_lt_order _ (hh.trans_le (order_product_term_ge m ℓ)))

lemma summand_rhs_E_eq (m : ℤ) (ℓ : ℕ) :
    (PowerSeries.C (LaurentPolynomial.T m) * q ^ m.natAbs ^ 2) *
    ((-(q * aI)) ^ ℓ * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    PowerSeries.C (LaurentPolynomial.T (m - ↑ℓ)) *
    ((-1 : R) ^ ℓ * q ^ (m.natAbs ^ 2 + ℓ)) *
    PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 := by
  have h1 : (-(q * aI)) ^ ℓ = (-1 : R) ^ ℓ * q ^ ℓ *
      PowerSeries.C (LaurentPolynomial.T (-(ℓ : ℤ))) := by
    calc (-(q * aI)) ^ ℓ
        = (-1) ^ ℓ * (q ^ ℓ * aI ^ ℓ) := by rw [neg_pow, mul_pow]
      _ = (-1) ^ ℓ * (q ^ ℓ * PowerSeries.C (LaurentPolynomial.T (-1) ^ ℓ)) := by rw [map_pow]
      _ = _ := by rw [LaurentPolynomial.T_pow]; ring_nf
  have h2 : (PowerSeries.C (R := LaurentPolynomial ℤ)) (LaurentPolynomial.T m) *
      (PowerSeries.C (R := LaurentPolynomial ℤ)) (LaurentPolynomial.T (-(ℓ : ℤ))) =
      (PowerSeries.C (R := LaurentPolynomial ℤ)) (LaurentPolynomial.T (m - ↑ℓ)) := by
    rw [← map_mul, ← LaurentPolynomial.T_add]
    ring_nf
  rw [h1, pow_add, ← h2]
  ring

lemma rhs_product_eq_double_sum_over_Z : letI := piTop;
    rhs * (∑' ℓ : ℕ, (-(q * aI)) ^ ℓ *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    (∑' p : ℤ × ℕ,
      PowerSeries.C (LaurentPolynomial.T (p.1 - ↑p.2)) *
      ((-1 : R) ^ p.2 * q ^ (p.1.natAbs ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) := by
  let := piTop
  have := piTop_T3
  have := instIsTopologicalSemiringPiTop
  show rhs * _ = _
  unfold rhs
  rw [summable_rhs_terms.tsum_mul_tsum summable_E_terms summable_product_terms]
  exact tsum_congr (fun p => summand_rhs_E_eq p.1 p.2)

noncomputable def reindexEquiv : ℤ × ℕ ≃ ℤ × ℕ where
  toFun p := (p.1 - ↑p.2, p.2)
  invFun p := (p.1 + ↑p.2, p.2)
  left_inv p := by simp [sub_add_cancel]
  right_inv p := by simp [add_sub_cancel_right]

private noncomputable def g : letI := piTop; ℤ × ℕ → R := fun p =>
  PowerSeries.C (LaurentPolynomial.T p.1) *
    ((-1 : R) ^ p.2 * q ^ ((p.1 + ↑p.2).natAbs ^ 2 + p.2)) *
    PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1

lemma lhs_eq_g_comp_reindex (p : ℤ × ℕ) :
    letI := piTop;
    (PowerSeries.C (LaurentPolynomial.T (p.1 - ↑p.2)) *
      ((-1 : R) ^ p.2 * q ^ (p.1.natAbs ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) =
    g (reindexEquiv p) := by
  grind only [= g.eq_def, = reindexEquiv.eq_def, = Equiv.coe_fn_mk]

lemma reindex_Z_sum : letI := piTop;
    (∑' p : ℤ × ℕ,
      PowerSeries.C (LaurentPolynomial.T (p.1 - ↑p.2)) *
      ((-1 : R) ^ p.2 * q ^ (p.1.natAbs ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) =
    (∑' p : ℤ × ℕ,
      PowerSeries.C (LaurentPolynomial.T p.1) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + ↑p.2).natAbs ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) := by
  simp_rw [lhs_eq_g_comp_reindex]
  have := @Equiv.tsum_eq R _ _ _ piTop reindexEquiv g
  exact this

lemma order_F_ge (z : ℤ) (ℓ : ℕ) :
    ((z + ↑ℓ).natAbs ^ 2 + ℓ : ℕ∞) ≤ (F (z, ℓ)).order := by
  set m := (z + ↑ℓ).natAbs ^ 2 + ℓ
  calc (m : ℕ∞) ≤ (q ^ m : R).order := order_q_pow_ge m
    _ ≤ ((-1 : R) ^ ℓ * q ^ m).order := le_trans le_add_self (PowerSeries.order_mul_ge _ _)
    _ ≤ (PowerSeries.C (LaurentPolynomial.T z) *
        ((-1 : R) ^ ℓ * q ^ m)).order := le_trans le_add_self (PowerSeries.order_mul_ge _ _)
    _ ≤ _ := le_trans (le_add_of_nonneg_right (zero_le)) (PowerSeries.order_mul_ge _ _)

lemma natAbs_sq_add_tendsto_top (j : ℕ) :
    Filter.Tendsto (fun ℓ : ℕ => ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ : ℕ∞))
      Filter.atTop (nhds ⊤) :=
  tendsto_nhds_top_mono' tendsto_natCast_enat_atTop fun ℓ =>
    show (ℓ : ℕ∞) ≤ _ by exact_mod_cast show ℓ ≤ (-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ by omega

lemma order_F_neg_tendsto_top (j : ℕ) :
    Filter.Tendsto (fun ℓ : ℕ => (F (-(↑j + 1), ℓ)).order)
      Filter.atTop (nhds ⊤) :=
  tendsto_nhds_top_mono' (natAbs_sq_add_tendsto_top j) fun ℓ =>
    by dsimp only; exact_mod_cast order_F_ge (-(↑j + 1)) ℓ

lemma inner_sum_summable (j : ℕ) : letI := piTop;
    Summable (fun ℓ : ℕ => F (-(↑j + 1), ℓ)) :=
  PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _
    (order_F_neg_tendsto_top j)

lemma finite_neg_support_set (d : ℕ) :
    Set.Finite {p : ℕ × ℕ | (-(↑p.1 + 1 : ℤ) + ↑p.2).natAbs ^ 2 + p.2 ≤ d} := by
  rw [show {p : ℕ × ℕ | (-(↑p.1 + 1 : ℤ) + ↑p.2).natAbs ^ 2 + p.2 ≤ d} =
      (fun p : ℕ × ℕ => (-(↑p.1 + 1 : ℤ) + ↑p.2, p.2)) ⁻¹'
        {p : ℤ × ℕ | p.1.natAbs ^ 2 + p.2 ≤ d} by ext ⟨j, ℓ⟩; simp]
  exact (finite_support_set d).preimage (fun ⟨j₁, ℓ₁⟩ _ ⟨j₂, ℓ₂⟩ _ h => by
    simp at h; ext <;> omega)

lemma order_G_term_ge (j ℓ : ℕ) :
    (N_exp j ℓ : ℕ∞) ≤
    ((-1 : R) ^ ℓ * q ^ N_exp j ℓ *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1).order := by
  calc (N_exp j ℓ : ℕ∞)
      = 0 + ↑(N_exp j ℓ) := by simp
    _ ≤ ((-1 : R) ^ ℓ).order + (q ^ N_exp j ℓ).order := by
        gcongr
        · exact le_of_eq (PowerSeries.order_zero_of_unit (isUnit_neg_one.pow ℓ)).symm
        · exact order_q_pow_ge _
    _ ≤ ((-1 : R) ^ ℓ * q ^ N_exp j ℓ).order := PowerSeries.le_order_mul _ _
    _ ≤ _ := le_trans (le_add_of_nonneg_right (zero_le)) (PowerSeries.le_order_mul _ _)

lemma G_summable (j : ℕ) : letI := piTop;
    Summable (fun ℓ : ℕ =>
      (-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) := by
  let := piTop
  exact PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _
    (tendsto_nhds_top_mono' (natAbs_sq_add_tendsto_top j) (order_G_term_ge j))

lemma coeff_G_vanishes_of_lt (j ℓ d : ℕ) (h : d < N_exp j ℓ) :
    (PowerSeries.coeff d)
      ((-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) = 0 :=
  PowerSeries.coeff_of_lt_order d (lt_of_lt_of_le (by exact_mod_cast h) (order_G_term_ge j ℓ))

lemma coeff_G_support_finite (j d : ℕ) :
    (Function.support fun ℓ : ℕ =>
      (PowerSeries.coeff d)
        ((-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
         PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1)).Finite := by
  apply (Set.finite_Iio (d + 1)).subset
  intro ℓ hℓ
  simp only [Set.mem_Iio]
  by_contra h_le
  push Not at h_le
  exact hℓ (coeff_G_vanishes_of_lt j ℓ d
    (lt_of_lt_of_le d.lt_succ_self (le_trans h_le (Nat.le_add_left ℓ _))))

lemma coeff_tsum_G_eq_finsum (j d : ℕ) : letI := piTop;
    (PowerSeries.coeff d) (∑' ℓ : ℕ,
      (-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    ∑ᶠ ℓ : ℕ, (PowerSeries.coeff d)
      ((-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) := by
  let := piTop
  rw [Summable.map_tsum (G_summable j) (PowerSeries.coeff d)
    (PowerSeries.WithPiTopology.continuous_coeff (LaurentPolynomial ℤ) d)]
  exact tsum_eq_finsum (coeff_G_support_finite j d)

lemma ι_neg_one_pow (ℓ : ℕ) :
    ι_hahn ((-1 : R) ^ ℓ) = HahnSeries.single (0 : ℤ) ((-1 : LaurentPolynomial ℤ) ^ ℓ) := by
  rw [map_pow, map_neg, map_one]

  rw [show (-1 : S_hahn) = HahnSeries.single (0 : ℤ) (-1 : LaurentPolynomial ℤ) by
    rw [← HahnSeries.C_apply]
    simp]
  rw [HahnSeries.single_pow, smul_zero]

lemma qPoch_last_factor_eq (ℓ : ℕ) :
    (1 : R) - q ^ 2 * (q ^ 2) ^ ℓ = 1 - q ^ (2 * (↑ℓ + 1)) := by
  rw [pow_mul, pow_succ' (q^2) ℓ]

lemma invOfUnit_factor (ℓ : ℕ) :
    PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1 =
    PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) (ℓ + 1)) 1 *
      (1 - q ^ (2 * (↑ℓ + 1))) := by
  have hcc : ∀ m, PowerSeries.constantCoeff (qPoch (q ^ 2) (q ^ 2) m : R) =
      ↑(1 : (LaurentPolynomial ℤ)ˣ) := fun m => by simp [constantCoeff_qPoch_eq_one]
  apply (isUnit_qPoch ℓ).mul_right_cancel
  rw [mul_comm (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) _,
      PowerSeries.mul_invOfUnit _ _ (hcc ℓ), mul_assoc]
  conv_rhs => rw [← qPoch_last_factor_eq]
  rw [mul_comm (1 - q ^ 2 * (q ^ 2) ^ ℓ) _, ← qPoch_succ', PowerSeries.invOfUnit_mul _ _ (hcc (ℓ + 1))]

lemma ι_factor_eq (ℓ : ℕ) :
    ι_hahn (1 - q ^ (2 * (↑ℓ + 1))) = 1 - Q₀ ^ (ℓ + 1) := by
  rw [map_sub, map_one]
  congr 1
  show (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ)) (PowerSeries.X ^ (2 * (↑ℓ + 1))) = _
  rw [HahnSeries.ofPowerSeries_X_pow, show Q₀ = HahnSeries.single (2 : ℤ) 1 from rfl,
    HahnSeries.single_pow]
  simp [add_mul, mul_comm]

lemma V_recurrence (ℓ : ℕ) :
    V ℓ = V (ℓ + 1) * (1 - Q₀ ^ (ℓ + 1)) := by
  show ι_hahn (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    ι_hahn (PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) (ℓ + 1)) 1) * (1 - Q₀ ^ (ℓ + 1))
  rw [invOfUnit_factor ℓ, map_mul, ι_factor_eq]

theorem neg_A_Q₀_pow (j ℓ : ℕ) :
    (-(A_hahn j * Q₀)) ^ ℓ = (-A_hahn j) ^ ℓ * Q₀ ^ ℓ := by ring

lemma coeff_A_hahn_mul (j : ℕ) (F_arg : S_hahn) (b : ℤ) :
    (A_hahn j * F_arg).coeff b = F_arg.coeff (b + 2 * ↑j) := by
  unfold A_hahn
  conv_lhs => rw [show b = (b + 2 * ↑j) + (-2 * ↑j) by ring]
  rw [HahnSeries.coeff_single_mul_add]
  simp

lemma neg_A_pow_mul_Q₀_pow_eq_single (j ℓ : ℕ) :
    (-A_hahn j) ^ ℓ * Q₀ ^ (ℓ.choose 2) =
    HahnSeries.single (-2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2) : ℤ) ((-1 : LaurentPolynomial ℤ) ^ ℓ) := by
  simp only [A_hahn, Q₀, ← HahnSeries.single_neg]
  rw [HahnSeries.single_pow, HahnSeries.single_pow, HahnSeries.single_mul_single]
  simp [mul_comm, mul_left_comm]

lemma pointwise_telescope (j ℓ : ℕ) :
    (-A_hahn j) ^ (ℓ + 1) * Q₀ ^ ((ℓ + 1).choose 2) * V (ℓ + 1) =
    (-(A_hahn j * Q₀)) ^ (ℓ + 1) * Q₀ ^ ((ℓ + 1).choose 2) * V (ℓ + 1) -
    A_hahn j * ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ) := by
  rw [neg_A_Q₀_pow j (ℓ + 1), neg_A_Q₀_pow j ℓ,
    show (ℓ + 1).choose 2 = ℓ.choose 2 + ℓ from by simp [Nat.choose_succ_succ, add_comm],
    pow_add, V_recurrence ℓ]
  ring

lemma V_coeff_neg_eq_zero (ℓ : ℕ) (d : ℤ) (hd : d < 0) :
    (V ℓ).coeff d = 0 := by
  simp only [V, ι_hahn, HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_of_notMem_range (by simp_all)

lemma expr_ge_ell_of_large (j ℓ : ℕ) (hℓ : 2 * j + 2 ≤ ℓ) :
    (ℓ : ℤ) ≤ -2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2) := by
  have hge : 1 ≤ ℓ := by omega
  have hdvd : 2 ∣ ℓ * (ℓ - 1) := by
    rcases Nat.even_or_odd ℓ with ⟨k, hk⟩ | ⟨k, hk⟩ <;> simp [hk] <;> ring_nf <;> omega
  have h₂ : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
    have := Nat.choose_two_right ℓ
    omega
  zify [hge] at h₂
  nlinarith

lemma finite_exponent_le (j : ℕ) (b : ℤ) :
    {ℓ : ℕ | -2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2) ≤ b}.Finite := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ ℓ : ℕ, N ≤ ℓ → b < -2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2) :=
    ⟨(b.toNat + 1) + (2 * j + 2), fun ℓ hℓ =>
      lt_of_lt_of_le (by omega) (expr_ge_ell_of_large j ℓ (by omega))⟩
  exact (Set.finite_lt_nat N).subset fun ℓ hℓ => by
    simp only [Set.mem_ofPred_eq] at hℓ ⊢; by_contra h; push Not at h
    exact not_lt.mpr hℓ (hN ℓ h)

lemma coeff_monomial_mul_V (j ℓ : ℕ) (b : ℤ) :
    ((-A_hahn j) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff b =
    (-1 : LaurentPolynomial ℤ) ^ ℓ * (V ℓ).coeff (b - (-2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2))) := by
  set e := -2 * (j : ℤ) * ↑ℓ + 2 * ↑(ℓ.choose 2)
  rw [neg_A_pow_mul_Q₀_pow_eq_single]
  conv_lhs => rw [show b = (b - e) + e by ring]
  exact HahnSeries.coeff_single_mul_add

lemma T_finite_support (j : ℕ) (b : ℤ) :
    (Function.support (fun ℓ : ℕ ↦ ((-A_hahn j) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff b)).Finite :=
  (finite_exponent_le j b).subset fun ℓ hℓ => by
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hℓ ⊢; by_contra h; push Not at h
    exact hℓ (by rw [coeff_monomial_mul_V, V_coeff_neg_eq_zero ℓ _ (by omega), mul_zero])

lemma neg_A_pow_mul_Q₀_pow_eq_single_general (j ℓ n : ℕ) :
    (-A_hahn j) ^ ℓ * Q₀ ^ n =
    HahnSeries.single (-2 * ↑j * ↑ℓ + 2 * ↑n : ℤ) ((-1 : LaurentPolynomial ℤ) ^ ℓ) := by
  simp only [A_hahn, Q₀, ← HahnSeries.single_neg]
  rw [HahnSeries.single_pow, HahnSeries.single_pow, HahnSeries.single_mul_single]
  simp [mul_comm, mul_left_comm]

lemma coeff_single_mul_general (e : ℤ) (c : LaurentPolynomial ℤ) (f : S_hahn) (b : ℤ) :
    (HahnSeries.single e c * f).coeff b = c * f.coeff (b - e) := by
  simpa using @HahnSeries.coeff_single_mul_add ℤ (LaurentPolynomial ℤ) _ _ _ _ c f (b - e) e

lemma W_term_coeff_eq (j ℓ : ℕ) (b : ℤ) :
    ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff b =
    (-1 : LaurentPolynomial ℤ) ^ ℓ *
      (V ℓ).coeff (b - (-2 * ↑j * ↑ℓ + 2 * ↑(ℓ + ℓ.choose 2))) := by
  rw [neg_A_Q₀_pow, mul_assoc ((-A_hahn j) ^ ℓ), ← pow_add,
    neg_A_pow_mul_Q₀_pow_eq_single_general, coeff_single_mul_general]

lemma W_finite_support (j : ℕ) (b : ℤ) :
    (Function.support (fun ℓ : ℕ ↦ ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff b)).Finite :=
  (finite_exponent_le j b).subset fun ℓ hℓ => by
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hℓ ⊢; by_contra h; push Not at h
    exact hℓ (by rw [W_term_coeff_eq, V_coeff_neg_eq_zero ℓ _ (by
      have : (ℓ.choose 2 : ℤ) ≤ ↑(ℓ + ℓ.choose 2) := by exact_mod_cast Nat.le_add_left _ _
      linarith), mul_zero])

lemma AW_finite_support (j : ℕ) (b : ℤ) :
    (Function.support (fun ℓ : ℕ ↦ (A_hahn j * ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ)).coeff b)).Finite :=
  (W_finite_support j (b + 2 * ↑j)).subset fun ℓ hℓ => by
    simp only [Function.mem_support] at hℓ ⊢; rwa [coeff_A_hahn_mul] at hℓ

lemma telescope_rewrite {G_type : Type*} [AddCommGroup G_type]
    {t w u : ℕ → G_type}
    (N_val : ℕ)
    (h_zero : t 0 = w 0)
    (h_succ : ∀ ℓ, t (ℓ + 1) = w (ℓ + 1) - u ℓ) :
    ∑ i ∈ Finset.range (N_val + 1), t i =
    ∑ i ∈ Finset.range (N_val + 1), w i - ∑ i ∈ Finset.range N_val, u i := by
  induction N_val with
  | zero => simp [h_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp_all [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
    abel

lemma finset_range_telescope {G_type : Type*} [AddCommGroup G_type]
    {t w u : ℕ → G_type}
    (N_val : ℕ)
    (ht_van : t (N_val + 1) = 0)
    (hw_van : w (N_val + 1) = 0)
    (h_zero : t 0 = w 0)
    (h_succ : ∀ ℓ, t (ℓ + 1) = w (ℓ + 1) - u ℓ) :
    ∑ i ∈ Finset.range (N_val + 1), t i =
    ∑ i ∈ Finset.range (N_val + 1), w i - ∑ i ∈ Finset.range (N_val + 1), u i := by
  rw [telescope_rewrite N_val h_zero h_succ]
  congr 1
  rw [Finset.sum_range_succ, show u N_val = 0 by
    have := h_succ N_val
    rw [ht_van, hw_van, zero_sub] at this
    exact neg_eq_zero.mp this.symm, add_zero]

lemma finite_support_vanishing_bound {G_type : Type*} [AddCommGroup G_type]
    {f : ℕ → G_type} (hf : (Function.support f).Finite) :
    ∃ N, ∀ i, N < i → f i = 0 :=
  (Set.exists_upper_bound_image _ id hf).imp fun _ hN i hi =>
    Function.notMem_support.mp (fun hmem => Nat.not_lt.mpr (hN i hmem) hi)

lemma exists_common_vanishing_bound {G_type : Type*} [AddCommGroup G_type]
    {t w u : ℕ → G_type}
    (ht : (Function.support t).Finite)
    (hw : (Function.support w).Finite)
    (hu : (Function.support u).Finite) :
    ∃ N, ∀ i, N < i → t i = 0 ∧ w i = 0 ∧ u i = 0 :=
  (finite_support_vanishing_bound ht).elim fun Nt hNt =>
    (finite_support_vanishing_bound hw).elim fun Nw hNw =>
    (finite_support_vanishing_bound hu).elim fun Nu hNu =>
    ⟨max Nt (max Nw Nu), fun i hi =>
      ⟨hNt i (by omega), hNw i (by omega), hNu i (by omega)⟩⟩

lemma finsum_telescope {G_type : Type*} [AddCommGroup G_type]
    {t w u : ℕ → G_type}
    (ht : (Function.support t).Finite)
    (hw : (Function.support w).Finite)
    (hu : (Function.support u).Finite)
    (h_zero : t 0 = w 0)
    (h_succ : ∀ ℓ, t (ℓ + 1) = w (ℓ + 1) - u ℓ) :
    ∑ᶠ ℓ, t ℓ = ∑ᶠ ℓ, w ℓ - ∑ᶠ ℓ, u ℓ := by
  obtain ⟨N, hN⟩ := exists_common_vanishing_bound ht hw hu
  have mk_sub : ∀ (f : ℕ → G_type), (∀ i, N < i → f i = 0) →
      Function.support f ⊆ ↑(Finset.range (N + 1)) :=
    fun f hf x hx => by
      simp
      by_contra h
      exact hx (hf x (by omega))
  rw [finsum_eq_sum_of_support_subset t (mk_sub t (fun i hi => (hN i hi).1)),
      finsum_eq_sum_of_support_subset w (mk_sub w (fun i hi => (hN i hi).2.1)),
      finsum_eq_sum_of_support_subset u (mk_sub u (fun i hi => (hN i hi).2.2))]
  exact finset_range_telescope N ((hN (N + 1) (by omega)).1) ((hN (N + 1) (by omega)).2.1) h_zero h_succ

lemma E_coeff_eq_telescope (j : ℕ) (b : ℤ) :
    E_coeff (A_hahn j) b =
    ∑ᶠ ℓ : ℕ, ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff b -
    ∑ᶠ ℓ : ℕ, (A_hahn j * ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ)).coeff b := by
  apply finsum_telescope (T_finite_support j b) (W_finite_support j b) (AW_finite_support j b)
  · simp
  · intro ℓ
    simpa only [HahnSeries.coeff_sub] using congr_arg (·.coeff b) (pointwise_telescope j ℓ)

lemma functional_equation (j : ℕ) (b : ℤ) :
    E_coeff (A_hahn j) b =
    E_coeff (A_hahn j * Q₀) b - E_coeff (A_hahn j * Q₀) (b + (2 * ↑j)) := by
  rw [E_coeff_eq_telescope]
  congr 1
  show ∑ᶠ ℓ : ℕ, (A_hahn j * ((-(A_hahn j * Q₀)) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ)).coeff b =
    E_coeff (A_hahn j * Q₀) (b + (2 * ↑j))
  simp_rw [coeff_A_hahn_mul]
  rfl

lemma A_hahn_succ_mul_Q₀ (j : ℕ) : A_hahn (j + 1) * Q₀ = A_hahn j := by
  simp only [A_hahn, Q₀]
  rw [HahnSeries.single_mul_single]
  exact congr_arg₂ _ (by push_cast; ring_nf) (one_mul 1)

private lemma E_coeff_A_hahn_eq_zero (j : ℕ) (b : ℤ) : E_coeff (A_hahn j) b = 0 := by
  induction j generalizing b with
  | zero => rw [functional_equation 0 b]; simp [show A_hahn 0 = 1 from by simp [A_hahn]]
  | succ j ih =>
    rw [functional_equation (j + 1) b, A_hahn_succ_mul_Q₀]
    simp [ih]

lemma exponent_identity_algebraic (j ℓ : ℕ) :
    (↑ℓ - (↑j + 1 : ℤ)) ^ 2 + ↑ℓ =
    (↑j + 1) ^ 2 + 2 * ↑(ℓ.choose 2) - 2 * ↑j * ↑ℓ := by
  rcases eq_or_lt_of_le (Nat.zero_le ℓ) with rfl | hge
  · simp [Nat.choose_two_right]
    ring
  · have h : ℓ * (ℓ - 1) = 2 * ℓ.choose 2 := by
      have := Nat.choose_two_right ℓ
      have : 2 ∣ ℓ * (ℓ - 1) := by
        rcases Nat.even_or_odd ℓ with ⟨k, hk⟩ | ⟨k, hk⟩ <;> simp [hk] <;> ring_nf <;> omega
      omega
    zify [hge] at h
    nlinarith

lemma exponent_identity (j ℓ : ℕ) :
    ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ : ℤ) =
    (↑j + 1) ^ 2 + 2 * ↑(ℓ.choose 2) - 2 * ↑j * ↑ℓ := by
  linarith [Int.natAbs_sq (-(↑j + 1 : ℤ) + ↑ℓ), exponent_identity_algebraic j ℓ]

lemma ι_expression_eq_single_mul_V (j ℓ : ℕ) :
    let N_val := (-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ
    ι_hahn ((-1 : R) ^ ℓ * q ^ N_val * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    HahnSeries.single (↑N_val : ℤ) ((-1 : LaurentPolynomial ℤ) ^ ℓ) * V ℓ := by
  intro N_val
  rw [map_mul, map_mul, ι_neg_one_pow]
  have hq : ι_hahn (q ^ N_val) = HahnSeries.single (↑N_val : ℤ) 1 :=
    HahnSeries.ofPowerSeries_X_pow N_val
  rw [hq, HahnSeries.single_mul_single, zero_add, mul_one]
  rfl

lemma coeff_single_mul (j d : ℕ) (tail : S_hahn) :
    (HahnSeries.single ((j + 1 : ℤ) ^ 2) (1 : LaurentPolynomial ℤ) * tail).coeff (↑d) =
    tail.coeff ((d : ℤ) - (j + 1 : ℤ) ^ 2) := by
  conv_lhs => rw [show (d : ℤ) = ((d : ℤ) - (j + 1 : ℤ) ^ 2) + (j + 1 : ℤ) ^ 2 by ring]
  rw [HahnSeries.coeff_single_mul_add, one_mul]

lemma per_term_coeff_eq (j d ℓ : ℕ) :
    (PowerSeries.coeff d)
      ((-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    ((-A_hahn j) ^ ℓ * Q₀ ^ (ℓ.choose 2) * V ℓ).coeff
      ((d : ℤ) - ((j + 1 : ℤ)) ^ 2) := by
  set N_val := (-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ with hN_def
  rw [show (PowerSeries.coeff d)
      ((-1 : R) ^ ℓ * q ^ N_val * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) =
    (ι_hahn ((-1 : R) ^ ℓ * q ^ N_val * PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1)).coeff (d : ℤ)
    from (HahnSeries.ofPowerSeries_apply_coeff _ _).symm]
  rw [ι_expression_eq_single_mul_V j ℓ]
  have hN_eq : (↑N_val : ℤ) = (↑j + 1) ^ 2 + (-2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2)) := by
    rw [hN_def]
    push_cast
    have h := exponent_identity j ℓ
    rw [Int.natAbs_sq] at h
    rw [sq_abs]
    linarith
  rw [show HahnSeries.single (↑N_val : ℤ) ((-1 : LaurentPolynomial ℤ) ^ ℓ) =
    HahnSeries.single ((j + 1 : ℤ) ^ 2) (1 : LaurentPolynomial ℤ) *
    HahnSeries.single (-2 * ↑j * ↑ℓ + 2 * ↑(ℓ.choose 2) : ℤ) ((-1 : LaurentPolynomial ℤ) ^ ℓ) by
      rw [HahnSeries.single_mul_single, one_mul, hN_eq]]
  rw [mul_assoc, coeff_single_mul, neg_A_pow_mul_Q₀_pow_eq_single]

lemma coeff_tsum_G_eq_zero (j d : ℕ) : letI := piTop;
    (PowerSeries.coeff d) (∑' ℓ : ℕ,
      (-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) = 0 := by
  rw [coeff_tsum_G_eq_finsum j d, finsum_congr fun ℓ => per_term_coeff_eq j d ℓ]
  exact E_coeff_A_hahn_eq_zero j _

lemma tsum_G_eq_zero (j : ℕ) : letI := piTop;
    ∑' ℓ : ℕ, ((-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) = 0 :=
  PowerSeries.ext fun d => coeff_tsum_G_eq_zero j d

lemma inner_sum_neg_vanishes (j : ℕ) : letI := piTop;
    ∑' ℓ : ℕ, F (-(↑j + 1), ℓ) = 0 := by
  let : TopologicalSpace R := piTop
  have : T2Space R := PowerSeries.WithPiTopology.instT2Space _
  have := instIsTopologicalSemiringPiTop
  have heq : (fun ℓ : ℕ => F (-(↑j + 1), ℓ)) = (fun ℓ : ℕ =>
      PowerSeries.C (LaurentPolynomial.T (-(↑j + 1))) *
      ((-1 : R) ^ ℓ * q ^ ((-(↑j + 1 : ℤ) + ↑ℓ).natAbs ^ 2 + ℓ) *
       PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1)) := by
    ext ℓ
    simp only [F, mul_assoc]
  rw [heq, (G_summable j).tsum_mul_left, tsum_G_eq_zero j, mul_zero]

set_option maxHeartbeats 800000 in

lemma support_finset_Z_nat (d : ℕ) :
    ∃ (S_fin : Finset (ℤ × ℕ)), ∀ (z : ℤ) (ℓ : ℕ),
      (z + ↑ℓ).natAbs ^ 2 + ℓ ≤ d → (z, ℓ) ∈ S_fin := by
  use (Finset.Icc (-2 * (d : ℤ)) (d : ℤ)) ×ˢ (Finset.Icc 0 d)
  intro z ℓ h
  have h₁ : ℓ ≤ d := by nlinarith
  have h₂ : (z + ℓ).natAbs ≤ d := by nlinarith
  have h₃ : (z : ℤ) ≥ -2 * (d : ℤ) := by
    have h₅ : -(z + ↑ℓ) ≤ ↑(z + ↑ℓ).natAbs := by
      rw [← Int.natAbs_neg]
      exact Int.le_natAbs
    linarith [Int.ofNat_le.mpr h₁, Int.ofNat_le.mpr h₂]
  have h₄ : (z : ℤ) ≤ (d : ℤ) := by
    have := Int.le_natAbs (a := z + ↑ℓ)
    nlinarith [Int.ofNat_le.mpr h₂]
  simp_all

lemma coeff_F_vanishes (z : ℤ) (ℓ : ℕ) (d : ℕ) (h : d < (z + ↑ℓ).natAbs ^ 2 + ℓ) :
    (PowerSeries.coeff d) (F (z, ℓ)) = 0 :=
  PowerSeries.coeff_of_lt_order _ (Nat.cast_lt.mpr h |>.trans_le (order_F_ge z ℓ))

lemma coeff_F_summable (d : ℕ) : letI := piTop;
    Summable (fun (p : ℤ × ℕ) => (PowerSeries.coeff d) (F p)) := by
  let := piTop; obtain ⟨S_fin, hS⟩ := support_finset_Z_nat d
  exact summable_of_ne_finset_zero (s := S_fin) fun ⟨z, ℓ⟩ hzl =>
    coeff_F_vanishes z ℓ d (by contrapose! hzl; exact hS z ℓ hzl)

lemma tsum_F_nonneg_eq_tsum_G : letI := piTop;
    (∑' (p : {p : ℤ × ℕ // 0 ≤ p.1}), F p.val) =
    (∑' (p : ℕ × ℕ), G p) := by
  let := piTop
  have : (∑' (p : {p : ℤ × ℕ // 0 ≤ p.1}), F p.val) =
         (∑' (p : ℕ × ℕ), F ((↑p.1 : ℤ), p.2)) := by
    let e : ℕ × ℕ ≃ {p : ℤ × ℕ // 0 ≤ p.1} :=
      { toFun := fun p => ⟨(↑p.1, p.2), Int.natCast_nonneg p.1⟩
        invFun := fun p => (p.1.1.toNat, p.1.2)
        left_inv := fun p => by simp [Int.toNat_natCast]
        right_inv := fun ⟨⟨z, n⟩, hz⟩ => by
          simp only
          exact Subtype.ext (Prod.ext (by simp [Int.toNat_of_nonneg hz]) rfl) }
    rw [← Equiv.tsum_eq e]; congr 1
  rw [this]
  exact tsum_congr fun ⟨k, ℓ⟩ => by simp only [F, G, show (↑k + ↑ℓ : ℤ).natAbs = k + ℓ by omega]

lemma coeff_F_neg_finite_support (d : ℕ) :
    ∃ (S_fin : Finset (ℕ × ℕ)), ∀ p : ℕ × ℕ, p ∉ S_fin →
      (PowerSeries.coeff d) (F (-(↑p.1 + 1), p.2)) = 0 := by
  obtain ⟨S_fin, hS⟩ := (finite_neg_support_set d).exists_finset
  exact ⟨S_fin, fun p hp ↦ coeff_F_vanishes _ _ d (by
    simp only [hS, Set.mem_ofPred_eq] at hp
    omega)⟩

lemma summable_F_neg_reindexed : letI := piTop;
    Summable (fun p : ℕ × ℕ => F (-(↑p.1 + 1), p.2)) := by
  let := piTop; rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro d
  exact (coeff_F_neg_finite_support d).elim fun S_fin hS =>
    summable_of_ne_finset_zero (s := S_fin) fun p hp => hS p hp

lemma tsum_F_neg_NxN_eq_zero : letI := piTop;
    (∑' (c : ℕ × ℕ), F (-(↑c.1 + 1), c.2)) = 0 := by
  let := piTop
  have := instIsTopologicalSemiringPiTop
  have := piTop_T3
  rw [show (fun c : ℕ × ℕ => F (-(↑c.1 + 1), c.2)) = fun c =>
      F (-(↑c.1 + 1 : ℤ), c.2) from rfl,
    @Summable.tsum_prod' R ℕ ℕ _ piTop _ _ _ summable_F_neg_reindexed inner_sum_summable]
  simp only [inner_sum_neg_vanishes, tsum_zero]

lemma tsum_F_neg_eq_zero : letI := piTop;
    (∑' (p : {p : ℤ × ℕ // ¬(0 ≤ p.1)}), F p.val) = 0 := by
  let := piTop
  rw [← Equiv.tsum_eq negReindex]
  simp only [negReindex, Equiv.coe_fn_mk]
  exact tsum_F_neg_NxN_eq_zero

lemma tsum_F_split : letI := piTop;
    (∑' (p : ℤ × ℕ), F p) =
    (∑' (p : {p : ℤ × ℕ // 0 ≤ p.1}), F p.val) +
    (∑' (p : {p : ℤ × ℕ // ¬(0 ≤ p.1)}), F p.val) := by
  let : UniformSpace R := piUnif
  have : IsUniformAddGroup R := PowerSeries.WithPiTopology.instIsUniformAddGroup _
  have : CompleteSpace R := PowerSeries.WithPiTopology.instCompleteSpace _
  have : T2Space R := PowerSeries.WithPiTopology.instT2Space _
  have hsumm : Summable (fun p : ℤ × ℕ ↦ F p) := by
    rw [show piUnif.toTopologicalSpace = piTop from rfl,
      PowerSeries.WithPiTopology.summable_iff_summable_coeff]
    exact coeff_F_summable
  exact (hsumm.tsum_subtype_add_tsum_subtype_compl {p | 0 ≤ p.1}).symm

theorem tsum_F_eq_tsum_G : letI := piTop;
    (∑' p : ℤ × ℕ, F p) = (∑' p : ℕ × ℕ, G p) := by
  let := piTop
  rw [tsum_F_split, tsum_F_nonneg_eq_tsum_G, tsum_F_neg_eq_zero]
  ring

lemma restrict_Z_to_N : letI := piTop;
    (∑' p : ℤ × ℕ, PowerSeries.C (LaurentPolynomial.T p.1) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + ↑p.2).natAbs ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) =
    (∑' p : ℕ × ℕ, PowerSeries.C (LaurentPolynomial.T (↑p.1)) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) := tsum_F_eq_tsum_G

lemma double_sum_factors : letI := piTop;
    (∑' p : ℕ × ℕ,
      PowerSeries.C (LaurentPolynomial.T (p.1 : ℤ)) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) =
    rhs * (∑' ℓ : ℕ, (-(q * aI)) ^ ℓ *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) ℓ) 1) := by
  let := piTop
  rw [rhs_product_eq_double_sum_over_Z, reindex_Z_sum, restrict_Z_to_N]

lemma triple_product_eq_rhs : letI := piTop;
    qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q * a) (q ^ 2) *
    qPochhammerInf (-q * aI) (q ^ 2) = rhs := by
  let := piTop
  rw [double_sum_expansion, double_sum_factors, mul_assoc]
  conv_lhs => rw [show -q * aI = -(q * aI) by ring]
  rw [euler_inverse (q * aI) constantCoeff_q_mul_aI, mul_one]

lemma multipliable_P3_factors : letI := piTop;
    Multipliable (fun n : ℕ => 1 - (-q * aI) * (q ^ 2) ^ n : ℕ → R) := by
  let := piTop
  have key : Filter.Tendsto (fun n => (-((-q * aI) * (q ^ 2) ^ n)).order) Filter.atTop (nhds ⊤) := by
    simp only [PowerSeries.order_neg]
    exact order_neg_q_aI_tendsto_top
  simpa only [sub_eq_add_neg] using
    (PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top (R := LaurentPolynomial ℤ) key)

lemma constantCoeff_P3 : letI := piTop;
    (qPochhammerInf (-q * aI) (q ^ 2) : R).constantCoeff = 1 := by
  let := piTop
  have : T2Space R := PowerSeries.WithPiTopology.instT2Space _
  unfold qPochhammerInf
  rw [tprod_eq_of_multipliable_unconditional multipliable_P3_factors]
  have := multipliable_P3_factors.map_tprod
    (PowerSeries.constantCoeff (R := LaurentPolynomial ℤ)).toMonoidHom
    (PowerSeries.WithPiTopology.continuous_constantCoeff _)
  simp only [MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe] at this
  rw [this]
  simp only [map_sub, map_one, map_mul, map_neg, map_pow,
    PowerSeries.constantCoeff_X, neg_zero, zero_mul, sub_zero]
  exact tprod_one

lemma double_sum_eq_rhs_mul_inv : letI := piTop;
    (∑' p : ℕ × ℕ,
      PowerSeries.C (LaurentPolynomial.T (p.1 : ℤ)) *
      ((-1 : R) ^ p.2 * q ^ ((p.1 + p.2) ^ 2 + p.2)) *
      PowerSeries.invOfUnit (qPoch (q ^ 2) (q ^ 2) p.2) 1) =
    rhs * PowerSeries.invOfUnit (qPochhammerInf (-q * aI) (q ^ 2)) 1 := by
  let := piTop; rw [← double_sum_expansion]
  calc qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q * a) (q ^ 2)
      = _ * qPochhammerInf (-q * aI) (q ^ 2) *
          PowerSeries.invOfUnit (qPochhammerInf (-q * aI) (q ^ 2)) 1 := by
        rw [mul_assoc, PowerSeries.mul_invOfUnit _ _ constantCoeff_P3, mul_one]
    _ = _ := by rw [triple_product_eq_rhs]

theorem jacobi_triple_product : lhs = rhs := by
  unfold lhs
  rw [double_sum_expansion, double_sum_eq_rhs_mul_inv, mul_assoc,
      PowerSeries.invOfUnit_mul _ _ (by rw [constantCoeff_P3]; rfl), mul_one]

end MO365121.AxiomJTP
end

section
open PowerSeries
noncomputable section
namespace MO365121
open AxiomJTP

/-- The parity-independent factor h_r with U=t². -/
def bfjFactor (U Q : R) : R := (1-Q)^2 + U*Q

theorem universal_even_product :
    letI := piTop
    (∑' m : ℤ, C (LaurentPolynomial.T m)*q^(m.natAbs^2)) =
      qPochhammerInf (q^2) (q^2) *
        ∏' n : ℕ, bfjFactor (2+a+aI) (q^(2*n+1)) := by
  let := piTop
  have : T2Space R := PowerSeries.WithPiTopology.instT2Space _
  have : IsTopologicalSemiring R := instIsTopologicalSemiringPiTop
  have ha : a*aI=1 := by
    change C (LaurentPolynomial.T 1)*C (LaurentPolynomial.T (-1)) = (1:R)
    rw [← map_mul,← LaurentPolynomial.T_add]
    norm_num
  have h (x : R) : Multipliable (fun n : ℕ => 1-(-x*q)*(q^2)^n) := factors_multipliable x
  change rhs = _
  rw [← jacobi_triple_product,lhs,show -q*a=(-a)*q by ring,show -q*aI=(-aI)*q by ring,
    qPochhammerInf_eq_tprod _ _ (h a),qPochhammerInf_eq_tprod _ _ (h aI),
    mul_assoc,← (h a).tprod_mul (h aI)]
  apply congrArg (fun r : R => qPochhammerInf (q^2) (q^2)*r)
  apply tprod_congr
  intro n
  rw [show q^(2*n+1)= q*(q^2)^n by rw [pow_succ',pow_mul]]
  unfold bfjFactor
  linear_combination (q*(q^2)^n)^2 * ha

end MO365121
end
end

section
open PowerSeries
noncomputable section
namespace MO365121
open AxiomJTP

/-- A bidegree coefficient, extended by zero to negative q-degrees. -/
def biCoeff (s : R) (d m : ℤ) : ℤ :=
  if 0≤d then (s.coeff d.toNat).coeff m else 0

def Shears (s t : R) : Prop := ∀ d m : ℤ, biCoeff t d m = biCoeff s (d-m) m

theorem biCoeff_add (s t : R) (d m : ℤ) :
    biCoeff (s+t) d m = biCoeff s d m + biCoeff t d m := by
  unfold biCoeff
  split_ifs <;> simp

theorem biCoeff_neg (s : R) (d m : ℤ) : biCoeff (-s) d m = -biCoeff s d m := by
  unfold biCoeff
  split_ifs <;> simp

theorem biCoeff_one (d m : ℤ) : biCoeff 1 d m = if d=0 ∧ m=0 then 1 else 0 := by
  by_cases hd : 0≤d
  · simp only [biCoeff,if_pos hd,PowerSeries.coeff_one]
    by_cases hd' : d=0
    · subst d
      simp only [Int.toNat_zero,↓reduceIte, true_and]
      rw [← LaurentPolynomial.T_zero,LaurentPolynomial.T_apply]
      congr 1
      exact propext eq_comm
    · have hn : d.toNat ≠ 0 := by omega
      simp [hd',hn]
  · simp [biCoeff,hd,show d≠0 by omega]

theorem shears_one : Shears 1 1 := by
  intro d m
  simp only [biCoeff_one]
  by_cases hm : m=0 <;> simp [hm]

theorem biCoeff_shift (s : R) (e : ℕ) (r d m : ℤ) :
    biCoeff ((s*C (LaurentPolynomial.T r))*q^e) d m = biCoeff s (d-e) (m-r) := by
  by_cases h : 0≤d-(e:ℤ)
  · have hd : 0≤d := by omega
    have he : e ≤ d.toNat := by omega
    have hx : (d-e).toNat=d.toNat-e := by omega
    simp only [biCoeff,if_pos h,if_pos hd,q,coeff_mul_X_pow',if_pos he,coeff_mul_C,hx]
    change ((s.coeff (d.toNat-e)) * AddMonoidAlgebra.single r 1).coeff m = _
    rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (m-r) (fun _ _ => by omega),mul_one]
  · rw [biCoeff,biCoeff,if_neg h]
    split_ifs with hd
    · have he : ¬e≤d.toNat := by omega
      simp [q,coeff_mul_X_pow',he]
    · rfl

theorem shears_factor {s t : R} (hs : Shears s t) (e e' : ℕ) (r : ℤ)
    (he : (e':ℤ) = e+r) :
    Shears (s*(1+C (LaurentPolynomial.T r)*q^e)) (t*(1+C (LaurentPolynomial.T r)*q^e')) := by
  intro d m
  simp only [mul_add,mul_one,← mul_assoc,biCoeff_add,biCoeff_shift]
  rw [hs,hs]
  rw [show d-e'-(m-r)=d-m-e by omega]

theorem shears_euler {s t : R} (hs : Shears s t) (e : ℕ) :
    Shears (s*(1-q^e)) (t*(1-q^e)) := by
  intro d m
  have h (f : R) (k : ℤ) : biCoeff (f*q^e) k m = biCoeff f (k-e) m := by
    simpa using biCoeff_shift f e 0 k m
  rw [mul_sub,mul_sub,mul_one,mul_one]
  simp only [sub_eq_add_neg,biCoeff_add,biCoeff_neg]
  rw [h,h,hs,hs]
  rw [show d-e-m=d-m-e by omega]
  rfl

/-- Partial products on the two interlaced sequences of exponents, with the neutral Euler factor. -/
def thetaPartial (odd : Bool) : ℕ → R
  | 0 => 1
  | n+1 => thetaPartial odd n * (1-q^(2*n+2)) *
      (1+a*q^(if odd then 2*n+2 else 2*n+1)) *
      (1+aI*q^(if odd then 2*n else 2*n+1))

theorem shears_thetaPartial (n : ℕ) : Shears (thetaPartial false n) (thetaPartial true n) := by
  induction n with
  | zero => exact shears_one
  | succ n h =>
    exact shears_factor (shears_factor (shears_euler h (2*n+2)) (2*n+1) (2*n+2) 1 (by omega))
      (2*n+1) (2*n) (-1) (by omega)

end MO365121
end
end

section
open PowerSeries Filter
open scoped Topology PowerSeries.WithPiTopology
noncomputable section
namespace MO365121
open AxiomJTP

private abbrev eul (n : ℕ) : R := 1-q^(2*n+2)
private abbrev pos (x : R) (b : Bool) (n : ℕ) : R := 1+x*q^(if b then 2*n+2 else 2*n+1)
private abbrev negPart (b : Bool) (n : ℕ) : R := 1+aI*q^(if b then 2*n else 2*n+1)

private theorem scalePow (n k : ℕ) : q^(2*n+k)=q^k*(q^2)^n := by
  rw [pow_add,pow_mul,mul_comm]

private theorem eul_prod : Multipliable eul := by
  exact multipliable_factors.congr (fun n => by simp only [eul,scalePow])

private theorem pos_prod (x : R) (b : Bool) : Multipliable (pos x b) := by
  cases b with
  | false =>
    exact (factors_multipliable x).congr (fun n => by simp [pos,scalePow]; ring)
  | true =>
    exact (factors_multipliable (x*q)).congr (fun n => by simp [pos,scalePow]; ring)

private theorem neg_tail (n : ℕ) : negPart true (n+1) = pos aI true n := by
  simp [negPart,pos,Nat.mul_add]

private theorem neg_prod (b : Bool) : Multipliable (negPart b) := by
  cases b with
  | false => exact pos_prod aI false
  | true =>
    have h : Multipliable (fun n => negPart true (n+1)) :=
      (pos_prod aI true).congr (fun n => (neg_tail n).symm)
    exact h.hasProd.zero_mul.multipliable

def thetaProduct (b : Bool) : R :=
  (∏' n, eul n)*(∏' n, pos a b n)*(∏' n, negPart b n)

private theorem thetaPartial_prod (b : Bool) (N : ℕ) :
    thetaPartial b N = ∏ n ∈ Finset.range N, eul n*pos a b n*negPart b n := by
  induction N with
  | zero => simp [thetaPartial]
  | succ N h => rw [thetaPartial,Finset.prod_range_succ,h]; ring

theorem thetaPartial_tendsto (b : Bool) : Tendsto (thetaPartial b) atTop (𝓝 (thetaProduct b)) := by
  have : IsTopologicalSemiring R := instIsTopologicalSemiringPiTop
  simp_rw [funext (thetaPartial_prod b)]
  exact ((eul_prod.hasProd.mul (pos_prod a b).hasProd).mul (neg_prod b).hasProd).tendsto_prod_nat

private theorem biCoeff_eventually {u : ℕ → R} {v : R} (h : Tendsto u atTop (𝓝 v)) (d m : ℤ) :
    ∀ᶠ n in atTop, biCoeff (u n) d m = biCoeff v d m := by
  by_cases hd : 0≤d
  · have hh := (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mp h d.toNat
    have he := hh.eventually ((isOpen_discrete ({v.coeff d.toNat} : Set (LaurentPolynomial ℤ))).mem_nhds (Set.mem_singleton _))
    filter_upwards [he] with n hn
    change (u n).coeff d.toNat=v.coeff d.toNat at hn
    simp only [biCoeff,if_pos hd,hn]
  · simp [biCoeff,hd]

theorem thetaProduct_shear : Shears (thetaProduct false) (thetaProduct true) := by
  intro d m
  obtain ⟨n, h, h'⟩ := ((biCoeff_eventually (thetaPartial_tendsto true) d m).and
    (biCoeff_eventually (thetaPartial_tendsto false) (d-m) m)).exists
  rw [← h,← h']
  exact shears_thetaPartial n d m

private theorem product_pair (b : Bool) :
    (∏' n : ℕ, pos a b n)*(∏' n : ℕ, pos aI b n) =
      ∏' n : ℕ, bfjFactor (2+a+aI) (q^(if b then 2*n+2 else 2*n+1)) := by
  have : IsTopologicalSemiring R := instIsTopologicalSemiringPiTop
  have ha : a*aI=1 := by
    change C (LaurentPolynomial.T 1)*C (LaurentPolynomial.T (-1)) = (1:R)
    rw [← map_mul,← LaurentPolynomial.T_add]
    norm_num
  rw [← (pos_prod a b).tprod_mul (pos_prod aI b)]
  apply tprod_congr
  intro n
  unfold pos bfjFactor
  linear_combination (q^(if b then 2*n+2 else 2*n+1))^2 * ha

private theorem eul_eq : (∏' n, eul n) = qPochhammerInf (q^2) (q^2) := by
  rw [qPochhammerInf_eq_tprod _ _ multipliable_factors]
  exact tprod_congr fun n => by simp only [eul,scalePow]

theorem thetaProduct_even : thetaProduct false = rhs := by
  change _ = ∑' m : ℤ, C (LaurentPolynomial.T m)*q^(m.natAbs^2)
  rw [universal_even_product,thetaProduct,eul_eq,mul_assoc]
  exact congrArg _ (product_pair false)

theorem thetaProduct_odd : thetaProduct true =
    (1+aI)*qPochhammerInf (q^2) (q^2) *
      ∏' n : ℕ, bfjFactor (2+a+aI) (q^(2*n+2)) := by
  have : IsTopologicalSemiring R := instIsTopologicalSemiringPiTop
  have h : Multipliable (fun n => negPart true (n+1)) :=
    (pos_prod aI true).congr (fun n => (neg_tail n).symm)
  rw [thetaProduct,eul_eq,tprod_eq_zero_mul' h]
  rw [show negPart true 0=1+aI by simp [negPart],funext neg_tail]
  have hp := product_pair true
  simp only [if_true] at hp
  rw [← hp]
  ring

theorem universal_odd_product_shear (d m : ℤ) :
    biCoeff ((1+aI)*qPochhammerInf (q^2) (q^2) *
      ∏' n : ℕ, bfjFactor (2+a+aI) (q^(2*n+2))) d m = biCoeff rhs (d-m) m := by
  rw [← thetaProduct_even,← thetaProduct_odd]
  exact thetaProduct_shear d m

end MO365121
end
end

section
open PowerSeries
open scoped PowerSeries.WithPiTopology
noncomputable section
namespace MO365121
open AxiomJTP

/-- Each Fourier-Laurent mode of the Jacobi theta series is a single monomial. -/
theorem biCoeff_theta (d m : ℤ) :
    biCoeff rhs d m = if d=m^2 then 1 else 0 := by
  classical
  by_cases hd : 0≤d
  · let proj : LaurentPolynomial ℤ →+ ℤ :=
      (Finsupp.applyAddHom m).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
    have h := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff _).mp
      (summable_rhs_terms.hasSum) d.toNat
    have hh := h.map proj continuous_of_discreteTopology
    change HasSum (fun j : ℤ => ((coeff d.toNat) (C (LaurentPolynomial.T j)*q^(j.natAbs^2))).coeff m)
      ((coeff d.toNat rhs).coeff m) at hh
    rw [biCoeff,if_pos hd,← hh.tsum_eq,tsum_eq_single m]
    · have hm : ((m.natAbs^2 : ℕ) : ℤ) = m^2 := by simp
      simp only [show d=m^2 ↔ d.toNat=m.natAbs^2 by omega,q,coeff_C_mul_X_pow]
      split_ifs <;> simp
    · intro j hj
      simp only [q,coeff_C_mul_X_pow]
      split_ifs <;> simp [LaurentPolynomial.T_apply,hj]
  · simp only [biCoeff,if_neg hd,if_neg (show d≠m^2 by nlinarith [sq_nonneg m])]

end MO365121
end
end

section
open PowerSeries
open scoped PowerSeries.WithPiTopology
noncomputable section
namespace MO365121
open AxiomJTP

/-- The normalized odd numerator, as a single formal power series. -/
def oddThetaProduct : R := qPochhammerInf (q^2) (q^2) *
    ∏' n : ℕ, bfjFactor (2+a+aI) (q^(2*n+2))

private abbrev L := LaurentPolynomial ℤ
private abbrev T (m : ℤ) : L := LaurentPolynomial.T m

/-- The quotient of uⁿ+u⁻ⁿ⁻¹ by (1+u⁻¹), computed in the Laurent polynomial ring. -/
def oddCharacter : ℕ → LaurentPolynomial ℤ
  | 0 => 1
  | n+1 => T ((n:ℤ)+1) + T (-(n:ℤ)-1) - oddCharacter n

theorem oddCharacter_characterizes (n : ℕ) :
    (1+T (-1))*oddCharacter n = T n + T (-(n:ℤ)-1) := by
  induction n with
  | zero => simp [oddCharacter,T]
  | succ n h =>
    rw [oddCharacter,mul_sub,h,mul_add,add_mul,add_mul,one_mul,one_mul]
    simp only [T,← LaurentPolynomial.T_add,Nat.cast_succ]
    rw [show (-1:ℤ)+(n+1)=n by ring,show (-1:ℤ)+(-n-1)=-(n+1)-1 by ring]
    ring

private theorem one_add_inv_ne : (1+T (-1):L)≠0 := by
  intro h
  have hh := congrArg (fun p : L => p.coeff 0) h
  change ((T 0+T (-1)):L).coeff 0 = (0:L).coeff 0 at hh
  simp only [T,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,LaurentPolynomial.T_apply] at hh
  norm_num at hh

theorem odd_product_biCoeff (d : ℕ) (m : ℤ) :
    ((1+T (-1))*coeff d oddThetaProduct).coeff m =
      if (d:ℤ)=m*(m+1) then 1 else 0 := by
  have h := universal_odd_product_shear (d:ℤ) m
  rw [biCoeff_theta,biCoeff,if_pos (by positivity),Int.toNat_natCast,mul_assoc] at h
  change ((coeff d) ((1+aI)*oddThetaProduct)).coeff m = _ at h
  rw [show (1+aI:R)=C (1+T (-1)) by simp [T],coeff_C_mul] at h
  simpa only [show ((d:ℤ)-m=m^2) ↔ ((d:ℤ)=m*(m+1)) by constructor <;> intro h <;> nlinarith] using h

theorem oddThetaProduct_coeff_on (n : ℕ) :
    coeff (n*(n+1)) oddThetaProduct = oddCharacter n := by
  apply mul_left_cancel₀ one_add_inv_ne
  rw [oddCharacter_characterizes]
  ext m
  rw [odd_product_biCoeff]
  have hz : (n:ℤ)*((n:ℤ)+1)=m*(m+1) ↔ (n:ℤ)=m ∨ -(n:ℤ)-1=m := by
    constructor
    · intro hh
      have hp : ((n:ℤ)-m)*((n:ℤ)+m+1)=0 := by nlinarith
      rcases mul_eq_zero.mp hp with h|h <;> omega
    · rintro (hh|hh) <;> nlinarith
  have hsep : ¬((n:ℤ)=m ∧ -(n:ℤ)-1=m) := by omega
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,hz,T,AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply,LaurentPolynomial.T_apply]
  split_ifs <;> omega

theorem oddThetaProduct_coeff_off (d : ℕ) (hd : ∀ n : ℕ, d≠n*(n+1)) :
    coeff d oddThetaProduct = 0 := by
  apply mul_left_cancel₀ one_add_inv_ne
  rw [mul_zero]
  ext m
  rw [odd_product_biCoeff]
  have hne : (d:ℤ)≠m*(m+1) := by
    intro e
    by_cases hm : (0:ℤ) ≤ m
    · have h : (m.toNat:ℤ)=m := by omega
      apply hd m.toNat
      exact_mod_cast (show (d:ℤ)=(m.toNat:ℤ)*((m.toNat:ℤ)+1) by simpa only [h] using e)
    · let n := (-m-1).toNat
      have h : (n:ℤ) = -m-1 := by dsimp [n]; omega
      apply hd n
      exact_mod_cast (show (d:ℤ)=(n:ℤ)*(n+1) by rw [h]; nlinarith)
  simp [hne]

/-- The normalized odd BFJ numerator as a convergent formal theta series. -/
theorem universal_odd_hasSum : HasSum
    (fun n : ℕ => C (oddCharacter n)*q^(n*(n+1))) oddThetaProduct := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  by_cases hd : ∃ n : ℕ, d=n*(n+1)
  · obtain ⟨n,rfl⟩ := hd
    rw [oddThetaProduct_coeff_on]
    have h := hasSum_ite_eq n (oddCharacter n)
    apply h.congr_fun
    intro j
    have hj : n*(n+1)=j*(j+1) ↔ j=n := by
      constructor
      · intro he
        rcases lt_trichotomy n j with hl|hl|hl <;> nlinarith
      · rintro rfl
        rfl
    simp only [q,coeff_C_mul_X_pow,hj]
    split_ifs with h <;> simp_all
  · push Not at hd
    rw [oddThetaProduct_coeff_off _ hd]
    simpa only [q,coeff_C_mul_X_pow,if_neg (hd _)] using
      (hasSum_zero (β := ℕ) (α := LaurentPolynomial ℤ))

theorem universal_odd_product :
    (∑' n : ℕ, C (oddCharacter n)*q^(n*(n+1))) =
    qPochhammerInf (q^2) (q^2) *
      ∏' n : ℕ, bfjFactor (2+a+aI) (q^(2*n+2)) :=
  universal_odd_hasSum.tsum_eq

end MO365121
end
end

section
noncomputable section
namespace MO365121

/-- Upon putting u = x², the normalized odd Laurent character is the odd
Dickson numerator divided exactly by t = x+x⁻¹.  The cleared form includes t=0. -/
theorem oddCharacter_specialize {S : Type*} [CommRing S] (x : Sˣ) (n : ℕ) :
    ((x:S)+(↑(x⁻¹):S)) *
      LaurentPolynomial.eval₂ (Int.castRingHom S) (x^2) (oddCharacter n) =
    ((numerator (2*n+1)).map (Int.castRingHom S)).eval ((x:S)+(↑(x⁻¹):S)) := by
  let g := LaurentPolynomial.eval₂ (Int.castRingHom S) (x^2)
  have h := congrArg g (oddCharacter_characterizes n)
  have hu (i : ℤ) : g (LaurentPolynomial.T i) = ↑(x^(2*i)) := by
    change LaurentPolynomial.eval₂ _ _ _ = _
    rw [LaurentPolynomial.eval₂_T,show x^2=x^(2:ℤ) by norm_num,← zpow_mul]
  change g ((1+LaurentPolynomial.T (-1))*oddCharacter n) =
    g (LaurentPolynomial.T (n:ℤ)+LaurentPolynomial.T (-(n:ℤ)-1)) at h
  simp only [map_mul,map_add,map_one,hu] at h
  have hm (i : ℤ) : (x:S)*(↑(x^i):S) = ↑(x^(1+i)) := by simp [zpow_add]
  have h1 : (x:S)*(1+(↑(x^(2*(-1:ℤ))):S)) = (x:S)+(↑(x⁻¹):S) := by
    rw [mul_add,mul_one,hm]
    norm_num
  rw [numerator_eval _ _ (by simp)]
  calc
    _ = (x:S)*((1+(↑(x^(2*(-1:ℤ))):S))*g (oddCharacter n)) := by rw [← mul_assoc,h1]
    _ = (x:S)*((↑(x^(2*(n:ℤ))):S)+(↑(x^(2*(-(n:ℤ)-1))):S)) := by rw [h]
    _ = _ := by
      rw [mul_add,hm,hm,show 1+2*(n:ℤ)=(2*n+1:ℕ) by omega,
        show 1+2*(-(n:ℤ)-1)=-((2*n+1:ℕ):ℤ) by omega,zpow_natCast,zpow_neg,zpow_natCast]
      simp

end MO365121
end
end

section
open PowerSeries
open scoped Topology PowerSeries.WithPiTopology
noncomputable section
namespace MO365121
open AxiomJTP

private abbrev srcFactor (b : Bool) (j : ℕ) :=
  bfjFactor (2+a+aI) (q^(if b then 2*j+2 else 2*j+1))

private theorem srcMultipliable (b : Bool) : Multipliable (srcFactor b) := by
  have : IsTopologicalSemiring R := instIsTopologicalSemiringPiTop
  have pairM (x : R) : Multipliable (fun j : ℕ => 1+x*q^(if b then 2*j+2 else 2*j+1)) := by
    cases b with
    | false =>
      exact (factors_multipliable x).congr (fun i => by simp [pow_add,pow_mul]; ring)
    | true =>
      exact (factors_multipliable (x*q)).congr (fun i => by simp [pow_add,pow_mul]; ring)
  have ha : a*aI=1 := by
    change C (LaurentPolynomial.T 1)*C (LaurentPolynomial.T (-1)) = (1:R)
    rw [← map_mul,← LaurentPolynomial.T_add]
    norm_num
  exact ((pairM a).mul (pairM aI)).congr fun j => by
    unfold srcFactor bfjFactor
    linear_combination (q^(if b then 2*j+2 else 2*j+1))^2 * ha

variable {S : Type*} [CommRing S] [TopologicalSpace S] [T2Space S] [IsTopologicalRing S]

private abbrev ev (x : Sˣ) := LaurentPolynomial.eval₂ (Int.castRingHom S) (x^2)
private abbrev φ (x : Sˣ) := PowerSeries.map (ev x)

omit [T2Space S] [IsTopologicalRing S] in
private theorem φcont (x : Sˣ) : Continuous (φ x) := by
  rw [continuous_iff_continuousAt]
  intro f
  apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr
  intro d
  simpa only [φ,PowerSeries.coeff_map,Function.comp_def] using
    (continuous_of_discreteTopology (f := ev x)).continuousAt.tendsto.comp
      (PowerSeries.WithPiTopology.continuous_coeff _ d).continuousAt.tendsto

def scalarEuler (S : Type*) [CommRing S] [TopologicalSpace S] : PowerSeries S :=
  ∏' n : ℕ, (1-X^(2*n+2))

def scalarBFJFactor (t : S) (k : ℕ) : PowerSeries S := (1-X^k)^2+C (t^2)*X^k

private theorem mapEuler (x : Sˣ) :
    φ x (qPochhammerInf (q^2) (q^2))=scalarEuler S := by
  have h := multipliable_factors.hasProd.map (φ x) (φcont x)
  rw [qPochhammerInf_eq_tprod _ _ multipliable_factors,← h.tprod_eq,scalarEuler]
  apply tprod_congr
  intro n
  simp [φ,q,pow_add,pow_mul]
  ring

omit [TopologicalSpace S] [T2Space S] [IsTopologicalRing S] in
private theorem map_parameter (x : Sˣ) : φ x (2+a+aI) = C (((x:S)+(↑(x⁻¹):S))^2) := by
  have hi : (ev x (LaurentPolynomial.T (-1))) = (↑(x⁻¹):S)^2 := by simp [ev]
  have hh : (ev x (LaurentPolynomial.T 1)) = (x:S)^2 := by simp [ev]
  simp only [φ,a,aI,map_add,map_ofNat,PowerSeries.map_C,hi,hh]
  rw [add_sq,show (2:S)*(x:S)*↑(x⁻¹) = 2 by rw [mul_assoc,Units.mul_inv,mul_one]]
  have hc : C (2:S)=(2:PowerSeries S) := by rw [show (2:S)=1+1 by ring,map_add,map_one]; ring
  simp [hc]
  ring

private theorem mapFactors (x : Sˣ) (b : Bool) :
    φ x (∏' j, srcFactor b j) = ∏' j : ℕ, scalarBFJFactor ((x:S)+(↑(x⁻¹):S))
        (if b then 2*j+2 else 2*j+1) := by
  have h := (srcMultipliable b).hasProd.map (φ x) (φcont x)
  rw [← h.tprod_eq]
  apply tprod_congr
  intro j
  change φ x ((1-q^_)^2+(2+a+aI)*q^_) = _
  rw [map_add,map_pow,map_sub,map_one,map_mul,map_parameter]
  simp only [map_pow,φ,q,PowerSeries.map_X,scalarBFJFactor]

/-- The even product after specializing a formal Laurent unit to x² in any Hausdorff
topological commutative ring. The formal power-series variable is still X. -/
theorem scalar_even_hasSum (x : Sˣ) : HasSum
    (fun m : ℤ => C (↑((x^2)^m):S)*X^(m.natAbs^2))
    (scalarEuler S * ∏' j : ℕ, scalarBFJFactor ((x:S)+(↑(x⁻¹):S)) (2*j+1)) := by
  have h := summable_rhs_terms.hasSum.map (φ x) (φcont x)
  rw [universal_even_product,map_mul,mapEuler] at h
  change HasSum _ (scalarEuler S * φ x (∏' j, srcFactor false j)) at h
  rw [mapFactors] at h
  simpa [Function.comp_def,φ,q,ev] using h

/-- The odd product after the same specialization. -/
theorem scalar_odd_hasSum (x : Sˣ) : HasSum
    (fun n : ℕ => C (ev x (oddCharacter n))*X^(n*(n+1)))
    (scalarEuler S * ∏' j : ℕ, scalarBFJFactor ((x:S)+(↑(x⁻¹):S)) (2*j+2)) := by
  have h := universal_odd_hasSum.map (φ x) (φcont x)
  rw [oddThetaProduct,map_mul,mapEuler] at h
  change HasSum _ (scalarEuler S * φ x (∏' j, srcFactor true j)) at h
  rw [mapFactors] at h
  simpa [Function.comp_def,φ,q,ev] using h

end MO365121
end
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365121.main) :=
  MO365121.both_formal_identities_refuted

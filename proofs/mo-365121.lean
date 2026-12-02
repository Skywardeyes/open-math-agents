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

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365121.main) :=
  MO365121.both_formal_identities_refuted

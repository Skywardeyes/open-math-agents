import OMAStatements.S_mo_447880
import Mathlib

/-!
# The critical exponent for counting A+A−A

A construction with a small Conway alphabet and a separated interval alphabet.
The statement was formalized by taw5. Proof developed for Skywardeyes with OpenAI.
Source: https://mathoverflow.net/questions/447880
-/

namespace MO447880

def baseDigits : Finset ℤ := {0, 2, 3, 4, 7, 11, 12, 14}

def pairValues (f : ℤ → ℤ → ℤ) : List ℤ :=
  [0,2,3,4,7,11,12,14].flatMap fun x =>
    ([0,2,3,4,7,11,12,14] : List ℤ).map (f x)

def tripleValues : List ℤ :=
  (pairValues (· + ·)).flatMap fun x =>
    ([0,2,3,4,7,11,12,14] : List ℤ).map (fun y => x - y)

def histogram (s : List ℤ) (n : ℕ) : List ℕ :=
  (List.range n).map fun index =>
    (s.eraseDups.filter fun x => s.count x = index + 1).length

theorem pair_histograms :
    histogram (pairValues (· + ·)) 8 = [5,13,2,5,0,0,1,0] ∧
    histogram (pairValues (· - ·)) 8 = [2,12,10,0,0,0,0,1] := by
  decide +kernel

theorem triple_histogram :
    histogram tripleValues 27 =
    [2,0,4,2,1,4,0,3,2,2,3,0,1,0,3,3,0,1,2,0,0,0,0,2,2,2,2] := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 8000000 in
  decide +kernel

noncomputable def sumEnergy (p : ℝ) : ℝ :=
  5 + 13 * (2:ℝ)^p + 2 * (3:ℝ)^p + 5 * (4:ℝ)^p + (7:ℝ)^p

noncomputable def diffEnergy (p : ℝ) : ℝ :=
  2 + 12 * (2:ℝ)^p + 10 * (3:ℝ)^p + (8:ℝ)^p

noncomputable def tripleEnergy (p : ℝ) : ℝ :=
  ((histogram tripleValues 27).zipIdx.map fun v => (v.1:ℝ) * ((v.2 + 1:ℕ):ℝ)^p).sum

end MO447880
open scoped BigOperators
namespace MO447880

def digitBases : Fin 6 → ℝ := ![1,2,3,4,7,8]

def profileDiff : Fin 6 → ℝ := ![3,1,-8,5,1,-1]

noncomputable def profile (c : Fin 6 → ℝ) (a x : ℝ) : ℝ :=
  ∑ j, c j * Real.exp ((Real.log (digitBases j) - a)*x)

noncomputable def deriveProfile (c : Fin 6 → ℝ) (a : ℝ) (j : Fin 6) : ℝ :=
  c j * (Real.log (digitBases j) - a)

theorem profile_deriv (c : Fin 6 → ℝ) (a x : ℝ) :
    HasDerivAt (profile c a) (profile (deriveProfile c a) a x) x := by
  unfold profile
  apply HasDerivAt.fun_sum
  intro i hi
  unfold deriveProfile
  simpa only [id_eq, one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using
    (((hasDerivAt_id x).const_mul (Real.log (digitBases i)-a)).exp.const_mul (c i))

theorem profile_scale (c : Fin 6 → ℝ) (a x : ℝ) :
    profile c a x = Real.exp (-a*x) * profile c 0 x := by
  unfold profile
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [sub_zero]
  rw [show (Real.log (digitBases i)-a)*x = -a*x + Real.log (digitBases i)*x by ring, Real.exp_add]
  ring

theorem profile_anti (c : Fin 6 → ℝ) (a : ℝ)
    (h : ∀ x < (1:ℝ), profile (deriveProfile c a) 0 x < 0) :
    StrictAntiOn (profile c a) (Set.Iic (1:ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic _)
  · exact (continuous_iff_continuousAt.mpr (fun x => (profile_deriv c a x).continuousAt)).continuousOn
  · intro x hx
    rw [(profile_deriv c a x).deriv, profile_scale]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (h x (by simpa using hx))

theorem profile_mono (c : Fin 6 → ℝ) (a : ℝ)
    (h : ∀ x < (1:ℝ), 0 < profile (deriveProfile c a) 0 x) :
    StrictMonoOn (profile c a) (Set.Iic (1:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
  · exact (continuous_iff_continuousAt.mpr (fun x => (profile_deriv c a x).continuousAt)).continuousOn
  · intro x hx
    rw [(profile_deriv c a x).deriv, profile_scale]
    exact mul_pos (Real.exp_pos _) (h x (by simpa using hx))

end MO447880

namespace MO447880
private noncomputable abbrev d1 := deriveProfile profileDiff (Real.log 3)
private noncomputable abbrev d2 := deriveProfile d1 (Real.log 4)
private noncomputable abbrev d3 := deriveProfile d2 (Real.log 7)

private theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  calc Real.log 4 = Real.log ((2:ℝ)^2) := by norm_num
       _ = _ := Real.log_pow _ _

private theorem log_eight : Real.log 8 = 3 * Real.log 2 := by
  calc Real.log 8 = Real.log ((2:ℝ)^3) := by norm_num
       _ = _ := Real.log_pow _ _

private theorem log_bounds :
    19 * Real.log 2 < 12 * Real.log 3 ∧ 5 * Real.log 3 < 8 * Real.log 2 ∧
    11 * Real.log 2 < 4 * Real.log 7 ∧ 16 * Real.log 7 < 45 * Real.log 2 := by
  refine ⟨?_,?_,?_,?_⟩
  · have h := Real.log_lt_log (by norm_num : 0 < (2:ℝ)^19) (by norm_num : (2:ℝ)^19<3^12)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  · have h := Real.log_lt_log (by norm_num : 0 < (3:ℝ)^5) (by norm_num : (3:ℝ)^5<2^8)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  · have h := Real.log_lt_log (by norm_num : 0 < (2:ℝ)^11) (by norm_num : (2:ℝ)^11<7^4)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  · have h := Real.log_lt_log (by norm_num : 0 < (7:ℝ)^16) (by norm_num : (7:ℝ)^16<2^45)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h

private theorem h1_at_one : profile d1 0 1 < 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := log_bounds
  norm_num [profile, d1, deriveProfile, digitBases, profileDiff, Fin.sum_univ_succ,
    Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_log (by norm_num : (0:ℝ)<3),
    Real.exp_log (by norm_num : (0:ℝ)<4), Real.exp_log (by norm_num : (0:ℝ)<7),
    Real.exp_log (by norm_num : (0:ℝ)<8)]
  rw [log_four, log_eight]
  linarith

end MO447880

namespace MO447880
private theorem h2_at_one : 0 < profile d2 0 1 := by
  obtain ⟨h1,h2,h3,h4⟩ := log_bounds
  have hA := Real.log_pos (by norm_num : (1:ℝ)<2)
  norm_num [profile, d2, d1, deriveProfile, digitBases, profileDiff, Fin.sum_univ_succ,
    Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_log (by norm_num : (0:ℝ)<3),
    Real.exp_log (by norm_num : (0:ℝ)<4), Real.exp_log (by norm_num : (0:ℝ)<7),
    Real.exp_log (by norm_num : (0:ℝ)<8)]
  rw [log_four, log_eight]
  have hBA : 0 ≤ 2 * Real.log 3 - 3 * Real.log 2 := by linarith
  have hCB : 0 ≤ Real.log 7 - Real.log 3 - Real.log 2 := by linarith
  have hCA : 0 ≤ Real.log 7 - 2 * Real.log 2 := by linarith
  have hCA' : 0 ≤ 4 * (Real.log 7 - 2 * Real.log 2) - 3 * Real.log 2 := by linarith
  nlinarith [sq_pos_of_pos hA, mul_nonneg hBA hA.le, mul_nonneg hCB hCA,
    mul_nonneg hCA' hA.le]

private theorem h3_negative (x : ℝ) : profile d3 0 x < 0 := by
  have hA := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hB := Real.log_pos (by norm_num : (1:ℝ)<3)
  have hC := Real.log_pos (by norm_num : (1:ℝ)<4)
  have hD := Real.log_pos (by norm_num : (1:ℝ)<7)
  have h23 := Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3)
  have h24 := Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<4)
  have h27 := Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<7)
  have h38 := Real.log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<8)
  have h48 := Real.log_lt_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ)<8)
  have h78 := Real.log_lt_log (by norm_num : (0:ℝ)<7) (by norm_num : (7:ℝ)<8)
  have n2 := mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (sub_neg.mpr h23) (sub_neg.mpr h24)) (sub_neg.mpr h27)
  have n8 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h38) (sub_pos.mpr h48)) (sub_pos.mpr h78)
  have n1 := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<3) hB) hC) hD
  norm_num [profile, d3, d2, d1, deriveProfile, digitBases, profileDiff, Fin.sum_univ_succ]
  linarith [mul_neg_of_neg_of_pos n2 (Real.exp_pos (Real.log 2*x)),
            mul_neg_of_neg_of_pos n8 (Real.exp_pos (Real.log 8*x))]

end MO447880

namespace MO447880
private theorem h2_positive (x : ℝ) (hx : x < 1) : 0 < profile d2 0 x := by
  have h := profile_anti d2 (Real.log 7) (fun y _ => h3_negative y)
  have hh := h (show x ∈ Set.Iic (1:ℝ) from hx.le) (show (1:ℝ) ∈ Set.Iic 1 from (show (1:ℝ) ≤ 1 from le_rfl)) hx
  rw [profile_scale d2 (Real.log 7) 1, profile_scale d2 (Real.log 7) x] at hh
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp
    (lt_trans (mul_pos (Real.exp_pos _) h2_at_one) hh)

private theorem h1_negative (x : ℝ) (hx : x < 1) : profile d1 0 x < 0 := by
  have h := profile_mono d1 (Real.log 4) h2_positive
  have hh := h (show x ∈ Set.Iic (1:ℝ) from hx.le) (show (1:ℝ) ∈ Set.Iic 1 from (show (1:ℝ) ≤ 1 from le_rfl)) hx
  rw [profile_scale d1 (Real.log 4) 1, profile_scale d1 (Real.log 4) x] at hh
  by_contra! hh0
  exact (not_le.mpr (lt_trans hh (mul_neg_of_pos_of_neg (Real.exp_pos _) h1_at_one)))
    (mul_nonneg (Real.exp_pos _).le hh0)

theorem sumEnergy_gt_diffEnergy (p : ℝ) (hp : p < 1) : diffEnergy p < sumEnergy p := by
  have h := profile_anti profileDiff (Real.log 3) h1_negative
  have hh := h (show p ∈ Set.Iic (1:ℝ) from hp.le) (show (1:ℝ) ∈ Set.Iic 1 from (show (1:ℝ) ≤ 1 from le_rfl)) hp
  have hAtOne : profile profileDiff 0 1 = 0 := by
    norm_num [profile, digitBases, profileDiff, Fin.sum_univ_succ,
      Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_log (by norm_num : (0:ℝ)<3),
      Real.exp_log (by norm_num : (0:ℝ)<4), Real.exp_log (by norm_num : (0:ℝ)<7),
      Real.exp_log (by norm_num : (0:ℝ)<8)]
  rw [profile_scale profileDiff (Real.log 3) 1, profile_scale profileDiff (Real.log 3) p,
      hAtOne, mul_zero] at hh
  have hpos := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hh
  norm_num [profile, digitBases, profileDiff, Fin.sum_univ_succ] at hpos
  unfold diffEnergy sumEnergy
  simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3), Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<7), Real.rpow_def_of_pos (by norm_num : (0:ℝ)<8)]
  linarith

end MO447880

open scoped BigOperators
namespace MO447880

noncomputable def fiberCount {X Y : Type*} [Fintype X] (f : X → Y) (x : X) : ℕ :=
  Nat.card {y // f y = f x}

noncomputable def energy {X Y : Type*} [Fintype X] (f : X → Y) (p : ℝ) : ℝ :=
  ∑ x, ((fiberCount f x : ℕ) : ℝ) ^ (p - 1)

def powMap {X Y : Type*} (f : X → Y) (k : ℕ) (v : Fin k → X) : Fin k → Y :=
  fun i => f (v i)

def fiberPowEquiv {X Y : Type*} {k : ℕ} (f : X → Y) (v : Fin k → X) :
    {w // powMap f k w = powMap f k v} ≃ (∀ i, {z // f z = f (v i)}) where
  toFun w i := ⟨w.1 i, congrFun w.2 i⟩
  invFun z := ⟨fun i => (z i).1,funext (fun i => (z i).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_pos {X Y : Type*} [Fintype X] (f : X → Y) (x : X) :
    0 < fiberCount f x := by
  have : Nonempty {y // f y = f x} := ⟨⟨x,rfl⟩⟩
  exact Nat.card_pos

theorem fiberPow {X Y : Type*} [Fintype X] (f : X → Y) (k : ℕ) (v : Fin k → X) :
    fiberCount (powMap f k) v = ∏ i, fiberCount f (v i) := by
  classical
  simp only [fiberCount, Nat.card_congr (fiberPowEquiv f v), Nat.card_pi]

theorem energyPow {X Y : Type*} [Fintype X] (f : X → Y) (k : ℕ) (p : ℝ) :
    energy (powMap f k) p = energy f p ^ k := by
  classical
  unfold energy
  simp only [fiberPow, Nat.cast_prod]
  have h (v : Fin k → X) :
      (∏ i, (fiberCount f (v i) : ℝ)) ^ (p - 1) =
      ∏ i, ((fiberCount f (v i) : ℝ)) ^ (p - 1) := by
    exact (Real.finsetProd_rpow Finset.univ (fun i => (fiberCount f (v i) : ℝ)) (fun _ _ => by positivity) _).symm
  simp_rw [h]
  exact (Fintype.sum_pow (fun x => (fiberCount f x : ℝ) ^ (p-1)) k).symm

end MO447880

namespace MO447880
open scoped BigOperators

theorem count_mono {X Y Z : Type*} [Fintype X] (f : X → Y) (g : X → Z)
    (h : ∀ a b, f a = f b → g a = g b) (x : X) :
    fiberCount f x ≤ fiberCount g x := by
  apply Nat.card_le_card_of_injective (fun (y : {y // f y = f x}) =>
    (⟨y.val, h y.val x y.property⟩ : {y // g y = g x}))
  intro a b he
  exact Subtype.ext (congrArg (fun u : {y // g y = g x} => u.1) he)

theorem energy_mono {X Y Z : Type*} [Fintype X] (f : X → Y) (g : X → Z)
    (h : ∀ a b, f a = f b → g a = g b) {p : ℝ} (hp : p ≤ 1) :
    energy g p ≤ energy f p := by
  apply Finset.sum_le_sum
  intro x _
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast count_pos f x)
    (by exact_mod_cast count_mono f g h x) (by linarith)

theorem count_reindex {X A Y : Type*} [Fintype X] [Fintype A] (e : X ≃ A)
    (f : A → Y) (x : X) : fiberCount (f ∘ e) x = fiberCount f (e x) := by
  apply Nat.card_congr
  exact { toFun := fun y => ⟨e y.1, y.2⟩
          invFun := fun a => ⟨e.symm a.1, by simpa using a.2⟩
          left_inv := fun y => by simp
          right_inv := fun y => by simp }

theorem energy_reindex {X A Y : Type*} [Fintype X] [Fintype A] (e : X ≃ A)
    (f : A → Y) (p : ℝ) : energy (f ∘ e) p = energy f p := by
  unfold energy
  simp_rw [count_reindex]
  exact e.sum_comp (fun a => ((fiberCount f a : ℕ) : ℝ)^(p-1))

theorem freeCount {X A Y : Type*} [Fintype X] [Fintype A] (f : X → Y) (t : X × A) :
    fiberCount (fun u : X × A => (f u.1,u.2)) t = fiberCount f t.1 := by
  apply Nat.card_congr
  exact { toFun := fun u => ⟨u.1.1,congrArg Prod.fst u.2⟩
          invFun := fun x => ⟨(x.1,t.2),Prod.ext x.2 rfl⟩
          left_inv := fun u => Subtype.ext (Prod.ext rfl (congrArg Prod.snd u.2).symm)
          right_inv := fun _ => rfl }

theorem energy_free {X A Y : Type*} [Fintype X] [Fintype A] (f : X → Y) (p : ℝ) :
    energy (fun u : X × A => (f u.1,u.2)) p = Fintype.card A * energy f p := by
  classical
  unfold energy
  simp_rw [freeCount]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.mul_sum]

end MO447880

namespace MO447880
open scoped BigOperators

abbrev Ltr := Fin 8
abbrev Pair := Ltr × Ltr

def bVal : Ltr → ℤ := ![0,2,3,4,7,11,12,14]
def iVal (i : Ltr) : ℤ := i.val

inductive Kind where | bsum | bdiff | isum | idiff
  deriving DecidableEq

def pairFn (t : Kind) (x : Pair) : ℤ :=
  match t with
  | .bsum => bVal x.1 + bVal x.2
  | .bdiff => bVal x.1 - bVal x.2
  | .isum => iVal x.1 + iVal x.2
  | .idiff => iVal x.1 - iVal x.2

def recSize (t : Kind) (x : Pair) : ℕ :=
  (Finset.univ.filter fun y => pairFn t y = pairFn t x).card

theorem recSize_lt : ∀ (t : Kind) (x : Pair), recSize t x < 9 := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 4000000 in
  intro t
  cases t <;> decide +kernel

def recKey (t : Kind) (x : Pair) : Fin 9 := ⟨recSize t x,recSize_lt t x⟩

def freq (t : Kind) : Fin 9 → ℕ :=
  match t with
  | .bsum => ![0,5,26,6,20,0,0,7,0]
  | .bdiff => ![0,2,24,30,0,0,0,0,8]
  | .isum | .idiff => ![0,2,4,6,8,10,12,14,8]

theorem histogram_check : ∀ (t : Kind) (j : Fin 9),
  (Finset.univ.filter fun x => recKey t x = j).card = freq t j := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 5000000 in
  intro t
  cases t <;> decide +kernel

theorem pairEnergy (t : Kind) (p : ℝ) :
    energy (pairFn t) p = ∑ j : Fin 9, (freq t j : ℝ) * (j.val : ℝ)^(p-1) := by
  classical
  have hc (x : Pair) : fiberCount (pairFn t) x = (recKey t x).val := by
    unfold fiberCount recKey recSize
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold energy
  simp_rw [hc]
  rw [← Finset.sum_fiberwise Finset.univ (recKey t) (fun x => (((recKey t x).val : ℕ) : ℝ) ^ (p-1))]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x => recKey t x = j), ((j.val : ℕ) : ℝ) ^ (p-1) :=
      Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, histogram_check]

theorem pair_bsum (p : ℝ) : energy (pairFn .bsum) p = sumEnergy p := by
  rw [pairEnergy]
  norm_num [Fin.sum_univ_succ, freq, sumEnergy, Real.rpow_sub_one]
  ring

theorem pair_bdiff (p : ℝ) : energy (pairFn .bdiff) p = diffEnergy p := by
  rw [pairEnergy]
  norm_num [Fin.sum_univ_succ, freq, diffEnergy, Real.rpow_sub_one]
  ring

theorem pair_iBound (t : Kind) (hi : t = .isum ∨ t = .idiff) {p : ℝ} (hp : p < 1) :
    energy (pairFn t) p ≤ energy (pairFn .bdiff) p := by
  have h (a b : ℝ) (ha : 0<a) (hab : a≤b) : b^(p-1) ≤ a^(p-1) :=
    Real.rpow_le_rpow_of_nonpos ha hab (by linarith)
  rw [pairEnergy,pairEnergy]
  rcases hi with rfl|rfl <;> norm_num [Fin.sum_univ_succ, freq] <;>
    linarith [h 2 3 (by norm_num) (by norm_num),h 3 4 (by norm_num) (by norm_num),
      h 3 5 (by norm_num) (by norm_num),h 3 6 (by norm_num) (by norm_num),
      h 3 7 (by norm_num) (by norm_num)]

end MO447880

namespace MO447880
abbrev LetterTriple := Ltr × Ltr × Ltr
abbrev Pattern := Bool × Bool × Bool

def digit (b : Bool) (i : Ltr) : ℤ := if b then 64 * iVal i else bVal i
def digitSigned (t : Pattern) (v : LetterTriple) : ℤ :=
  digit t.1 v.1 + digit t.2.1 v.2.1 - digit t.2.2 v.2.2
def negPattern : Pattern := (false,false,true)

private def ab_c : LetterTriple ≃ Pair × Ltr where
  toFun v := ((v.1,v.2.1),v.2.2)
  invFun v := (v.1.1,v.1.2,v.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def ac_b : LetterTriple ≃ Pair × Ltr where
  toFun v := ((v.1,v.2.2),v.2.1)
  invFun v := (v.1.1,v.2,v.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def bc_a : LetterTriple ≃ Pair × Ltr where
  toFun v := ((v.2.1,v.2.2),v.1)
  invFun v := (v.2,v.1.1,v.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def arrange : Pattern → LetterTriple ≃ Pair × Ltr
  | (false,false,true) | (true,true,false) => ab_c
  | (false,true,true) | (true,false,false) => bc_a
  | _ => ac_b

private def pairKind : Pattern → Kind
  | (false,false,true) => .bsum
  | (true,true,false) => .isum
  | (false,true,true) | (true,false,true) | (true,true,true) => .idiff
  | _ => .bdiff

private def classKey (t : Pattern) (v : LetterTriple) : ℤ × Ltr :=
  (pairFn (pairKind t) ((arrange t v).1), (arrange t v).2)

private theorem key_preserves (t : Pattern) (v w : LetterTriple)
    (h : classKey t v = classKey t w) : digitSigned t v = digitSigned t w := by
  rcases v with ⟨i,j,k⟩
  rcases w with ⟨a,b,c⟩
  rcases t with ⟨r,s,u⟩
  cases r <;> cases s <;> cases u <;>
    simp only [classKey, arrange, pairKind, ab_c, ac_b, bc_a, Equiv.coe_fn_mk,
      pairFn, Prod.mk.injEq, digitSigned, digit, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
    obtain ⟨h,hfree⟩ := h <;> subst_vars <;> omega

theorem bVal_bounds : ∀ i : Ltr, 0 ≤ bVal i ∧ bVal i ≤ 14 := by decide +kernel

theorem digit_bounds (b : Bool) (i : Ltr) : 0 ≤ digit b i ∧ digit b i ≤ 448 := by
  cases b
  · have h := bVal_bounds i
    simp [digit]; omega
  · simp only [digit, if_true, iVal]
    have h := i.isLt
    omega

theorem digit_injective (b : Bool) : Function.Injective (digit b) := by
  cases b <;> decide +kernel

theorem digitSigned_bounds (t : Pattern) (v : LetterTriple) :
    -512 ≤ digitSigned t v ∧ digitSigned t v < 1536 := by
  have h₁ := digit_bounds t.1 v.1
  have h₂ := digit_bounds t.2.1 v.2.1
  have h₃ := digit_bounds t.2.2 v.2.2
  unfold digitSigned
  omega

private theorem negative_recovers (v w : LetterTriple) (h : digitSigned negPattern v = digitSigned negPattern w) :
    classKey negPattern v = classKey negPattern w := by
  rcases v with ⟨i,j,k⟩
  rcases w with ⟨a,b,c⟩
  change bVal i + bVal j - 64*iVal k = bVal a + bVal b - 64*iVal c at h
  change (bVal i+bVal j,k) = (bVal a+bVal b,c)
  obtain ⟨hi,hi'⟩ := bVal_bounds i
  obtain ⟨hj,hj'⟩ := bVal_bounds j
  obtain ⟨ha,ha'⟩ := bVal_bounds a
  obtain ⟨hb,hb'⟩ := bVal_bounds b
  have hkc : iVal k = iVal c := by omega
  refine Prod.ext (by omega) (Fin.ext ?_)
  change k.val = c.val
  unfold iVal at hkc
  exact_mod_cast hkc

private theorem keyEnergy (t : Pattern) (p : ℝ) :
    energy (classKey t) p = 8 * energy (pairFn (pairKind t)) p := by
  have hre := energy_reindex (arrange t) (fun u : Pair × Ltr => (pairFn (pairKind t) u.1,u.2)) p
  change energy (classKey t) p = _ at hre
  rw [hre, energy_free]
  simp

theorem digitEnergy_negative {p : ℝ} (hp : p < 1) :
    energy (digitSigned negPattern) p = 8 * sumEnergy p := by
  calc
    _ = energy (classKey negPattern) p := le_antisymm
      (energy_mono _ _ (key_preserves negPattern) hp.le)
      (energy_mono _ _ negative_recovers hp.le)
    _ = _ := by rw [keyEnergy]; change 8 * energy (pairFn .bsum) p = _; rw [pair_bsum]

theorem digitEnergy_positive (t : Pattern) (ht : t ≠ negPattern) {p : ℝ} (hp : p < 1) :
    energy (digitSigned t) p ≤ 8 * diffEnergy p := by
  refine (energy_mono _ _ (key_preserves t) hp.le).trans ?_
  rw [keyEnergy, ← pair_bdiff]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  suffices (pairKind t = .bdiff ∨ pairKind t = .isum ∨ pairKind t = .idiff) by
    rcases this with h | h
    · rw [h]
    · exact pair_iBound (pairKind t) h hp
  rcases t with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp_all [negPattern, pairKind]

end MO447880

namespace MO447880

def encode : (k : ℕ) → (Fin k → ℤ) → ℤ
  | 0, _ => 0
  | k+1, v => v 0 + 2048 * encode k (fun i => v i.succ)

theorem encode_injective_bounded {k : ℕ} (v w : Fin k → ℤ)
    (hv : ∀ i, -512 ≤ v i ∧ v i < 1536) (hw : ∀ i, -512 ≤ w i ∧ w i < 1536)
    (h : encode k v = encode k w) : v = w := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    simp only [encode] at h
    have hv' := hv 0
    have hw' := hw 0
    have hz : v 0 = w 0 := by omega
    have ht : encode k (fun i => v i.succ) = encode k (fun i => w i.succ) := by omega
    have hs := ih (fun i => v i.succ) (fun i => w i.succ) (fun i => hv _) (fun i => hw _) ht
    exact funext fun i => Fin.cases hz (fun i => congrFun hs i) i

theorem encode_addsub (k : ℕ) (a b c : Fin k → ℤ) :
    encode k a + encode k b - encode k c =
    encode k (fun i => a i + b i - c i) := by
  induction k with
  | zero => simp [encode]
  | succ k ih =>
    simp only [encode]
    rw [← ih (fun i => a i.succ) (fun i => b i.succ) (fun i => c i.succ)]
    ring

theorem encode_bound {k : ℕ} (v : Fin k → ℤ) (hv : ∀ i, -512 ≤ v i ∧ v i < 1536) :
    -(2048:ℤ)^k < encode k v ∧ encode k v < (2048:ℤ)^k := by
  induction k with
  | zero => norm_num [encode]
  | succ k ih =>
    have e := ih (fun i => v i.succ) (fun i => hv i.succ)
    have h := hv 0
    simp only [encode, pow_succ]
    omega

end MO447880

namespace MO447880

def wordTag (b : Bool) : ℤ := if b then 7 else 2

def wordValue {k : ℕ} (b : Bool) (v : Fin k → ℤ) : ℤ :=
  wordTag b * 2048^k + encode k v

def signedTag (a b c : Bool) : ℤ := wordTag a + wordTag b - wordTag c

theorem wordValue_positive {k : ℕ} (b : Bool) (v : Fin k → ℤ)
    (hv : ∀ i, -512 ≤ v i ∧ v i < 1536) : 0 < wordValue b v := by
  have h := (encode_bound v hv).1
  have hp : (0:ℤ) < 2048^k := by positivity
  cases b <;> simp only [wordValue, wordTag, Bool.false_eq_true, if_false, if_true] <;> omega

theorem wordValue_injective {k : ℕ} {a b : Bool} {v w : Fin k → ℤ}
    (hv : ∀ i, -512 ≤ v i ∧ v i < 1536) (hw : ∀ i, -512 ≤ w i ∧ w i < 1536)
    (h : wordValue a v = wordValue b w) : a = b ∧ v = w := by
  have ev := encode_bound v hv
  have ew := encode_bound w hw
  have hp : (0:ℤ) < 2048^k := by positivity
  unfold wordValue at h
  have hab : a = b := by
    cases a <;> cases b <;> simp [wordTag] at * <;> omega
  subst b
  exact ⟨rfl, encode_injective_bounded v w hv hw (by omega)⟩

theorem wordValue_sum {k : ℕ} (a b c : Bool) (u v w : Fin k → ℤ) :
    wordValue a u + wordValue b v - wordValue c w =
      signedTag a b c * 2048^k + encode k (fun i => u i + v i - w i) := by
  unfold wordValue signedTag
  rw [← encode_addsub]
  ring

theorem wordValue_sum_sign {k : ℕ} (a b c : Bool) (u v w : Fin k → ℤ)
    (h : ∀ i, -512 ≤ u i + v i - w i ∧ u i + v i - w i < 1536) :
    (if a = false ∧ b = false ∧ c = true then
      wordValue a u + wordValue b v - wordValue c w < 0
    else
      0 < wordValue a u + wordValue b v - wordValue c w) := by
  have e := encode_bound (fun i => u i + v i - w i) h
  have hp : (0:ℤ) < 2048^k := by positivity
  cases a <;> cases b <;> cases c <;> simp [wordValue_sum, signedTag, wordTag] <;> omega

theorem wordValue_sum_fiber {k : ℕ} (a b c : Bool)
    (u v w u' v' w' : Fin k → ℤ)
    (h : ∀ i, -512 ≤ u i + v i - w i ∧ u i + v i - w i < 1536)
    (h' : ∀ i, -512 ≤ u' i + v' i - w' i ∧ u' i + v' i - w' i < 1536) :
    wordValue a u + wordValue b v - wordValue c w =
      wordValue a u' + wordValue b v' - wordValue c w' ↔
      ∀ i, u i + v i - w i = u' i + v' i - w' i := by
  simp only [wordValue_sum, add_right_inj]
  exact ⟨fun eq i => congrFun (encode_injective_bounded _ _ h h' eq) i,
    fun eq => congrArg (encode k) (funext eq)⟩

end MO447880

namespace MO447880

abbrev Word (k : ℕ) := Bool × (Fin k → Ltr)
abbrev IndexedTriple (k : ℕ) := Pattern × (Fin k → LetterTriple)

def wordInt {k : ℕ} (x : Word k) : ℤ :=
  wordValue x.1 (fun i => digit x.1 (x.2 i))

private theorem wordDigit_bounds {k : ℕ} (x : Word k) :
    ∀ i, -512 ≤ digit x.1 (x.2 i) ∧ digit x.1 (x.2 i) < 1536 := by
  intro i
  have h := digit_bounds x.1 (x.2 i)
  omega

theorem wordInt_pos {k : ℕ} (x : Word k) : 0 < wordInt x :=
  wordValue_positive _ _ (wordDigit_bounds x)

theorem wordInt_injective (k : ℕ) : Function.Injective (@wordInt k) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ e
  obtain ⟨rfl, h⟩ := wordValue_injective (wordDigit_bounds (a,u)) (wordDigit_bounds (b,v)) e
  exact Prod.ext rfl (funext fun i => digit_injective a (congrFun h i))

def wordNat {k : ℕ} (x : Word k) : ℕ := (wordInt x).toNat

theorem wordNat_cast {k : ℕ} (x : Word k) : (wordNat x : ℤ) = wordInt x :=
  Int.toNat_of_nonneg (wordInt_pos x).le

def witnessNat (k : ℕ) : Finset ℕ := Finset.univ.image (@wordNat k)
noncomputable def witnessReal (k : ℕ) : Finset ℝ :=
  (witnessNat k).image (fun n : ℕ => (n : ℝ))

theorem witnessNat_pos (k : ℕ) (b : ℕ) (hb : b ∈ witnessNat k) : 0 < b := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
  exact_mod_cast (wordNat_cast x).symm ▸ wordInt_pos x

private def wordReal {k : ℕ} (x : Word k) : ℝ := wordInt x

private theorem wordReal_mem {k : ℕ} (x : Word k) : wordReal x ∈ witnessReal k := by
  apply Finset.mem_image.mpr
  exact ⟨wordNat x, Finset.mem_image_of_mem _ (Finset.mem_univ x), by
    unfold wordReal
    exact_mod_cast wordNat_cast x⟩

noncomputable def wordEquiv (k : ℕ) : Word k ≃ ↥(witnessReal k) :=
  Equiv.ofBijective (fun x => ⟨wordReal x, wordReal_mem x⟩) (by
    constructor
    · intro x y h
      apply wordInt_injective k
      have e : wordReal x = wordReal y := congrArg Subtype.val h
      unfold wordReal at e
      exact_mod_cast e
    · rintro ⟨r,hr⟩
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hn
      refine ⟨x, Subtype.ext ?_⟩
      change ((wordInt x : ℤ) : ℝ) = (wordNat x : ℝ)
      exact_mod_cast (wordNat_cast x).symm)

def wordRearrange (k : ℕ) : IndexedTriple k ≃ (Word k × Word k × Word k) where
  toFun u := ((u.1.1,fun i => (u.2 i).1),
    (u.1.2.1,fun i => (u.2 i).2.1), (u.1.2.2,fun i => (u.2 i).2.2))
  invFun w := ((w.1.1,w.2.1.1,w.2.2.1),fun i => (w.1.2 i,w.2.1.2 i,w.2.2.2 i))
  left_inv _ := rfl
  right_inv _ := rfl

private def tripleSubtype (A : Finset ℝ) :
    (↥A × ↥A × ↥A) ≃ ↥(A ×ˢ (A ×ˢ A)) where
  toFun w := ⟨(w.1.val,w.2.1.val,w.2.2.val),
    Finset.mem_product.mpr ⟨w.1.property, Finset.mem_product.mpr ⟨w.2.1.property,w.2.2.property⟩⟩⟩
  invFun t := (⟨t.val.1, (Finset.mem_product.mp t.property).1⟩,
    ⟨t.val.2.1,(Finset.mem_product.mp (Finset.mem_product.mp t.property).2).1⟩,
    ⟨t.val.2.2,(Finset.mem_product.mp (Finset.mem_product.mp t.property).2).2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def tripleEquiv (k : ℕ) :
    IndexedTriple k ≃ ↥(witnessReal k ×ˢ (witnessReal k ×ˢ witnessReal k)) :=
  (wordRearrange k).trans (((wordEquiv k).prodCongr
    ((wordEquiv k).prodCongr (wordEquiv k))).trans (tripleSubtype (witnessReal k)))

theorem tripleEquiv_value (k : ℕ) (u : IndexedTriple k) :
    (tripleEquiv k u).val.1 + (tripleEquiv k u).val.2.1 - (tripleEquiv k u).val.2.2 =
      ((wordValue u.1.1 (fun i => digit u.1.1 (u.2 i).1) +
        wordValue u.1.2.1 (fun i => digit u.1.2.1 (u.2 i).2.1) -
        wordValue u.1.2.2 (fun i => digit u.1.2.2 (u.2 i).2.2) : ℤ) : ℝ) := by
  push_cast
  rfl

theorem choose_power {p C : ℝ} (hp : p < 1) :
    ∃ k : ℕ, C * (7 * (8 * diffEnergy p)^k) < (8 * sumEnergy p)^k := by
  have hd : 0 < 8 * diffEnergy p := by unfold diffEnergy; positivity
  have hs := sumEnergy_gt_diffEnergy p hp
  have hr : 1 < (8 * sumEnergy p) / (8 * diffEnergy p) := (one_lt_div hd).mpr (by linarith)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C*7) hr
  refine ⟨k, ?_⟩
  rw [div_pow] at hk
  have h := (lt_div_iff₀ (pow_pos hd k)).mp hk
  linarith only [h]

end MO447880

open scoped BigOperators
namespace MO447880

def encodedValue (k : ℕ) (t : Pattern) (v : Fin k → LetterTriple) : ℤ :=
  wordValue t.1 (fun i => digit t.1 (v i).1) +
  wordValue t.2.1 (fun i => digit t.2.1 (v i).2.1) -
  wordValue t.2.2 (fun i => digit t.2.2 (v i).2.2)

noncomputable def finiteSideMass {X Y : Type*} [Fintype X] (f : X → Y)
    (s : Y → Prop) (p : ℝ) : ℝ := by
  classical
  exact ∑ x, if s (f x) then (fiberCount f x : ℝ) ^ (p-1) else 0

private theorem encoded_sign (k : ℕ) (t : Pattern) (v : Fin k → LetterTriple) :
    if t = negPattern then encodedValue k t v < 0 else 0 < encodedValue k t v := by
  obtain ⟨a,b,c⟩ := t
  have h := wordValue_sum_sign a b c (fun i => digit a (v i).1)
    (fun i => digit b (v i).2.1) (fun i => digit c (v i).2.2)
    (fun i => digitSigned_bounds (a,b,c) (v i))
  cases a <;> cases b <;> cases c <;> simpa [negPattern, encodedValue] using h

theorem encoded_negative_iff (k : ℕ) (t : Pattern) (v : Fin k → LetterTriple) :
    encodedValue k t v < 0 ↔ t = negPattern := by
  have h := encoded_sign k t v
  by_cases ht : t = negPattern <;> simp_all
  omega

theorem encoded_positive_iff (k : ℕ) (t : Pattern) (v : Fin k → LetterTriple) :
    0 < encodedValue k t v ↔ t ≠ negPattern := by
  have h := encoded_sign k t v
  by_cases ht : t = negPattern <;> simp_all
  omega

theorem encoded_fiber_iff (k : ℕ) (t : Pattern) (v w : Fin k → LetterTriple) :
    encodedValue k t v = encodedValue k t w ↔
      powMap (digitSigned t) k v = powMap (digitSigned t) k w := by
  rw [funext_iff]
  exact wordValue_sum_fiber t.1 t.2.1 t.2.2 _ _ _ _ _ _
    (fun i => digitSigned_bounds t (v i)) (fun i => digitSigned_bounds t (w i))

theorem encoded_class_energy (k : ℕ) (t : Pattern) (p : ℝ) :
    energy (encodedValue k t) p = (energy (digitSigned t) p)^k := by
  rw [← energyPow]
  unfold energy
  apply Finset.sum_congr rfl
  intro v _
  rw [le_antisymm (count_mono _ _ (fun a b => (encoded_fiber_iff k t a b).mp) v)
    (count_mono _ _ (fun a b => (encoded_fiber_iff k t a b).mpr) v)]

private theorem slice_count_le {T X Y : Type*} [Fintype T] [Fintype X]
    (F : T → X → Y) (t : T) (v : X) :
    fiberCount (F t) v ≤ fiberCount (Function.uncurry F) (t,v) := by
  apply Nat.card_le_card_of_injective (fun x : {x // F t x = F t v} =>
    (⟨(t,x.val),x.property⟩ : {y // Function.uncurry F y = F t v}))
  intro x y h
  exact Subtype.ext (congrArg (fun z : {y // Function.uncurry F y = F t v} => z.val.2) h)

private theorem negative_count (k : ℕ) (v : Fin k → LetterTriple) :
    fiberCount (Function.uncurry (encodedValue k)) (negPattern,v) =
      fiberCount (encodedValue k negPattern) v := by
  apply le_antisymm _ (slice_count_le _ _ _)
  let F := encodedValue k
  let Z := {y : Pattern × (Fin k → LetterTriple) // F y.1 y.2 = F negPattern v}
  have ht (y : Z) : y.val.1 = negPattern := by
    apply (encoded_negative_iff k y.val.1 y.val.2).mp
    change F y.val.1 y.val.2 < 0
    rw [y.property]
    exact (encoded_negative_iff k _ _).mpr rfl
  let h (y : Z) : F negPattern y.val.2 = F negPattern v := by
    simpa only [ht y] using y.property
  apply Nat.card_le_card_of_injective (fun y : Z =>
    (⟨y.val.2,h y⟩ : {x // F negPattern x = F negPattern v}))
  intro a b hab
  exact Subtype.ext (Prod.ext ((ht a).trans (ht b).symm)
    (congrArg (fun z : {x // F negPattern x = F negPattern v} => z.val) hab))

theorem encoded_negative_mass (k : ℕ) {p : ℝ} (hp : p < 1) :
    finiteSideMass (Function.uncurry (encodedValue k)) (fun y => y < 0) p =
      (8 * sumEnergy p)^k := by
  classical
  unfold finiteSideMass
  simp only [Fintype.sum_prod_type, Function.uncurry_apply_pair, encoded_negative_iff,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw [negative_count]
  exact (encoded_class_energy k negPattern p).trans (congrArg (fun r : ℝ => r^k) (digitEnergy_negative hp))

theorem encoded_positive_mass_le (k : ℕ) {p : ℝ} (hp : p < 1) :
    finiteSideMass (Function.uncurry (encodedValue k)) (fun y => 0 < y) p ≤
      7*(8 * diffEnergy p)^k := by
  classical
  unfold finiteSideMass
  rw [Fintype.sum_prod_type]
  simp only [Function.uncurry_apply_pair, encoded_positive_iff,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  calc
    _ ≤ ∑ t : Pattern, if t ≠ negPattern then (8 * diffEnergy p)^k else 0 := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : t = negPattern
      · simp [ht]
      · simp only [if_pos ht]
        calc
          _ ≤ energy (encodedValue k t) p := by
            apply Finset.sum_le_sum
            intro v _
            exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast count_pos (encodedValue k t) v)
              (by exact_mod_cast slice_count_le (encodedValue k) t v) (by linarith)
          _ ≤ _ := by
            rw [encoded_class_energy]
            apply pow_le_pow_left₀ _ (digitEnergy_positive t ht hp)
            unfold energy
            exact Finset.sum_nonneg fun v _ => Real.rpow_nonneg (by positivity) _
    _ = _ := by simp [Fintype.sum_prod_type, negPattern]; ring

end MO447880

namespace MO447880
open OMA.S_mo_447880
open scoped BigOperators Classical
noncomputable section

theorem mass_by_triples (A : Finset ℝ) (p : ℝ) (s : ℝ → Prop) :
    mass A p s = ∑ t ∈ triples A, if s (signedValue t)
      then (multiplicity A (signedValue t) : ℝ) ^ (p-1) else 0 := by
  classical
  let T := triples A
  let V := T.image signedValue
  let w (z : ℝ) := if s z then (multiplicity A z : ℝ) ^ (p-1) else 0
  have him (t : Triple) (ht : t ∈ T) : signedValue t ∈ V :=
    Finset.mem_image_of_mem signedValue ht
  have pos {z : ℝ} (hz : z ∈ V) : 0 < multiplicity A z := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
  change (∑ z ∈ V.filter s, (multiplicity A z : ℝ)^p) = ∑ t ∈ T, w (signedValue t)
  rw [Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to him (fun t => w (signedValue t))]
  apply Finset.sum_congr rfl
  intro z hz
  have he : (∑ t ∈ T.filter (fun t => signedValue t = z), w (signedValue t)) =
      ∑ _t ∈ T.filter (fun t => signedValue t = z), w z :=
    Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2])
  rw [he,Finset.sum_const,nsmul_eq_mul]
  change (if s z then (multiplicity A z : ℝ)^p else 0) = (multiplicity A z : ℝ) * w z
  by_cases hs : s z
  · have hn : (multiplicity A z : ℝ) ≠ 0 := by exact_mod_cast (pos hz).ne'
    simp only [w,if_pos hs,Real.rpow_sub_one hn]
    field_simp
  · simp [w,hs]

theorem multiplicity_eq_fiberCount {X : Type*} [Fintype X] (A : Finset ℝ)
    (e : X ≃ ↥(triples A)) (x : X) :
    multiplicity A (signedValue (e x).val) =
      fiberCount (fun y => signedValue (e y).val) x := by
  classical
  let U := (triples A).filter (fun t => signedValue t = signedValue (e x).val)
  let equiv : {y // signedValue (e y).val = signedValue (e x).val} ≃ ↥U :=
    { toFun := fun y => ⟨(e y.val).val, Finset.mem_filter.mpr ⟨(e y.val).property,y.property⟩⟩
      invFun := fun z => ⟨e.symm ⟨z.val,(Finset.mem_filter.mp z.property).1⟩, by
        simpa using (Finset.mem_filter.mp z.property).2⟩
      left_inv := fun y => by apply Subtype.ext; simp
      right_inv := fun z => by apply Subtype.ext; simp }
  change U.card = Nat.card {y // signedValue (e y).val = signedValue (e x).val}
  rw [Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem mass_input_enum {X : Type*} [Fintype X] (A : Finset ℝ) (e : X ≃ ↥(triples A))
    (p : ℝ) (s : ℝ → Prop) :
    mass A p s = ∑ x, if s (signedValue (e x).val)
      then (fiberCount (fun y => signedValue (e y).val) x : ℝ) ^ (p-1) else 0 := by
  classical
  rw [mass_by_triples]
  let w (t : Triple) := if s (signedValue t) then (multiplicity A (signedValue t) : ℝ)^(p-1) else 0
  change (∑ t ∈ triples A, w t) = _
  calc
    _ = ∑ t : ↥(triples A), w t.val := Finset.sum_subtype _ (fun _ => Iff.rfl) w
    _ = ∑ x : X, w (e x).val := (e.sum_comp (fun t => w t.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [w, multiplicity_eq_fiberCount A e]

theorem mass_at_one (A : Finset ℝ) (s : ℝ → Prop) :
    mass A 1 s = ((triples A).filter fun t => s (signedValue t)).card := by
  classical
  rw [mass_by_triples]
  simp only [sub_self, Real.rpow_zero]
  rw [← Finset.sum_filter]
  simp

theorem endpoint (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) :
    negativeMass A 1 ≤ positiveMass A 1 := by
  classical
  unfold negativeMass positiveMass
  rw [mass_at_one,mass_at_one]
  apply Nat.cast_le.mpr
  let rotate (t : Triple) : Triple := (t.2.1,t.2.2,t.1)
  apply Finset.card_le_card_of_injOn rotate
  · rintro ⟨a,b,c⟩ h
    have ht := Finset.mem_filter.mp h
    have habc := ht.1
    rcases Finset.mem_product.mp habc with ⟨ha,hbc⟩
    rcases Finset.mem_product.mp hbc with ⟨hb,hc⟩
    have hneg : a + b - c < 0 := ht.2
    have hbp := hA b hb
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨hb,Finset.mem_product.mpr ⟨hc,ha⟩⟩,
      by change 0 < b+c-a; linarith⟩
  · intro a _ b _ h
    exact congrArg (fun t : Triple => (t.2.2,t.1,t.2.1)) h

end
end MO447880

namespace MO447880

open OMA.S_mo_447880

private theorem witness_mass (k : ℕ) (p : ℝ) (s : ℝ → Prop) (t : ℤ → Prop)
    (h : ∀ n : ℤ, s (n : ℝ) ↔ t n) :
    mass (witnessReal k) p s = finiteSideMass (Function.uncurry (encodedValue k)) t p := by
  classical
  let f := Function.uncurry (encodedValue k)
  let g := fun x : IndexedTriple k => signedValue (tripleEquiv k x).val
  have hv (x : IndexedTriple k) : g x = (f x : ℝ) := tripleEquiv_value k x
  have hc (x : IndexedTriple k) : fiberCount g x = fiberCount f x := by
    apply le_antisymm
    · refine count_mono _ _ ?_ x
      intro a b e
      rw [hv a,hv b] at e
      exact_mod_cast e
    · refine count_mono _ _ ?_ x
      intro a b e
      rw [hv a,hv b,e]
  rw [mass_input_enum (witnessReal k) (tripleEquiv k) p s]
  unfold finiteSideMass
  apply Finset.sum_congr rfl
  intro x _
  change (if s (g x) then (fiberCount g x : ℝ)^(p-1) else 0) =
    (if t (f x) then (fiberCount f x : ℝ)^(p-1) else 0)
  simp only [hc, hv, h]

theorem full_multiplicity_threshold : proposedStatement := by
  constructor
  · exact endpoint
  · intro p C hp hC
    obtain ⟨k,hk⟩ := choose_power (C := C) hp
    refine ⟨witnessNat k, witnessNat_pos k, ?_⟩
    change C * mass (witnessReal k) p (0 < ·) < mass (witnessReal k) p (· < 0)
    rw [witness_mass k p (0 < ·) (0 < ·) (fun n => by exact_mod_cast Iff.rfl),
      witness_mass k p (· < 0) (· < 0) (fun n => by exact_mod_cast Iff.rfl),
      encoded_negative_mass k hp]
    exact (mul_le_mul_of_nonneg_left (encoded_positive_mass_le k hp) hC.le).trans_lt hk

end MO447880

theorem OMA.solution : type_of% @OMA.S_mo_447880.main :=
  MO447880.full_multiplicity_threshold

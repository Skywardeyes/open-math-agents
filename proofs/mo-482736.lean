import OMAStatements.S_mo_482736
import Mathlib

/-!
# Exact cubic counts and the density of Pisot polynomials in every degree

ericf posed the density question on MathOverflow. Marcus M supplied a
fixed-degree comparison using Rouche's theorem.
https://mathoverflow.net/questions/482736/density-of-pisot-polynomials

pankajarm formalized the quadratic statement in pull request 127983 and proved
it in pull request 127995. The quadratic portion below is reproduced from that
proof under the upstream Apache 2.0 license. The research article explains the
independent proof in pull request 183216 and discusses prior results.
https://github.com/lefttosolve2/open-math-agents/pull/127983
https://github.com/lefttosolve2/open-math-agents/pull/127995
https://github.com/lefttosolve2/open-math-agents/pull/183216

Skywardeyes developed the cubic counting, fixed-degree limit, and asymptotic
degree estimates with OpenAI Codex. The accompanying research article gives
the historical sources for the Schur recursion and the stable-region volume.

Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/

section
namespace MO482736

def cubic (a b c x : ℝ) := x^3 + a*x^2 + b*x + c

/-- Synthetic division by the specified real root gives a monic quadratic over the reals;
its two complex roots, counted with multiplicity, must both have norm less than one. -/
def IsPisot3 (a b c : ℝ) : Prop :=
  ∃ r : ℝ, 1 < r ∧ cubic a b c r = 0 ∧
    ∃ u v : ℂ, ‖u‖ < 1 ∧ ‖v‖ < 1 ∧
      u+v = -(↑(a+r) : ℂ) ∧ u*v = (↑(b+r*(a+r)) : ℂ)

private theorem real_pair {x y : ℝ} :
    (|x|<1 ∧ |y|<1) ↔ (0<(1-x)*(1-y) ∧ 0<(1+x)*(1+y) ∧ x*y<1) := by
  rw [abs_lt,abs_lt]
  constructor
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    refine ⟨mul_pos (by linarith) (by linarith),mul_pos (by linarith) (by linarith),?_⟩
    have h := mul_lt_mul'' (abs_lt.mpr ⟨hx,hx'⟩) (abs_lt.mpr ⟨hy,hy'⟩) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h
    exact (le_abs_self _).trans_lt (by simpa using h)
  · rintro ⟨hm,hp,he⟩
    rcases mul_pos_iff.mp hm with ⟨_,_⟩|⟨_,_⟩ <;>
      rcases mul_pos_iff.mp hp with ⟨_,_⟩|⟨_,_⟩ <;> constructor <;> constructor <;> nlinarith

private theorem quadratic_pairs (d e : ℝ) (u v : ℂ)
    (hs : u+v = -(d:ℂ)) (hp : u*v = (e:ℂ)) :
    (‖u‖<1 ∧ ‖v‖<1) ↔ (0<1+d+e ∧ 0<1-d+e ∧ e<1) := by
  have sr := congrArg Complex.re hs
  have si := congrArg Complex.im hs
  have pr := congrArg Complex.re hp
  have pi' := congrArg Complex.im hp
  simp [Complex.mul_re,Complex.mul_im] at sr si pr pi'
  have hu := Complex.sq_norm_sub_sq_re u
  have hv := Complex.sq_norm_sub_sq_re v
  have un := norm_nonneg u
  have vn := norm_nonneg v
  by_cases hi : u.im=0
  · have hj : v.im=0 := by linarith
    have eu : ‖u‖ = |u.re| := by nlinarith [sq_abs u.re,abs_nonneg u.re]
    have ev : ‖v‖ = |v.re| := by nlinarith [sq_abs v.re,abs_nonneg v.re]
    rw [eu,ev,real_pair]
    constructor <;> rintro ⟨_,_,_⟩ <;>
      refine ⟨?_,?_,?_⟩ <;> nlinarith
  · have hii : u.im*(v.re-u.re)=0 := by nlinarith [congrArg (fun x => u.re*x) si]
    have hr := (mul_eq_zero.mp hii).resolve_left hi
    have es : ‖u‖^2=e := by nlinarith [congrArg (fun x => u.im*x) si,congrArg (fun x => u.re*x) hr]
    have et : ‖v‖^2=e := by nlinarith [congrArg (fun x => v.im*x) si,congrArg (fun x => v.re*x) hr]
    have ip := sq_pos_of_ne_zero hi
    constructor
    · intro h
      refine ⟨?_,?_,?_⟩
      · nlinarith [sq_nonneg (u.re-1)]
      · nlinarith [sq_nonneg (u.re+1)]
      · nlinarith [h.1,h.2]
    · intro h
      constructor <;> nlinarith [h.2.2]

private theorem roots_of_quadratic (d e : ℝ) :
    ∃ u v : ℂ, u+v = -(d:ℂ) ∧ u*v=(e:ℂ) := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((d:ℂ)^2-4*(e:ℂ)) (by decide : 0<2)
  refine ⟨(-(d:ℂ)+w)/2, (-(d:ℂ)-w)/2,by ring,?_⟩
  linear_combination -hw/4

private theorem quadratic_pos_right {d e x : ℝ}
    (h : 0<1+d+e ∧ 0<1-d+e ∧ e<1) (hx : 1≤x) : 0<x^2+d*x+e := by
  have : 0 ≤ (x-1)*(x+1+d) := mul_nonneg (by linarith) (by linarith [h.1,h.2.2])
  nlinarith [h.1]

private theorem cubic_factor_at_root {a b c r : ℝ} (hr : cubic a b c r=0) (x : ℝ) :
    cubic a b c x=(x-r)*(x^2+(a+r)*x+(b+r*(a+r))) := by
  unfold cubic at *
  linear_combination hr

/-- The root predicate entails the literal polynomial factorization, including multiplicities. -/
theorem IsPisot3.factorization {a b c : ℝ} (h : IsPisot3 a b c) :
    ∃ (r : ℝ) (u v : ℂ), 1<r ∧ ‖u‖<1 ∧ ‖v‖<1 ∧
      ∀ z : ℂ, z^3+(a:ℂ)*z^2+(b:ℂ)*z+(c:ℂ)=(z-r)*(z-u)*(z-v) := by
  obtain ⟨r,hr,he,u,v,hu,hv,hs,hp⟩ := h
  refine ⟨r,u,v,hr,hu,hv,?_⟩
  intro z
  have hh : (r:ℂ)^3+(a:ℂ)*r^2+(b:ℂ)*r+(c:ℂ)=0 := by exact_mod_cast he
  push_cast at hs hp
  linear_combination hh+(z-r)*z*hs-(z-r)*hp

theorem isPisot3_iff_factorization (a b c : ℝ) :
    IsPisot3 a b c ↔
    ∃ (r : ℝ) (u v : ℂ), 1<r ∧ ‖u‖<1 ∧ ‖v‖<1 ∧
      ∀ z : ℂ, z^3+(a:ℂ)*z^2+(b:ℂ)*z+(c:ℂ)=(z-r)*(z-u)*(z-v) := by
  refine ⟨IsPisot3.factorization,?_⟩
  rintro ⟨r,u,v,hr,hu,hv,h⟩
  have hroot := h (r:ℂ)
  simp only [sub_self,zero_mul] at hroot
  have hs : u+v = -((a:ℂ)+(r:ℂ)) := by
    linear_combination (h 1+h (-1))/2-h 0
  refine ⟨r,hr,by exact_mod_cast hroot,u,v,hu,hv,by exact_mod_cast hs,?_⟩
  push_cast
  linear_combination -(h 1-h (-1))/2-r*hs

private theorem cubic_root_above {a b c h : ℝ} (hh : cubic a b c h<0) :
    ∃ r, h<r ∧ cubic a b c r=0 := by
  let U := |a|+|b|+|c|+|h|+2
  have hU : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c,abs_nonneg h]
  have hhU : h ≤ U := by dsimp [U]; linarith [le_abs_self h,abs_nonneg a,abs_nonneg b,abs_nonneg c]
  have hneg : 0 ≤ U+a-|b|-|c| := by dsimp [U]; linarith [neg_abs_le a,abs_nonneg h]
  have hlarge : 0 ≤ cubic a b c U := by
    unfold cubic
    have us : 0 ≤ U^2-U := by nlinarith [mul_nonneg (show 0≤U by linarith) (show 0≤U-1 by linarith)]
    nlinarith [mul_nonneg (sq_nonneg U) hneg,mul_nonneg (abs_nonneg b) us,
      mul_nonneg (abs_nonneg c) (show 0≤U^2-1 by nlinarith),
      mul_nonneg (show 0≤b+|b| by linarith [neg_abs_le b]) (show 0≤U by linarith),neg_abs_le c]
  have hc : Continuous (cubic a b c) := by unfold cubic; fun_prop
  obtain ⟨r,hm,hr⟩ := intermediate_value_Icc hhU hc.continuousOn ⟨hh.le,hlarge⟩
  exact ⟨r,lt_of_le_of_ne hm.1 (by rintro rfl; linarith),hr⟩

/-- Three real evaluations characterize the complete complex root condition for every cubic. -/
theorem isPisot3_iff_eval (a b c : ℝ) :
    IsPisot3 a b c ↔ cubic a b c 1 < 0 ∧ cubic a b c (-1) < 0 ∧ cubic a b c (max 1 (-c)) < 0 := by
  constructor
  · rintro ⟨r,hr,hroot,u,v,hu,hv,hs,hp⟩
    have hq := (quadratic_pairs _ _ _ _ hs hp).mp ⟨hu,hv⟩
    have hc : c= -r*(b+r*(a+r)) := by unfold cubic at hroot; nlinarith only [hroot]
    have hc' : -c<r := by nlinarith [mul_pos (show 0<r by linarith) (sub_pos.mpr hq.2.2)]
    refine ⟨?_,?_,?_⟩
    · rw [cubic_factor_at_root hroot]
      exact mul_neg_of_neg_of_pos (by linarith) (by simpa using hq.1)
    · rw [cubic_factor_at_root hroot]
      exact mul_neg_of_neg_of_pos (by linarith) (by nlinarith only [hq.2.1])
    · rw [cubic_factor_at_root hroot]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr (max_lt hr hc')) (quadratic_pos_right hq (le_max_left _ _))
  · rintro ⟨h1,h2,h3⟩
    obtain ⟨r,hmax,hroot⟩ := cubic_root_above h3
    have hr : 1<r := (le_max_left _ _).trans_lt hmax
    have hr' : -c<r := (le_max_right _ _).trans_lt hmax
    obtain ⟨u,v,hs,hp⟩ := roots_of_quadratic (a+r) (b+r*(a+r))
    suffices hq : 0<1+(a+r)+(b+r*(a+r)) ∧ 0<1-(a+r)+(b+r*(a+r)) ∧ b+r*(a+r)<1 by
      obtain ⟨hu,hv⟩ := (quadratic_pairs _ _ _ _ hs hp).mpr hq
      exact ⟨r,hr,hroot,u,v,hu,hv,hs,hp⟩
    rw [cubic_factor_at_root hroot] at h1 h2
    have hb₁ := pos_of_mul_neg_right h1 (by linarith : 1-r≤0)
    have hb₂ := pos_of_mul_neg_right h2 (by linarith : -1-r≤0)
    have hc : c= -r*(b+r*(a+r)) := by unfold cubic at hroot; nlinarith only [hroot]
    refine ⟨by nlinarith only [hb₁],by nlinarith only [hb₂],?_⟩
    by_contra! hn
    nlinarith [mul_nonneg (show 0≤r by linarith) (sub_nonneg.mpr hn)]

theorem isPisot3_int_iff (t b c : ℤ) :
    IsPisot3 (-(t:ℝ)) b c ↔ c-t ≤ b ∧ b ≤ t-c-2 ∧ (c<0 → b ≤ (-c)*(t+c)) := by
  rw [isPisot3_iff_eval]
  have hp : cubic (-(t:ℝ)) b c 1 < 0 ↔ b ≤ t-c-2 := by
    norm_num [cubic]
    norm_cast
    omega
  have hm : cubic (-(t:ℝ)) b c (-1) < 0 ↔ c-t ≤ b := by
    norm_num [cubic]
    norm_cast
    omega
  rw [hp,hm]
  by_cases hc : c<0
  · have hr : (1:ℝ) ≤ -(c:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ -c by omega)
    rw [max_eq_right hr]
    have eq : cubic (-(t:ℝ)) b c (-(c:ℝ)) =
        (-(c:ℝ))*((c:ℝ)^2+(t:ℝ)*c+b-1) := by unfold cubic; ring
    have hpos : 0 < -(c:ℝ) := by linarith
    have hsign (x : ℝ) : -(c:ℝ)*x < 0 ↔ x < 0 := by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hpos (b := x) (c := 0))
    rw [eq,hsign]
    norm_cast
    have he : c^2+t*c+b-1 < 0 ↔ b ≤ (-c)*(t+c) := by
      rw [show (-c)*(t+c)= -(c^2+t*c) by ring]
      omega
    rw [he]
    tauto
  · have hl : -(c:ℝ) ≤ 1 := by exact_mod_cast (show -c ≤ 1 by omega)
    rw [max_eq_left hl,hp]
    tauto

end MO482736
end

section
open Finset
namespace MO482736

/-- Integer coefficient condition for a cubic written X³−tX²+bX+c. -/
def cubicTest (t b c : ℤ) : Prop :=
  c-t ≤ b ∧ b ≤ t-c-2 ∧ (c<0 → b ≤ (-c)*(t+c))

instance (t b c : ℤ) : Decidable (cubicTest t b c) := by unfold cubicTest; infer_instance

noncomputable def rowCount (M : ℕ) (t c : ℤ) : ℤ :=
  (((Icc (-(M:ℤ)) M).filter (fun b => cubicTest t b c)).card : ℤ)

private theorem row_interval (M : ℕ) (t c : ℤ) : rowCount M t c =
    max 0 (min (M : ℤ) (if c<0 then min (t-c-2) ((-c)*(t+c)) else t-c-2) -
      max (-(M:ℤ)) (c-t) + 1) := by
  unfold rowCount
  have h : (Icc (-(M:ℤ)) M).filter (fun b => cubicTest t b c) =
      Icc (max (-(M:ℤ)) (c-t))
          (min (M:ℤ) (if c<0 then min (t-c-2) ((-c)*(t+c)) else t-c-2)) := by
    ext b
    by_cases hc : c<0 <;> simp [cubicTest,hc] <;> omega
  rw [h,Int.card_Icc]
  omega

theorem nonneg_row {M : ℕ} {t c : ℤ} (ht : t ≤ M) (hc : 0 ≤ c) :
    rowCount M t c = if c<t then 2*(t-c)-1 else 0 := by
  rw [row_interval,if_neg (by omega : ¬c<0)]
  split_ifs <;> omega

theorem negative_row_too_low {M : ℕ} {t v : ℤ} (hv : 1 ≤ v) (ht : t < v-1) :
    rowCount M t (-v) = 0 := by
  rw [row_interval,if_pos (by omega : -v<0)]
  have hneg : v*(t-v) < -v-t := by
    have hprod : 0 ≤ (v+1)*(v-t-2) := mul_nonneg (by omega) (by omega)
    nlinarith
  simp only [neg_neg,← sub_eq_add_neg]
  omega

theorem negative_row_extra {M : ℕ} {v : ℤ} (hv : 1 ≤ v) (hm : v ≤ M) :
    rowCount M (v-1) (-v) = min (M:ℤ) (2*v-1)-v+1 := by
  rw [row_interval,if_pos (by omega : -v<0)]
  have h : - -v*((v-1)+ -v) = -v := by ring
  rw [h]
  omega

theorem negative_row_diag {M : ℕ} {v : ℤ} (hv : 1 ≤ v) :
    rowCount M v (-v) = 1 + min (M:ℤ) (2*v) := by
  rw [row_interval,if_pos (by omega : -v<0)]
  have h : - -v*(v+ -v) = 0 := by ring
  rw [h]
  omega

theorem negative_row_next {M : ℕ} {v : ℤ} (hv : 1 ≤ v) (hm : v ≤ M) :
    rowCount M (v+1) (-v) = 1 + min (M:ℤ) (2*v+1) + v := by
  rw [row_interval,if_pos (by omega : -v<0)]
  have h : - -v*((v+1)+ -v) = v := by ring
  rw [h]
  omega

theorem negative_row_bulk {M : ℕ} {t v : ℤ} (hv : 1 ≤ v) (ht : v+2 ≤ t) :
    rowCount M t (-v) = 1 + min (M:ℤ) (t+v) + min (M:ℤ) (t+v-2) := by
  rw [row_interval,if_pos (by omega : -v<0)]
  have h : t- -v-2 ≤ - -v*(t+ -v) := by
    have hprod : 0 ≤ (v-1)*(t-v-2) := mul_nonneg (by omega) (by omega)
    nlinarith
  rw [min_eq_left h]
  omega

end MO482736
end

section
open Finset
namespace MO482736

/-- Count an event on the coefficients of X³ − tX² + bX + c in the integer cube. -/
noncomputable def countCubicEvent (M : ℕ) (E : ℤ → ℤ → ℤ → Prop) : ℕ := by
  classical
  let I := Icc (-(M : ℤ)) (M : ℤ)
  exact ((I ×ˢ (I ×ˢ I)).filter (fun q => E q.1 q.2.2 q.2.1)).card

theorem countCubicEvent_by_rows (M : ℕ) (E : ℤ → ℤ → ℤ → Prop)
    (he : ∀ t b c, E t b c ↔ cubicTest t b c) :
    (countCubicEvent M E : ℤ) =
      ∑ t ∈ Icc (-(M:ℤ)) M, ∑ c ∈ Icc (-(M:ℤ)) M, rowCount M t c := by
  classical
  unfold countCubicEvent rowCount
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : E t b c
  · simp [h,(he t b c).mp h]
  · simp [h,mt (he t b c).mpr h]

end MO482736
end

section
open Finset
open scoped BigOperators
namespace MO482736

/-- Number of allowed middle coefficients before the negative-constant correction. -/
def bandWidth (M w : ℕ) : ℤ := 1 + (min M w : ℕ) + (min M (w-2) : ℕ)

private theorem deficit_row (s t : ℕ) (h : t ≤ s) :
    2 * (∑ j ∈ range s, ((t-j : ℕ) : ℤ)) = (t : ℤ) * (t+1) := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero, Nat.cast_succ]
      have := ih s (by omega)
      linarith

private theorem deficit_rectangle (r s t : ℕ) (hr : t ≤ r) (hs : t ≤ s) :
    6 * (∑ i ∈ range r, ∑ j ∈ range s, ((t-i-j : ℕ) : ℤ)) =
      (t : ℤ) * (t+1) * (t+2) := by
  induction t generalizing r with
  | zero => simp
  | succ t ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero, Nat.cast_succ]
      have hx := ih r (by omega) (by omega)
      have hy := deficit_row s (t+1) hs
      push_cast at hy
      linarith

theorem band_double (M : ℕ) :
    6 * (∑ i ∈ range M, ∑ j ∈ range M, bandWidth M (i+j+2)) =
      10*(M:ℤ)^3 + 6*(M:ℤ)^2 - 4*M := by
  have hc (i j : ℕ) : bandWidth M (i+j+2) =
      (1+2*(M:ℤ)) - (((M-2-i-j : ℕ) : ℤ)) - (((M-i-j : ℕ) : ℤ)) := by
    unfold bandWidth
    omega
  simp_rw [hc, sum_sub_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul]
  have h₁ := deficit_rectangle M M (M-2) (by omega) (by omega)
  have h₂ := deficit_rectangle M M M le_rfl le_rfl
  by_cases hm : 2 ≤ M
  · rw [Nat.cast_sub hm] at h₁
    push_cast at h₁
    linarith
  · interval_cases M <;> norm_num

theorem band_diagonal (M : ℕ) :
    (∑ i ∈ range M, (bandWidth M (2*(i+1)) - 2*(min M (2*i) : ℕ))) = 2*(M:ℤ) := by
  have step (i : ℕ) : bandWidth M (2*(i+1)) - 2*(min M (2*i) : ℕ) =
      1 + ((min M (2*(i+1)) : ℕ) : ℤ) - ((min M (2*i) : ℕ) : ℤ) := by
    unfold bandWidth
    omega
  have telesc (r : ℕ) : (∑ i ∈ range r, (bandWidth M (2*(i+1)) - 2*(min M (2*i) : ℕ))) =
      (r:ℤ) + (min M (2*r) : ℕ) := by
    induction r with
    | zero => simp
    | succ r ih => rw [sum_range_succ, ih, step]; push_cast; ring
  rw [telesc, min_eq_left (by omega : M ≤ 2*M)]
  ring

theorem positive_square_sum (M : ℕ) :
    6 * (∑ i ∈ range M, ((i:ℤ)+1)^2) = 2*(M:ℤ)^3 + 3*(M:ℤ)^2 + M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    push_cast
    linarith

theorem cubic_count_of_bands (M : ℕ) (C : ℤ)
    (h : 2*C = 2*(∑ i ∈ range M, ((i:ℤ)+1)^2) + 4*M +
      ∑ i ∈ range M, ∑ j ∈ range M, bandWidth M (i+j+2)) :
    6*C = 7*(M:ℤ)^3 + 6*(M:ℤ)^2 + 11*M := by
  linarith [band_double M, positive_square_sum M]

end MO482736
end

section
open Finset
open scoped BigOperators
namespace MO482736

theorem tri_band (M : ℕ) :
    2 * (∑ j ∈ range M, ∑ i ∈ range M, if j ≤ i then bandWidth M (i+j+2) else 0) =
      (∑ i ∈ range M, ∑ j ∈ range M, bandWidth M (i+j+2)) +
      ∑ j ∈ range M, bandWidth M (2*(j+1)) := by
  let f (i j : ℕ) := bandWidth M (i+j+2)
  have hs (i j : ℕ) : f i j = f j i := by dsimp [f]; rw [Nat.add_comm i j]
  change 2 * (∑ j ∈ range M, ∑ i ∈ range M, if j ≤ i then f i j else 0) = _
  have hswap : (∑ j ∈ range M, ∑ i ∈ range M, if j ≤ i then f i j else 0) =
      ∑ j ∈ range M, ∑ i ∈ range M, if i ≤ j then f i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs i j]
  rw [two_mul]
  nth_rw 1 [hswap]
  rw [← sum_add_distrib]
  have h_pt (i j : ℕ) : (if i ≤ j then f i j else 0) + (if j ≤ i then f i j else 0) =
      f i j + if i = j then bandWidth M (2*(j+1)) else 0 := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h.le, h.ne, not_le.mpr h]
    · simp [f, show i+i+2=2*(i+1) by omega]
    · simp [h.le, h.ne', not_le.mpr h]
  calc
    _ = ∑ j ∈ range M, ∑ i ∈ range M,
        (f i j + if i = j then bandWidth M (2*(j+1)) else 0) := by
      apply sum_congr rfl
      intro j hj
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => h_pt i j
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq', f]
      rw [sum_comm (s := range M) (t := range M) (f := fun i j => bandWidth M (j+i+2))]
      congr 1
      exact sum_congr rfl fun j hj => if_pos hj

end MO482736
end

section
open Finset
open scoped BigOperators
namespace MO482736

private theorem signed_split (M : ℕ) (f : ℤ → ℤ) :
    (∑ z ∈ Icc (-(M:ℤ)) M, f z) =
      (∑ i ∈ range (M+1), f i) + ∑ i ∈ range M, f (-((i:ℤ)+1)) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hs : Icc (-((m:ℤ)+1)) ((m:ℤ)+1) =
        insert (-((m:ℤ)+1)) (insert ((m:ℤ)+1) (Icc (-(m:ℤ)) m)) := by
      ext x
      simp only [mem_Icc,mem_insert]
      omega
    have hout : -((m:ℤ)+1) ∉ insert ((m:ℤ)+1) (Icc (-(m:ℤ)) m) := by simp; omega
    have hup : (m:ℤ)+1 ∉ Icc (-(m:ℤ)) m := by simp
    rw [Nat.cast_succ,hs,sum_insert hout,sum_insert hup,ih]
    rw [sum_range_succ (f:=fun i : ℕ => f i) (n:=m+1),
      sum_range_succ (f:=fun i : ℕ => f (-((i:ℤ)+1))) (n:=m)]
    push_cast
    ring

private theorem truncated_odds (n m : ℕ) (hn : n ≤ m) :
    (∑ j ∈ range m, if j<n then 2*((n:ℤ)-j)-1 else 0) = (n:ℤ)^2 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [sum_range_succ']
      simp only [Nat.succ_lt_succ_iff,Nat.cast_succ,Nat.zero_lt_succ,if_true,Nat.cast_zero,sub_zero]
      have hterm (j : ℕ) : (n:ℤ)+1-(j+1) = n-j := by ring
      simp_rw [hterm]
      rw [ih m (by omega)]
      ring

private theorem positive_sector (M : ℕ) :
    (∑ t ∈ Icc (-(M:ℤ)) M, ∑ j ∈ range (M+1), rowCount M t j) =
      ∑ i ∈ range M, ((i:ℤ)+1)^2 := by
  have hf (n : ℕ) (hn : n ≤ M) :
      (∑ j ∈ range (M+1), rowCount M n j) = (n:ℤ)^2 := by
    simpa only [nonneg_row (M:=M) (t:=(n:ℤ)) (by exact_mod_cast hn) (Nat.cast_nonneg _),
      Nat.cast_lt] using truncated_odds n (M+1) (by omega)
  have hz (i : ℕ) : (∑ j ∈ range (M+1), rowCount M (-((i:ℤ)+1)) j) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [nonneg_row (by omega) (Nat.cast_nonneg _),if_neg (by omega)]
  rw [signed_split]
  simp only [hz,sum_const_zero,add_zero]
  rw [sum_range_succ']
  have hzero : (∑ j ∈ range (M+1), rowCount M 0 j) = 0 := by simpa using hf 0 (by omega)
  simp only [Nat.cast_zero,hzero,add_zero]
  apply sum_congr rfl
  intro i hi
  simpa only [Nat.cast_succ] using hf (i+1) (by have := mem_range.mp hi; omega)

private def upperBand (M v : ℕ) (t : ℤ) : ℤ :=
  if (v:ℤ) ≤ t then bandWidth M (t.toNat+v) else 0

private def adjacentCorrection (M v : ℕ) : ℤ := ((min M (2*v-1) : ℕ) : ℤ)-v

private theorem negative_expansion (M v : ℕ) (hv : 1 ≤ v) (hm : v ≤ M) (t : ℤ) :
    rowCount M t (-(v:ℤ)) =
      upperBand M v t - (if t = (v:ℤ) then ((min M (2*v-2) : ℕ) : ℤ) else 0)
      + (if t = (v:ℤ)-1 then adjacentCorrection M v+1 else 0)
      - (if t = (v:ℤ)+1 then adjacentCorrection M v else 0) := by
  have hvz : 1 ≤ (v:ℤ) := by exact_mod_cast hv
  have hmz : (v:ℤ) ≤ M := by exact_mod_cast hm
  by_cases hlo : t < (v:ℤ)-1
  · rw [negative_row_too_low hvz hlo]
    simp only [upperBand,if_neg (by omega : ¬(v:ℤ)≤t),
      if_neg (by omega : t≠(v:ℤ)), if_neg (by omega : t≠(v:ℤ)-1),
      if_neg (by omega : t≠(v:ℤ)+1)]
    ring
  by_cases he : t = (v:ℤ)-1
  · subst t
    rw [negative_row_extra hvz hmz]
    simp only [upperBand,adjacentCorrection]
    split_ifs <;> omega
  by_cases he : t = (v:ℤ)
  · subst t
    rw [negative_row_diag hvz]
    simp only [upperBand,bandWidth,adjacentCorrection]
    split_ifs <;> omega
  by_cases he : t = (v:ℤ)+1
  · subst t
    rw [negative_row_next hvz hmz]
    simp only [upperBand,bandWidth,adjacentCorrection]
    split_ifs <;> omega
  · have ht : (v:ℤ)+2 ≤ t := by omega
    rw [negative_row_bulk hvz ht]
    simp only [upperBand,bandWidth,adjacentCorrection]
    split_ifs <;> omega

private theorem sum_upper (M j : ℕ) :
    (∑ t ∈ Icc (-(M:ℤ)) M, upperBand M (j+1) t) =
      ∑ i ∈ range M, if j ≤ i then bandWidth M (i+j+2) else 0 := by
  rw [signed_split,sum_range_succ']
  have hneg (i : ℕ) : upperBand M (j+1) (-((i:ℤ)+1))=0 := by
    unfold upperBand
    rw [if_neg (by omega)]
  simp only [hneg,sum_const_zero,add_zero]
  have hzero : upperBand M (j+1) 0=0 := by unfold upperBand; rw [if_neg (by omega)]
  rw [Nat.cast_zero,hzero,add_zero]
  apply sum_congr rfl
  intro i _
  unfold upperBand
  split_ifs with h hi hi <;> congr 1 <;> omega

private theorem negative_column (M j : ℕ) (hj : j < M) :
    (∑ t ∈ Icc (-(M:ℤ)) M, rowCount M t (-((j:ℤ)+1))) =
      (∑ i ∈ range M, if j ≤ i then bandWidth M (i+j+2) else 0)
        - ((min M (2*j) : ℕ) : ℤ) + 1 := by
  let B := Icc (-(M:ℤ)) M
  let v := j+1
  have mask : -((j:ℤ)+1) = -(v:ℤ) := rfl
  rw [mask]
  change (∑ t ∈ B, rowCount M t (-(v:ℤ))) = _
  simp_rw [negative_expansion M v (by dsimp [v]; omega) (by dsimp [v]; omega)]
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib]
  have hv : (v:ℤ) ∈ B := by dsimp [B,v]; simp; omega
  have hl : (v:ℤ)-1 ∈ B := by dsimp [B,v]; simp; omega
  simp only [sum_ite_eq', hv,hl,if_true]
  change (∑ t ∈ Icc (-(M:ℤ)) M, upperBand M (j+1) t) - _ + _ - _ = _
  rw [sum_upper]
  have hcast : 2*v-2=2*j := by dsimp [v]; omega
  rw [hcast]
  by_cases hu : (v:ℤ)+1 ∈ B
  · simp only [hu,if_true]; ring
  · simp only [hu,if_false]
    have hh : v=M := by dsimp [B,v] at *; simp only [mem_Icc] at hu; omega
    have he : adjacentCorrection M v = 0 := by unfold adjacentCorrection; omega
    rw [he]; ring

/-- The complete cubic coefficient sum over the closed integral box. -/
theorem cubic_row_sum (M : ℕ) :
    6 * (∑ t ∈ Icc (-(M:ℤ)) M, ∑ c ∈ Icc (-(M:ℤ)) M, rowCount M t c) =
      7*(M:ℤ)^3+6*(M:ℤ)^2+11*M := by
  let R := Icc (-(M:ℤ)) M
  have hsplit :
      (∑ t ∈ R, ∑ c ∈ R, rowCount M t c) =
      (∑ i ∈ range M, ((i:ℤ)+1)^2) +
      ∑ j ∈ range M, ∑ t ∈ R, rowCount M t (-((j:ℤ)+1)) := by
    calc
      _ = ∑ t ∈ R, ((∑ i ∈ range (M+1), rowCount M t i) +
              ∑ j ∈ range M, rowCount M t (-((j:ℤ)+1))) :=
        sum_congr rfl fun t _ => signed_split M (rowCount M t)
      _ = _ := by
        rw [sum_add_distrib,positive_sector M]
        congr 1
        rw [sum_comm]
  have hnegative :
      (∑ j ∈ range M, ∑ t ∈ R, rowCount M t (-((j:ℤ)+1))) =
      (∑ j ∈ range M, ∑ i ∈ range M, if j ≤ i then bandWidth M (i+j+2) else 0)
       - (∑ j ∈ range M, ((min M (2*j) : ℕ) : ℤ)) + M := by
    calc
      _ = ∑ j ∈ range M, ((∑ i ∈ range M, if j ≤ i then bandWidth M (i+j+2) else 0)
               - ((min M (2*j) : ℕ) : ℤ) + 1) :=
        sum_congr rfl fun j hj => negative_column M j (mem_range.mp hj)
      _ = _ := by simp [sum_add_distrib,sum_sub_distrib]
  rw [hnegative] at hsplit
  have hdiag := band_diagonal M
  rw [sum_sub_distrib,← mul_sum] at hdiag
  apply cubic_count_of_bands
  change 2 * (∑ t ∈ R, ∑ c ∈ R, rowCount M t c) = _
  linarith only [hsplit,hdiag,tri_band M]

end MO482736
end

section
open Filter Topology
namespace MO482736

/-- The density attached to the exact count in the signed coefficient box. -/
theorem cubic_limit_of_count (C : ℕ → ℤ)
    (h : ∀ M : ℕ, 6*C M = 7*(M:ℤ)^3 + 6*(M:ℤ)^2 + 11*M) :
    Tendsto (fun M : ℕ => (C M : ℝ) / (2*(M:ℝ)+1)^3) atTop (𝓝 (7/48 : ℝ)) := by
  let x (M : ℕ) : ℝ := (2*(M:ℝ)+1)⁻¹
  have htop : Tendsto (fun M : ℕ => 2*(M:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun M : ℕ => (M:ℝ)) _ tendsto_natCast_atTop_atTop
    intro M
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hx : Tendsto x atTop (𝓝 0) := tendsto_inv_atTop_zero.comp htop
  have hs (M : ℕ) : (C M : ℝ) / (2*(M:ℝ)+1)^3 =
      (7-9*x M+41*(x M)^2-39*(x M)^3)/48 := by
    have he : 6*(C M:ℝ) = 7*(M:ℝ)^3 + 6*(M:ℝ)^2 + 11*M := by exact_mod_cast h M
    have hne : 2*(M:ℝ)+1 ≠ 0 := by positivity
    unfold x
    field_simp
    linarith
  simp_rw [hs]
  have conv : Tendsto (fun M => (7-9*x M+41*(x M)^2-39*(x M)^3)/48)
      atTop (𝓝 ((7-9*(0:ℝ)+41*(0:ℝ)^2-39*(0:ℝ)^3)/48)) := by
    have hc : Continuous (fun y : ℝ => (7-9*y+41*y^2-39*y^3)/48) := by fun_prop
    exact hc.continuousAt.tendsto.comp hx
  norm_num at conv ⊢
  exact conv

end MO482736
end

section
open Filter
open scoped Topology
namespace MO482736

/-- The number of monic integer cubics with one positive zero above one and both other
zeros strictly inside the unit disk, all coefficients in the indicated signed box. -/
noncomputable def pisotCubicCount (M : ℕ) : ℕ :=
  countCubicEvent M (fun t b c => IsPisot3 (-(t:ℝ)) b c)

theorem pisotCubic_exact (M : ℕ) :
    6 * (pisotCubicCount M : ℤ) = 7*(M:ℤ)^3 + 6*(M:ℤ)^2 + 11*M := by
  unfold pisotCubicCount
  rw [countCubicEvent_by_rows M _ isPisot3_int_iff]
  exact cubic_row_sum M

theorem pisotCubic_density :
    Tendsto (fun M : ℕ => (pisotCubicCount M : ℝ) / (2*(M:ℝ)+1)^3) atTop (𝓝 (7/48 : ℝ)) := by
  simpa using cubic_limit_of_count (fun M => (pisotCubicCount M : ℤ)) pisotCubic_exact

end MO482736
end

section
open Filter Set
open scoped Topology
namespace MO482736

/-- The ascending synthetic-division coefficients of a polynomial at a small reciprocal root. -/
def lowH (a : ℕ → ℝ) (w : ℝ) : ℕ → ℝ
  | 0 => a 0
  | i+1 => a (i+1) + w * lowH a w i

theorem lowH_tends {a : ℕ → ℕ → ℝ} {A : ℕ → ℝ} {w : ℕ → ℝ}
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (A i))) (hw : Tendsto w atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun n => lowH (a n) (w n) i) atTop (𝓝 (A i)) := by
  induction i with
  | zero => exact ha 0
  | succ i ih => simpa [lowH] using (ha (i+1)).add (hw.mul ih)

private theorem continuous_lowH (a : ℕ → ℝ) (e : ℝ) (i : ℕ) :
    Continuous (fun y => lowH a (e*y) i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih => exact continuous_const.add ((continuous_const.mul continuous_id).mul ih)

private theorem small_times_bounded {e y : ℕ → ℝ} {B : ℝ} (he : Tendsto e atTop (𝓝 0))
    (hy : ∀ᶠ n in atTop, |y n| ≤ B) : Tendsto (fun n => e n*y n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [hy] with n hn
    exact (norm_mul (e n) (y n)).le.trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  · simpa using (tendsto_zero_iff_norm_tendsto_zero.mp he).mul_const B

/-- After rescaling the large real zero, its reciprocal tends to minus the inverse of
the limiting leading coefficient. The polynomial identity holds at every sufficiently large index. -/
theorem escaping_parameter {a : ℕ → ℕ → ℝ} {A : ℕ → ℝ} {e : ℕ → ℝ} {d : ℕ}
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (A i))) (he : Tendsto e atTop (𝓝 0))
    (hA : A d ≠ 0) : ∃ y : ℕ → ℝ,
      Tendsto y atTop (𝓝 (-(A d)⁻¹)) ∧
      (∀ᶠ n in atTop, 1 + y n * lowH (a n) (e n * y n) d = 0) := by
  let Y := -2 / A d
  let f (n : ℕ) (v : ℝ) := 1 + v * lowH (a n) (e n * v) d
  have ew : Tendsto (fun n => e n*Y) atTop (𝓝 0) := by simpa using he.mul_const Y
  have fY : Tendsto (fun n => f n Y) atTop (𝓝 (-1)) := by
    have h := tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ)) |>.add
      ((lowH_tends ha ew d).const_mul Y)
    convert h using 2
    dsimp [Y]
    field_simp
    ring
  have neg := fY.eventually_lt (tendsto_const_nhds (x:=(0:ℝ))) (by norm_num)
  have ex : ∀ᶠ n in atTop, ∃ v ∈ uIcc 0 Y, f n v = 0 := by
    filter_upwards [neg] with n hn
    have cf : Continuous (f n) := continuous_const.add (continuous_id.mul (continuous_lowH _ _ _))
    have hz : f n 0 = 1 := by simp [f]
    apply intermediate_value_uIcc cf.continuousOn
    rw [hz]
    exact Set.mem_uIcc.mpr (Or.inr ⟨hn.le,zero_le_one⟩)
  classical
  let y (n : ℕ) := if h : ∃ v ∈ uIcc 0 Y, f n v = 0 then h.choose else 0
  have hy : ∀ᶠ n in atTop, y n ∈ uIcc 0 Y ∧ f n (y n) = 0 := by
    filter_upwards [ex] with n h
    simpa [y,h] using h.choose_spec
  have eb : Tendsto (fun n => e n*y n) atTop (𝓝 0) := by
    apply small_times_bounded (B:=|Y|) he
    filter_upwards [hy] with n h
    rcases Set.mem_uIcc.mp h.1 with h | h
    · rw [abs_of_nonneg h.1,abs_of_nonneg (h.1.trans h.2)]
      exact h.2
    · rw [abs_of_nonpos h.2,abs_of_nonpos (h.1.trans h.2)]
      linarith [h.1]
  have hc := lowH_tends ha eb d
  refine ⟨y,?_,hy.mono (fun _ h => h.2)⟩
  apply (hc.inv₀ hA).neg.congr'
  filter_upwards [hy] with n h
  have hroot := h.2
  dsimp [f] at hroot
  have hne : lowH (a n) (e n*y n) d ≠ 0 := by intro h; rw [h] at hroot; linarith
  field_simp
  linarith

end MO482736
end

section
open Polynomial ComplexConjugate
namespace MO482736

def InDisk (p : ℂ[X]) : Prop := ∀ z : ℂ, 1 ≤ ‖z‖ → p.eval z ≠ 0

noncomputable def reflectConj (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  (p.reflect n).map (starRingEnd ℂ)

noncomputable def schurStep (p : ℂ[X]) (t : ℂ) : ℂ[X] :=
  X*p + C t*reflectConj p.natDegree p

private theorem one_root_bound {z r : ℂ} (hz : 1 ≤ ‖z‖) (hr : ‖r‖ ≤ 1) :
    ‖1 - (conj r)*z‖ ≤ ‖z-r‖ := by
  have hid : ‖z-r‖^2 - ‖1-(conj r)*z‖^2 = (‖z‖^2-1)*(1-‖r‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_conj,
      Complex.normSq_one,map_mul,Complex.conj_conj,one_mul,Complex.mul_re,Complex.conj_re,
      Complex.conj_im]
    ring
  have h₁ : 0 ≤ ‖z‖^2-1 := by nlinarith [norm_nonneg z]
  have h₂ : 0 ≤ 1-‖r‖^2 := by nlinarith [norm_nonneg r]
  nlinarith [mul_nonneg h₁ h₂,norm_nonneg (z-r),norm_nonneg (1-(conj r)*z)]

private theorem reflect_linear (r : ℂ) :
    reflectConj 1 (X-C r) = 1-C (conj r)*X := by
  simp [reflectConj,sub_eq_add_neg,reflect_neg]

private theorem reflect_mul' (p q : ℂ[X]) {n m : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ m) :
    reflectConj (n+m) (p*q)=reflectConj n p * reflectConj m q := by
  simp only [reflectConj,reflect_mul _ _ hp hq,Polynomial.map_mul]

private theorem roots_bound {z : ℂ} (hz : 1 ≤ ‖z‖) (a : Multiset ℂ)
    (hs : ∀ r ∈ a, ‖r‖<1) :
    let f := (a.map (fun r => X-C r)).prod
    ‖(reflectConj a.card f).eval z‖ ≤ ‖f.eval z‖ := by
  induction a using Multiset.induction_on with
  | empty => simp [reflectConj]
  | cons r a ih =>
    let f : ℂ[X] := (a.map (fun v => X-C v)).prod
    have hf : f.natDegree ≤ a.card := by
      change ((a.map (fun v => X-C v)).prod : ℂ[X]).natDegree ≤ _
      exact (natDegree_multiset_prod_X_sub_C_eq_card a).le
    have hr : ‖r‖<1 := hs _ (by simp)
    have ha := ih (fun v hv => hs v (Multiset.mem_cons_of_mem hv))
    change ‖(reflectConj _ _).eval z‖ ≤ _
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons]
    rw [Nat.add_comm,reflect_mul' _ _ (by simp : (X-C r).natDegree ≤ 1) hf,reflect_linear]
    simp only [eval_mul,eval_sub,eval_X,eval_C,eval_one,norm_mul]
    exact mul_le_mul (one_root_bound hz hr.le) ha (norm_nonneg _) (norm_nonneg _)

/-- The conjugate-reciprocal polynomial is pointwise dominated outside the disk. -/
theorem reflectConj_norm_le {p : ℂ[X]} (hm : p.Monic) (hs : InDisk p)
    {z : ℂ} (hz : 1≤‖z‖) : ‖(reflectConj p.natDegree p).eval z‖ ≤ ‖p.eval z‖ := by
  have split : p.Splits := IsAlgClosed.splits _
  have h := roots_bound hz p.roots (fun r hr => by
    by_contra! hn
    exact hs r hn ((mem_roots hm.ne_zero).mp hr))
  simpa only [← split.eq_prod_roots_of_monic hm,← split.natDegree_eq_card_roots] using h

private theorem reflect_degree {p : ℂ[X]} {n} (hd : p.natDegree≤n) :
    (reflectConj n p).natDegree≤n := by
  apply natDegree_map_le.trans
  exact natDegree_reflect_le.trans (max_le le_rfl hd)

private theorem reflect_twice (n : ℕ) (p : ℂ[X]) :
    reflectConj n (reflectConj n p)=p := by
  ext i
  simp [reflectConj,coeff_map]

private theorem reflect_pad {p : ℂ[X]} {n} (hd : p.natDegree≤n) :
    reflectConj (n+1) p = X*reflectConj n p := by
  simpa [Nat.add_comm,reflectConj] using reflect_mul' (1:ℂ[X]) p (n:=1) (by simp) hd

theorem schurStep_degree {p : ℂ[X]} (hm : p.Monic) (t : ℂ) :
    (schurStep p t).natDegree=p.natDegree+1 := by
  have hq : (C t*reflectConj p.natDegree p).natDegree ≤ p.natDegree :=
    (show _ ≤ (reflectConj p.natDegree p).natDegree by simpa using
      (natDegree_mul_le (p := C t) (q := reflectConj p.natDegree p))).trans (reflect_degree le_rfl)
  rw [schurStep,natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_mul hm.ne_zero] using hq),natDegree_X_mul hm.ne_zero]

theorem schurStep_monic {p : ℂ[X]} (hm : p.Monic) (t : ℂ) : (schurStep p t).Monic := by
  apply (monic_X.mul hm).add_of_left
  apply degree_lt_degree
  have hq : (C t*reflectConj p.natDegree p).natDegree ≤ p.natDegree :=
    (show _ ≤ (reflectConj p.natDegree p).natDegree by simpa using
      (natDegree_mul_le (p := C t) (q := reflectConj p.natDegree p))).trans (reflect_degree le_rfl)
  simpa [natDegree_X_mul hm.ne_zero] using hq

theorem reflect_step (p : ℂ[X]) (t : ℂ) :
    reflectConj (p.natDegree+1) (schurStep p t) = reflectConj p.natDegree p+C (conj t)*(X*p) := by
  have hx : reflectConj (p.natDegree+1) (X*p) = reflectConj p.natDegree p := by
    simp [reflectConj, Nat.add_comm p.natDegree 1,reflect_mul _ _ (by simp : (X:ℂ[X]).natDegree ≤ 1) le_rfl]
  have hr := reflect_pad (reflect_degree (p:=p) le_rfl)
  simp only [schurStep,reflectConj,reflect_add,Polynomial.map_add,reflect_C_mul,Polynomial.map_mul,
    map_C]
  change reflectConj _ (X*p)+C (conj t)*reflectConj _ (reflectConj _ p)=_
  rw [hx,hr,reflect_twice]
  rfl

theorem schurStep_stable_iff {p : ℂ[X]} (hm : p.Monic) {t : ℂ} (ht : ‖t‖<1) :
    InDisk (schurStep p t) ↔ InDisk p := by
  constructor
  · intro hs z hz he
    have h₀ := hs z hz
    have hbd := reflectConj_norm_le (schurStep_monic hm t) hs hz
    rw [schurStep_degree hm t,reflect_step] at hbd
    simp [he] at hbd
    have hstep : (schurStep p t).eval z=t*(reflectConj p.natDegree p).eval z := by
      simp [schurStep,he]
    rw [hstep,norm_mul] at hbd
    have hp : 0 < ‖(reflectConj p.natDegree p).eval z‖ := by
      apply norm_pos_iff.mpr
      intro h
      exact h₀ (by rw [hstep,h,mul_zero])
    nlinarith [mul_pos (sub_pos.mpr ht) hp]
  · intro hs z hz he
    have hp := norm_pos_iff.mpr (hs z hz)
    have hbd := reflectConj_norm_le hm hs hz
    have hzero : z*p.eval z = -(t*(reflectConj p.natDegree p).eval z) := by
      apply eq_neg_of_add_eq_zero_left
      simpa [schurStep] using he
    have hh := congrArg norm hzero
    simp only [norm_mul,norm_neg] at hh
    have h₁ := mul_le_mul_of_nonneg_left hbd (norm_nonneg t)
    have h₂ := mul_le_mul_of_nonneg_right hz hp.le
    nlinarith [mul_pos (sub_pos.mpr ht) hp]

end MO482736
end

section
open Polynomial Filter
open scoped Topology
namespace MO482736

private theorem rootProduct_lower (s : Multiset ℂ) (z : ℂ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ r ∈ s, b ≤ ‖z-r‖) :
    b ^ s.card ≤ ‖((s.map (X - C ·)).prod : ℂ[X]).eval z‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,eval_mul,
      eval_sub,eval_X,eval_C,norm_mul,pow_succ']
    exact mul_le_mul (h a (by simp)) (ih (fun r hr => h r (by simp [hr]))) (pow_nonneg hb _) (norm_nonneg _)

theorem monic_eval_lower {p : ℂ[X]} (hm : p.Monic) (z : ℂ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ r ∈ p.roots, b ≤ ‖z-r‖) : b ^ p.natDegree ≤ ‖p.eval z‖ := by
  have hs : p.Splits := IsAlgClosed.splits _
  simpa only [← hs.eq_prod_roots_of_monic hm,← hs.natDegree_eq_card_roots] using
    rootProduct_lower p.roots z b hb h

private theorem eval_error {p q : ℂ[X]} {d : ℕ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (z : ℂ) (hz : 1 ≤ ‖z‖) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ≤ d, ‖q.coeff i - p.coeff i‖ ≤ e) :
    ‖q.eval z - p.eval z‖ ≤ ((d:ℝ)+1) * e * ‖z‖^d := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (d+1), e * ‖z‖^d := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← sub_mul,norm_mul,norm_pow]
      have hid := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (h i hid) (pow_le_pow_right₀ hz hid) (by positivity) he
    _ = _ := by simp; ring

/-- Stability is locally constant at monic polynomials without a zero on the unit circle. -/
theorem eventually_stable_iff {p : ℂ[X]} {q : ℕ → ℂ[X]} {d : ℕ}
    (hp : p.Monic) (hd : p.natDegree=d) (hq : ∀ n, (q n).Monic)
    (hqdeg : ∀ n, (q n).natDegree=d)
    (hcv : ∀ i, Tendsto (fun n => (q n).coeff i) atTop (𝓝 (p.coeff i)))
    (hcircle : ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0) :
    ∀ᶠ n in atTop, InDisk (q n) ↔ InDisk p := by
  classical
  by_cases hs : InDisk p
  · let T : Finset ℂ := insert 0 p.roots.toFinset
    have hT : T.Nonempty := ⟨0,by simp [T]⟩
    let r := T.sup' hT (fun w => ‖w‖)
    have hr : r < 1 := by
      dsimp only [r]
      rw [Finset.sup'_lt_iff]
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simp
      · by_contra! hn
        exact hs w hn ((mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp hw))
    have hgap : 0 < 1-r := sub_pos.mpr hr
    let e := (1-r)^d / (2*((d:ℝ)+1))
    have he : 0 < e := by dsimp [e]; positivity
    have ec : ∀ᶠ n in atTop, ∀ i : Fin (d+1), ‖(q n).coeff i.val-p.coeff i.val‖ < e := by
      apply Filter.eventually_all.mpr
      intro i
      simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp (hcv i.val) e he)
    filter_upwards [ec] with n hn
    simp only [hs,iff_true]
    intro z hz heval
    have lower := monic_eval_lower hp z (b:=(1-r)*‖z‖) (by positivity) (fun w hw => by
      have hw' : ‖w‖ ≤ r := Finset.le_sup' (s:=T) (f:=fun x => ‖x‖) (by simp [T,hw])
      have hr0 : 0 ≤ r := (norm_nonneg w).trans hw'
      have triangle := norm_sub_norm_le z w
      nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hz)])
    have upper := eval_error hd.le (hqdeg n).le z hz he.le (fun i hi => (hn ⟨i,by omega⟩).le)
    rw [heval,zero_sub,norm_neg] at upper
    rw [hd,mul_pow] at lower
    have heq : ((d:ℝ)+1)*e = (1-r)^d/2 := by dsimp [e]; field_simp
    rw [heq] at upper
    have hx : 0 < (1-r)^d * ‖z‖^d := by positivity
    linarith
  · obtain ⟨z,hz,hzero⟩ : ∃ z : ℂ, 1 ≤ ‖z‖ ∧ p.eval z = 0 := by
      simpa only [InDisk,not_forall,exists_prop,not_not] using hs
    have hz' : 1 < ‖z‖ := lt_of_le_of_ne hz (fun he => hcircle z he.symm hzero)
    have hpos : 0 < (‖z‖-1)^d := pow_pos (by linarith) _
    have ev : Tendsto (fun n => (q n).eval z) atTop (𝓝 (p.eval z)) := by
      simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hqdeg _).le) z,
        eval_eq_sum_range' (Nat.lt_succ_of_le hd.le) z]
      exact tendsto_finsetSum _ (fun i _ => (hcv i).mul_const _)
    rw [hzero] at ev
    have bound := Metric.tendsto_nhds.mp ev _ hpos
    filter_upwards [bound] with n hn
    simp only [hs,iff_false]
    intro hst
    have hl := monic_eval_lower (hq n) z (b:=‖z‖-1) (by linarith) (fun w hw => by
      have hw' : ‖w‖ < 1 := by
        by_contra! hu
        exact hst w hu ((mem_roots (hq n).ne_zero).mp hw)
      linarith [norm_sub_norm_le z w])
    rw [hqdeg n] at hl
    simpa [dist_zero_right] using (not_lt_of_ge hl (by simpa using hn))

end MO482736
end

section
open Polynomial Filter
open scoped Topology
namespace MO482736

/-- The real monic polynomial given by its first d coefficients, viewed over the complex field. -/
noncomputable def monicVector (d : ℕ) (a : ℕ → ℝ) : ℂ[X] :=
  X^d + Polynomial.ofFn d (fun i : Fin d => (a i.val : ℂ))

theorem monicVector_monic (d : ℕ) (a : ℕ → ℝ) : (monicVector d a).Monic :=
  monic_X_pow_add (ofFn_degree_lt _)

theorem monicVector_degree (d : ℕ) (a : ℕ → ℝ) : (monicVector d a).natDegree=d := by
  unfold monicVector
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using ofFn_degree_lt (fun i : Fin d => (a i.val : ℂ)))]
  simp

theorem monicVector_coeff (d i : ℕ) (a : ℕ → ℝ) :
    (monicVector d a).coeff i = if i<d then (a i : ℂ) else if i=d then 1 else 0 := by
  by_cases h : i<d
  · simp [monicVector,coeff_X_pow,h,h.ne,ofFn_coeff_eq_val_of_lt]
  · simp [monicVector,coeff_X_pow,h,ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h)]

/-- A positive exterior zero and a disk-stable quotient. Multiplicities are encoded by polynomial
factorization, so an additional occurrence of the exterior zero is excluded. -/
def IsPisotMonic (p : ℂ[X]) : Prop :=
  ∃ r : ℝ, 1 < r ∧ ∃ q : ℂ[X], InDisk q ∧ p=(X-C (r:ℂ))*q

theorem one_exterior_criterion (r : ℝ) (q : ℂ[X]) (hr : 1 < |r|) :
    IsPisotMonic ((X-C (r:ℂ))*q) ↔ 1<r ∧ InDisk q := by
  constructor
  · rintro ⟨s,hs,h,hh,hfactor⟩
    have hz := congrArg (fun p : ℂ[X] => p.eval (r:ℂ)) hfactor
    simp only [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul] at hz
    have hr' : 1 ≤ ‖(r:ℂ)‖ := by simpa using hr.le
    have he := (mul_eq_zero.mp hz.symm).resolve_right (hh _ hr')
    have hrs : r=s := by exact_mod_cast sub_eq_zero.mp he
    subst s
    have hn : (X-C (r:ℂ)) ≠ 0 := X_sub_C_ne_zero _
    have hqh := mul_left_cancel₀ hn hfactor
    exact ⟨hs,hqh ▸ hh⟩
  · rintro ⟨hr',hq⟩
    exact ⟨r,hr',q,hq,rfl⟩

theorem synthetic_factor (d : ℕ) (a : ℕ → ℝ) (e y : ℝ) (he : e ≠ 0)
    (hy : 1+y*lowH a (e*y) d = 0) :
    monicVector (d+1) (fun i => a i/e) =
      (X - C (((e*y)⁻¹ : ℝ) : ℂ)) *
      monicVector d (fun i => -y * lowH a (e*y) i) := by
  let Q := monicVector d (fun i => -y * lowH a (e*y) i)
  have hny : y ≠ 0 := by rintro rfl; simp at hy
  have top : -y*lowH a (e*y) d=1 := by linarith
  have coeff (i : ℕ) (hi : i≤d) : Q.coeff i = ((-y*lowH a (e*y) i : ℝ) : ℂ) := by
    simp only [Q,monicVector_coeff]
    rcases hi.lt_or_eq with hl | rfl
    · simp [hl]
    · simp [top]
  change _ = (X-C _) * Q
  rw [sub_mul]
  ext i
  cases i with
  | zero =>
    rw [monicVector_coeff,if_pos (by omega),coeff_sub,coeff_X_mul_zero,coeff_C_mul,coeff 0 (by omega)]
    push_cast
    simp only [lowH,zero_sub]
    norm_cast
    field_simp
  | succ i =>
    rw [monicVector_coeff,coeff_sub,coeff_X_mul,coeff_C_mul]
    rcases lt_trichotomy i d with h | rfl | h
    · rw [if_pos (by omega),coeff i h.le,coeff (i+1) (by omega),lowH]
      norm_cast
      field_simp
      ring
    · rw [if_neg (by omega),if_pos rfl,coeff i (by omega),top]
      have hz : Q.coeff (i+1) = 0 := by simp [Q,monicVector_coeff]
      simp [hz]
    · have h₁ : Q.coeff i=0 := by simp [Q,monicVector_coeff,show ¬i<d by omega,h.ne']
      have h₂ : Q.coeff (i+1)=0 := by simp [Q,monicVector_coeff,show ¬i+1<d by omega,show i+1≠d by omega]
      simp [h₁,h₂,show ¬i+1<d+1 by omega,h.ne']

end MO482736
end

section
open Polynomial Filter
open scoped Topology
namespace MO482736

/-- The fixed-degree deterministic limit. The leading coefficient of the lower-degree
polynomial determines the sign of the escaping zero. -/
theorem eventual_pisot_iff {a : ℕ → ℕ → ℝ} {A : ℕ → ℝ} {e : ℕ → ℝ} {d : ℕ}
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (A i))) (he : Tendsto e atTop (𝓝 0))
    (hepos : ∀ᶠ n in atTop, 0 < e n) (hA : A d ≠ 0)
    (hcircle : ∀ z : ℂ, ‖z‖ = 1 → (monicVector d (fun i => A i/A d)).eval z ≠ 0) :
    ∀ᶠ n in atTop, IsPisotMonic (monicVector (d+1) (fun i => a n i/e n)) ↔
      A d < 0 ∧ InDisk (monicVector d (fun i => A i/A d)) := by
  obtain ⟨y,hy,hyroot⟩ := escaping_parameter ha he hA
  let w (n : ℕ) := e n * y n
  have hw : Tendsto w atTop (𝓝 0) := by simpa [w] using he.mul hy
  let Q (n : ℕ) := monicVector d (fun i => -y n * lowH (a n) (w n) i)
  let P := monicVector d (fun i => A i/A d)
  have cv (i : ℕ) : Tendsto (fun n => (Q n).coeff i) atTop (𝓝 (P.coeff i)) := by
    simp only [Q,P,monicVector_coeff]
    by_cases hi : i<d
    · simp only [hi,if_true]
      apply Complex.continuous_ofReal.continuousAt.tendsto.comp
      simpa only [neg_neg,div_eq_mul_inv,mul_comm] using hy.neg.mul (lowH_tends ha hw i)
    · simp only [hi,if_false]
      exact tendsto_const_nhds
  have sc := eventually_stable_iff (monicVector_monic _ _) (monicVector_degree _ _)
    (fun n => monicVector_monic _ _) (fun n => monicVector_degree _ _) cv hcircle
  have ysign : ∀ᶠ n in atTop, y n ≠ 0 ∧ (0 < y n ↔ A d < 0) := by
    rcases lt_or_gt_of_ne hA with hl | hr
    · have hpos : 0 < -(A d)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hl)
      filter_upwards [hy.eventually_const_lt hpos] with n hn
      exact ⟨hn.ne',by simp [hn,hl]⟩
    · have hneg : -(A d)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hr)
      filter_upwards [hy.eventually_lt_const hneg] with n hn
      exact ⟨hn.ne,by simp [hn.not_gt,hr.not_gt]⟩
  have hwsmall := (tendsto_zero_iff_norm_tendsto_zero.mp hw).eventually_lt_const zero_lt_one
  filter_upwards [sc,hyroot,hepos,ysign,hwsmall] with n hs hroot hep hys hsmall
  have wh : w n ≠ 0 := mul_ne_zero hep.ne' hys.1
  have hwabs : 1 < |(w n)⁻¹| := by
    rw [abs_inv]
    exact (one_lt_inv₀ (abs_pos.mpr wh)).mpr hsmall
  have orient : 1 < (w n)⁻¹ ↔ A d < 0 := by
    rw [← hys.2]
    constructor
    · intro hh
      have hp := inv_pos.mp (zero_lt_one.trans hh)
      exact pos_of_mul_pos_right hp hep.le
    · intro hh
      exact (one_lt_inv₀ (mul_pos hep hh)).mpr ((le_abs_self _).trans_lt hsmall)
  rw [synthetic_factor d (a n) (e n) (y n) hep.ne' hroot]
  change IsPisotMonic ((X-C (((w n)⁻¹ : ℝ) : ℂ)) * Q n) ↔ _
  rw [one_exterior_criterion _ _ hwabs,orient,hs]

end MO482736
end

section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
namespace MO482736.Grid

def unitLaw : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw, Real.volume_Ico]

def cubeLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => unitLaw)

instance (n : ℕ) : IsProbabilityMeasure (cubeLaw n) := by unfold cubeLaw; infer_instance

def integerLaw (M : ℕ) : Measure ℤ := uniformOn (Icc (-(M:ℤ)) M)

def integerCube (n M : ℕ) : Measure (Fin n → ℤ) := Measure.pi (fun _ => integerLaw M)

def roundCoeff (M : ℕ) (x : ℝ) : ℤ := ⌊(2*(M:ℝ)+1)*x⌋ - M

theorem measurable_roundCoeff (M : ℕ) : Measurable (roundCoeff M) := by
  unfold roundCoeff
  fun_prop

theorem normalized_tendsto (x : ℝ) :
    Tendsto (fun M : ℕ => (roundCoeff M x : ℝ) / M) atTop (𝓝 (2*x-1)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun M : ℕ => (2*x-1) + (x-1)/M) (h := fun M : ℕ => (2*x-1)+x/M)
  · simpa using (tendsto_const_nhds (x := 2*x-1)).add (tendsto_const_div_atTop_nhds_zero_nat (x-1))
  · simpa using (tendsto_const_nhds (x := 2*x-1)).add (tendsto_const_div_atTop_nhds_zero_nat x)
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hm : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0<M)
    have hb := Int.lt_floor_add_one ((2*(M:ℝ)+1)*x)
    unfold roundCoeff
    push_cast
    field_simp
    rw [mul_comm (2 * (M : ℝ) + 1) x] at hb
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hm : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0<M)
    have hb := Int.floor_le ((2*(M:ℝ)+1)*x)
    unfold roundCoeff
    push_cast
    field_simp
    nlinarith

private theorem digit_mem (M : ℕ) {x : ℝ} (hx : x ∈ Ico 0 1) :
    roundCoeff M x ∈ Icc (-(M:ℤ)) M := by
  have hm : 0 < 2*(M:ℝ)+1 := by positivity
  have h₁ : 0 ≤ ⌊(2*(M:ℝ)+1)*x⌋ := Int.floor_nonneg.mpr (mul_nonneg hm.le hx.1)
  have h₂ : ⌊(2*(M:ℝ)+1)*x⌋ < 2*(M:ℤ)+1 := by
    apply Int.floor_lt.mpr
    push_cast
    nlinarith [mul_lt_mul_of_pos_left hx.2 hm]
  change _ ≤ _ ∧ _ ≤ _
  unfold roundCoeff
  omega

private theorem round_fiber (M : ℕ) (j : ℤ) :
    roundCoeff M ⁻¹' {j} =
      Ico (((j:ℝ)+M)/(2*(M:ℝ)+1)) (((j:ℝ)+M+1)/(2*(M:ℝ)+1)) := by
  ext x
  have hm : 0 < 2*(M:ℝ)+1 := by positivity
  change ⌊(2*(M:ℝ)+1)*x⌋-(M:ℤ) = j ↔ _ ∧ _
  rw [sub_eq_iff_eq_add, Int.floor_eq_iff,div_le_iff₀ hm,lt_div_iff₀ hm]
  push_cast
  ring_nf

theorem round_atom (M : ℕ) (j : ℤ) :
    unitLaw (roundCoeff M ⁻¹' {j}) =
      if j ∈ Icc (-(M:ℤ)) M then ENNReal.ofReal (1/(2*(M:ℝ)+1)) else 0 := by
  have hm : 0 < 2*(M:ℝ)+1 := by positivity
  rw [unitLaw,Measure.restrict_apply ((measurable_roundCoeff M) (measurableSet_singleton j))]
  by_cases hj : j ∈ Icc (-(M:ℤ)) M
  · rw [if_pos hj,round_fiber]
    have h₁ : -(M:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj.1
    have h₂ : (j:ℝ) ≤ M := by exact_mod_cast hj.2
    have hs : Ico (((j:ℝ)+M)/(2*(M:ℝ)+1)) (((j:ℝ)+M+1)/(2*(M:ℝ)+1)) ⊆ Ico 0 1 := by
      intro x hx
      constructor
      · exact (div_nonneg (by linarith) hm.le).trans hx.1
      · exact hx.2.trans_le ((div_le_one hm).mpr (by linarith))
    rw [inter_eq_left.mpr hs,Real.volume_Ico]
    congr 1
    ring
  · rw [if_neg hj]
    have he : (roundCoeff M ⁻¹' {j}) ∩ Ico 0 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hr : roundCoeff M x = j := hx.1
      exact hj (hr ▸ digit_mem M hx.2)
    simp [he]

theorem map_round (M : ℕ) : unitLaw.map (roundCoeff M) = integerLaw M := by
  apply Measure.ext_of_singleton
  intro j
  rw [Measure.map_apply (measurable_roundCoeff M) (measurableSet_singleton j),round_atom]
  let S := Finset.Icc (-(M:ℤ)) M
  have he : integerLaw M ({j} : Set ℤ) = (((S ∩ {j}).card : ℝ≥0∞) / S.card) := by
    simpa [integerLaw,S] using (uniformOn_apply_finset (s:=S) (t:=({j}:Finset ℤ)))
  rw [he]
  have hcard : S.card = 2*M+1 := by simp [S, Int.card_Icc]; omega
  rw [hcard]
  by_cases hj : j ∈ Icc (-(M:ℤ)) M
  · have hmem : j ∈ S := Finset.mem_Icc.mpr hj
    rw [if_pos hj,Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hmem)]
    simp [show 0<(2*(M:ℝ)+1) by positivity]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (ENNReal.ofReal_natCast (2*M+1))
  · have hmem : j ∉ S := fun h => hj (Finset.mem_Icc.mp h)
    rw [if_neg hj,Finset.inter_singleton_of_notMem hmem]
    simp

theorem map_round_cube (n M : ℕ) :
    (cubeLaw n).map (fun x i => roundCoeff M (x i)) = integerCube n M := by
  unfold cubeLaw integerCube
  rw [Measure.pi_map_pi (f := fun _ : Fin n => roundCoeff M)
    (fun _ => (measurable_roundCoeff M).aemeasurable)]
  simp only [map_round]

theorem grid_event_limit (n : ℕ) (E : ℕ → Set (Fin n → ℤ)) (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hE : ∀ M, MeasurableSet (E M))
    (he : ∀ᵐ x ∂cubeLaw n, ∀ᶠ M in atTop, (fun i => roundCoeff M (x i)) ∈ E M ↔ x ∈ A) :
    Tendsto (fun M => integerCube n M (E M)) atTop (𝓝 (cubeLaw n A)) := by
  have hm (M : ℕ) : Measurable (fun (x : Fin n → ℝ) i => roundCoeff M (x i)) :=
    measurable_pi_lambda _ fun i => (measurable_roundCoeff M).comp (measurable_pi_apply i)
  have heq (M : ℕ) : integerCube n M (E M) =
      cubeLaw n ((fun (x : Fin n → ℝ) i => roundCoeff M (x i)) ⁻¹' E M) := by
    rw [← map_round_cube,Measure.map_apply (hm M) (hE M)]
  simp_rw [heq]
  exact tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA
    (fun M => hm M (hE M)) he

end MO482736.Grid
end
end

section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
namespace MO482736.Grid

def box (n M : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(M:ℤ)) M

theorem mem_box {n M : ℕ} {x : Fin n → ℤ} :
    x ∈ box n M ↔ ∀ i, x i ∈ Icc (-(M:ℤ)) M := by
  simp [box, Finset.mem_Icc, Set.mem_Icc]

theorem card_box (n M : ℕ) : (box n M).card = (2*M+1)^n := by
  have h : (Finset.Icc (-(M:ℤ)) M).card = 2*M+1 := by simp [Int.card_Icc]; omega
  simp [box,Fintype.card_piFinset,h]

private instance (M : ℕ) : IsProbabilityMeasure (integerLaw M) :=
  isProbabilityMeasure_uniformOn (Set.finite_Icc _ _) ⟨0,by simp⟩

private theorem integer_atom (M : ℕ) (j : ℤ) :
    integerLaw M {j} = if j ∈ Icc (-(M:ℤ)) M then ((1:ℝ≥0∞)/(2*M+1)) else 0 := by
  rw [← map_round, Measure.map_apply (measurable_roundCoeff M) (measurableSet_singleton j),round_atom]
  split
  · simp [show 0 < 2*(M:ℝ)+1 by positivity]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (ENNReal.ofReal_natCast (2*M+1))
  · rfl

theorem integerCube_uniformOn (n M : ℕ) :
    integerCube n M = uniformOn (box n M : Set (Fin n → ℤ)) := by
  classical
  apply Measure.ext_of_singleton
  intro x
  change (Measure.pi fun _ : Fin n => integerLaw M) {x} = _
  rw [Measure.pi_singleton]
  have hu : uniformOn (box n M : Set (Fin n → ℤ)) {x} =
      (((box n M ∩ {x}).card : ℝ≥0∞) / (box n M).card) := by
    simpa using uniformOn_apply_finset (s := box n M) (t := ({x} : Finset _))
  rw [hu,card_box]
  simp_rw [integer_atom]
  by_cases hx : x ∈ box n M
  · have hx' := mem_box.mp hx
    rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hx)]
    simp [hx',ENNReal.inv_pow]
  · have hx' : ∃ i, x i ∉ Icc (-(M:ℤ)) M := by
      simpa only [mem_box,not_forall] using hx
    obtain ⟨i, hi⟩ := hx'
    rw [Finset.inter_singleton_of_notMem hx,Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
    simp

theorem integerCube_event (n M : ℕ) (E : Set (Fin n → ℤ)) [DecidablePred (· ∈ E)] :
    integerCube n M E = (((box n M).filter (· ∈ E)).card : ℝ≥0∞) / ((2*M+1 : ℕ)^n : ℕ) := by
  classical
  rw [integerCube_uniformOn, ← uniformOn_inter_self (box n M).finite_toSet]
  have h : (box n M : Set (Fin n → ℤ)) ∩ E = ↑((box n M).filter (· ∈ E)) := by ext; simp
  rw [h,uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), card_box]

theorem normalized_vector_tendsto (n : ℕ) (x : Fin n → ℝ) :
    Tendsto (fun M : ℕ => fun i => (roundCoeff M (x i) : ℝ) / M) atTop (𝓝 (fun i => 2*x i-1)) :=
  tendsto_pi_nhds.mpr fun i => normalized_tendsto (x i)

end MO482736.Grid
end
end

section
open Polynomial ComplexConjugate Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace MO482736.Grid

private instance : NullSingletonClass unitLaw := by unfold unitLaw; infer_instance

theorem ae_lead_ne_zero (d : ℕ) : ∀ᵐ x ∂cubeLaw (d+1), 2*x (Fin.last d)-1 ≠ 0 := by
  have hp := measurePreserving_eval (fun _ : Fin (d+1) => unitLaw) (Fin.last d)
  have h : ∀ᵐ y ∂unitLaw, y ≠ (1/2:ℝ) := by simp [ae_iff]
  filter_upwards [hp.quasiMeasurePreserving.ae h] with x hx
  change x (Fin.last d) ≠ 1/2 at hx
  exact fun he => hx (by linarith)

/-- Fixing the coefficients of all positive powers leaves only finitely many
possible constant terms giving a zero on the unit circle. -/
theorem finite_circle_shifts (p : ℝ[X]) :
    {a : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ (aeval z p) = (a:ℂ)}.Finite := by
  classical
  by_cases hd : p.natDegree = 0
  · apply (finite_singleton (p.coeff 0)).subset
    rintro a ⟨z,_,ha⟩
    rw [eq_C_of_natDegree_eq_zero hd] at ha
    simpa using ha.symm
  let H : ℝ[X] := X^p.natDegree*p - p.reverse
  have hp : p ≠ 0 := fun h => hd (by simp [h])
  have hH : H ≠ 0 := by
    intro he
    have h1 := congrArg natDegree (sub_eq_zero.mp he)
    rw [natDegree_X_pow_mul _ hp] at h1
    have h2 := reverse_natDegree_le p
    omega
  apply ((H.aroots ℂ).toFinset.finite_toSet.image (fun z : ℂ => (aeval z p).re)).subset
  rintro a ⟨z,hz,ha⟩
  refine ⟨z,?_,by simp [ha]⟩
  apply Multiset.mem_toFinset.mpr
  refine mem_aroots.mpr ⟨hH,?_⟩
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
  have hr := eval₂_reverse_mul_pow (algebraMap ℝ ℂ) z⁻¹ p
  simp only [invOf_eq_inv,inv_inv,← aeval_def] at hr
  have hi : aeval z⁻¹ p = (a:ℂ) := by rw [Complex.inv_eq_conj hz,aeval_conj,ha,Complex.conj_ofReal]
  rw [hi,inv_pow] at hr
  change (aeval z) (X^p.natDegree*p - p.reverse) = 0
  simp only [map_sub,map_mul,map_pow,aeval_X,ha,sub_eq_zero]
  field_simp [hz0] at hr
  linear_combination -hr

private def value (d : ℕ) (x : (Fin d → ℝ) × ℝ) (z : ℂ) : ℂ :=
  ((2*x.2-1 : ℝ):ℂ) + ∑ i : Fin d, ((2*x.1 i-1 : ℝ):ℂ)*z^(i.val+1)

private theorem closed_bad (d : ℕ) :
    IsClosed {x : (Fin d → ℝ) × ℝ | ∃ z : ℂ, ‖z‖=1 ∧ value d x z = 0} := by
  let S := {z : ℂ // ‖z‖=1}
  have hsc : IsCompact {z : ℂ | ‖z‖=1} := by
    simpa [Metric.sphere,dist_zero_right] using isCompact_sphere (0:ℂ) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp hsc
  have hval : Continuous (fun q : ((Fin d → ℝ) × ℝ) × S => value d q.1 (q.2:ℂ)) := by
    dsimp only [S]
    unfold value
    fun_prop
  have hh := isClosedMap_fst_of_compactSpace _ (isClosed_eq hval continuous_const (g:=fun _ => (0:ℂ)))
  convert hh using 1
  ext x
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨(x,⟨z,hz⟩),he,rfl⟩
  · rintro ⟨⟨y,z⟩,he,rfl⟩
    exact ⟨z,z.prop,he⟩

private theorem finite_bad_section (d : ℕ) (y : Fin d → ℝ) :
    {a : ℝ | ∃ z : ℂ, ‖z‖=1 ∧ value d (y,a) z = 0}.Finite := by
  let p : ℝ[X] := ∑ i : Fin d, C (2*y i-1)*X^(i.val+1)
  have he (z : ℂ) : aeval z p = ∑ i : Fin d, ((2*y i-1 : ℝ):ℂ)*z^(i.val+1) := by
    simp [p]
  apply ((finite_circle_shifts p).image fun b : ℝ => (1-b)/2).subset
  rintro a ⟨z,hz,ha⟩
  refine ⟨1-2*a,⟨z,hz,?_⟩,by ring⟩
  change ((2*a-1:ℝ):ℂ) + _ = 0 at ha
  rw [he]
  push_cast at *
  linear_combination ha

theorem ae_no_circle (d : ℕ) : ∀ᵐ x ∂cubeLaw (d+1), ∀ z : ℂ, ‖z‖=1 →
    (∑ i : Fin (d+1), ((2*x i-1:ℝ):ℂ)*z^i.val) ≠ 0 := by
  let B := {x : (Fin d → ℝ) × ℝ | ∃ z : ℂ, ‖z‖=1 ∧ value d x z = 0}
  have hB : MeasurableSet B := (closed_bad d).measurableSet
  have hgood : ∀ᵐ v ∂(cubeLaw d).prod unitLaw, v ∈ Bᶜ := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hB.compl).mpr
    apply Eventually.of_forall
    intro y
    rw [ae_iff]
    simpa [B] using (finite_bad_section d y).measure_zero unitLaw
  let f : (Fin (d+1) → ℝ) → (Fin d → ℝ) × ℝ := fun x => (fun i => x i.succ,x 0)
  have hf : MeasurePreserving f (cubeLaw (d+1)) ((cubeLaw d).prod unitLaw) := by
    have h := Measure.measurePreserving_swap.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => unitLaw) 0)
    have h' : MeasurePreserving (fun x : Fin (d+1) → ℝ => (Fin.tail x,x 0))
        (cubeLaw (d+1)) ((cubeLaw d).prod unitLaw) := by
      simpa [cubeLaw,MeasurableEquiv.piFinSuccAbove,Fin.zero_succAbove,Fin.consEquiv,Function.comp_def] using h
    exact h'
  filter_upwards [hf.quasiMeasurePreserving.ae hgood] with x hx
  intro z hz he
  apply hx
  refine ⟨z,hz,?_⟩
  simpa [value,f,Fin.sum_univ_succ] using he

end MO482736.Grid
end
end

section
open Polynomial ComplexConjugate
namespace MO482736

def schurDen (t : ℂ) := 1-t*(conj t)



private theorem den_ne {t : ℂ} (ht : ‖t‖<1) : schurDen t≠0 := by
  intro h
  have ht' : t*(conj t)=1 := by unfold schurDen at h; linear_combination -h
  have hh := congrArg norm ht'
  simp only [norm_mul,Complex.norm_conj,norm_one] at hh
  nlinarith [norm_nonneg t]

private theorem den_conj (t : ℂ) : conj (schurDen t)=schurDen t := by simp [schurDen,mul_comm]

noncomputable def schurPrev (p : ℂ[X]) (n : ℕ) :=
  C (schurDen (p.coeff 0))⁻¹ * (p - C (p.coeff 0) * reflectConj (n+1) p).divX

private theorem prev_coeff (p : ℂ[X]) {n j : ℕ} (hj : j≤n) :
    (schurPrev p n).coeff j =
    (p.coeff (j+1)-p.coeff 0*(conj (p.coeff (n-j)))) / schurDen (p.coeff 0) := by
  simp only [schurPrev,coeff_C_mul,coeff_divX,coeff_sub,reflectConj,coeff_map,coeff_reflect,
    revAt_le (by omega : j+1≤n+1),Nat.add_sub_add_right,div_eq_inv_mul]

private theorem prev_degree_le {p : ℂ[X]} {n : ℕ} (hd : p.natDegree=n+1) :
    (schurPrev p n).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hg := (p.coeff_eq_zero_of_natDegree_lt (show p.natDegree<j+1 by omega))
  simp [schurPrev,coeff_divX,reflectConj,coeff_map,Polynomial.revAt_eq_self_of_lt (show n+1<j+1 by omega),hg]

private theorem prev_top {p : ℂ[X]} {n : ℕ} (hd : p.natDegree=n+1) (hm : p.Monic)
    (ht : ‖p.coeff 0‖<1) : (schurPrev p n).coeff n=1 := by
  have hh : p.coeff (n+1)=1 := hd ▸ hm.coeff_natDegree
  rw [prev_coeff p le_rfl,Nat.sub_self,hh,← schurDen,div_self (den_ne ht)]

theorem schurPrev_degree {p : ℂ[X]} {n : ℕ} (hd : p.natDegree=n+1) (hm : p.Monic)
    (ht : ‖p.coeff 0‖<1) : (schurPrev p n).natDegree=n :=
  natDegree_eq_of_le_of_coeff_ne_zero (prev_degree_le hd) (by rw [prev_top hd hm ht]; exact one_ne_zero)

theorem schurPrev_monic {p : ℂ[X]} {n : ℕ} (hd : p.natDegree=n+1) (hm : p.Monic)
    (ht : ‖p.coeff 0‖<1) : (schurPrev p n).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n (prev_degree_le hd) (prev_top hd hm ht)

/-- Recover the original polynomial from its constant term and its reduced monic polynomial. -/
theorem schurStep_prev {p : ℂ[X]} {n : ℕ} (hd : p.natDegree=n+1) (hm : p.Monic)
    (ht : ‖p.coeff 0‖<1) : schurStep (schurPrev p n) (p.coeff 0)=p := by
  let t := p.coeff 0
  have hr := schurPrev_degree hd hm ht
  have hmon := schurPrev_monic hd hm ht
  ext j
  by_cases hj : n+1<j
  · have h₁ : (schurStep (schurPrev p n) (p.coeff 0)).natDegree<j := by
      rw [schurStep_degree hmon _,hr]; exact hj
    rw [coeff_eq_zero_of_natDegree_lt h₁,coeff_eq_zero_of_natDegree_lt (show p.natDegree<j by omega)]
  cases j with
  | zero => simp [schurStep,reflectConj,coeff_map,hr,prev_top hd hm ht]
  | succ j =>
    have hj' : j≤n := by omega
    by_cases he : j=n
    · subst j
      have hx : (reflectConj n (schurPrev p n)).coeff (n+1)=0 := by
        simp [reflectConj,coeff_map,revAt_eq_self_of_lt,coeff_eq_zero_of_natDegree_lt (p:=schurPrev p n) (n:=n+1) (by omega)]
      have hpt : p.coeff (n+1)=1 := hd ▸ hm.coeff_natDegree
      simp [schurStep,hr,coeff_X_mul,prev_top hd hm ht,hx,hpt]
    · have hjn : j+1≤n := by omega
      simp only [schurStep,coeff_add,coeff_X_mul,hr,coeff_C_mul,reflectConj,coeff_map,coeff_reflect,
        revAt_le hjn]
      rw [prev_coeff p hj',prev_coeff p (Nat.sub_le _ _)]
      have h₁ : n-(j+1)+1=n-j := by omega
      have h₂ : n-(n-(j+1))=j+1 := by omega
      rw [h₁,h₂]
      change (p.coeff (j+1)-t*conj (p.coeff (n-j))) / schurDen t +
        t*conj ((p.coeff (n-j) - t*conj (p.coeff (j+1))) / schurDen t)=_
      rw [map_div₀,map_sub,map_mul,Complex.conj_conj,den_conj]
      rw [← mul_div_assoc,← add_div,div_eq_iff (den_ne ht)]
      unfold schurDen
      ring

private theorem prod_norm_lt_one {a : Multiset ℂ} (hn : a ≠ 0) (h : ∀ r ∈ a, ‖r‖<1) :
    ‖(a.map Neg.neg).prod‖ < 1 := by
  induction a using Multiset.induction_on with
  | empty => contradiction
  | cons r a ih =>
    have hr := h r (by simp)
    by_cases ha : a=0
    · simpa [ha] using hr
    · have hh := ih ha (fun v hv => h v (Multiset.mem_cons_of_mem hv))
      simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul,norm_neg]
      simpa using mul_lt_mul'' hr hh (norm_nonneg _) (by norm_num)

theorem inDisk_const_lt {p : ℂ[X]} (hm : p.Monic) (hs : InDisk p) (hd : 0<p.natDegree) :
    ‖p.coeff 0‖<1 := by
  have split : p.Splits := IsAlgClosed.splits _
  have hp := split.eq_prod_roots_of_monic hm
  have hsize := split.natDegree_eq_card_roots
  have h := prod_norm_lt_one (a:=p.roots) (by intro he; simp [he] at hsize; omega) (fun r hr => by
    by_contra! hn
    exact hs r hn ((mem_roots hm.ne_zero).mp hr))
  have hh : p.coeff 0 = (p.roots.map Neg.neg).prod := by
    change (constantCoeff p) = _
    conv_lhs => rw [hp]
    rw [map_multiset_prod,Multiset.map_map]
    simp
  rwa [hh]

theorem schurStep_const {p : ℂ[X]} (hm : p.Monic) (t : ℂ) :
    (schurStep p t).coeff 0=t := by
  simp [schurStep,reflectConj,coeff_map,hm.coeff_natDegree]

theorem schurPrev_step {p : ℂ[X]} (hm : p.Monic) {t : ℂ} (ht : ‖t‖<1) :
    schurPrev (schurStep p t) p.natDegree = p := by
  have hh : schurStep p t-C t*reflectConj (p.natDegree+1) (schurStep p t) = C (schurDen t) * (X*p) := by
    rw [reflect_step,schurStep]
    simp only [schurDen,map_sub,map_one,map_mul]
    ring
  rw [schurPrev,schurStep_const hm,hh]
  ext i
  simp [coeff_divX,coeff_X_mul,den_ne ht]

/-- Every positive-degree Schur stable monic polynomial is generated by one unique prescribed
reflection parameter, its constant term, and a stable monic polynomial of one lower degree. -/
theorem exists_schur_prev {p : ℂ[X]} {n} (hm : p.Monic) (hd : p.natDegree=n+1) (hs : InDisk p) :
    ‖p.coeff 0‖<1 ∧ ∃ q : ℂ[X], q.Monic ∧ q.natDegree=n ∧ InDisk q ∧ schurStep q (p.coeff 0)=p := by
  have ht := inDisk_const_lt hm hs (by omega)
  have he := schurStep_prev hd hm ht
  have hq := schurPrev_monic hd hm ht
  have hsr : InDisk (schurStep (schurPrev p n) (p.coeff 0)) := by rw [he]; exact hs
  exact ⟨ht,schurPrev p n,hq,schurPrev_degree hd hm ht,(schurStep_stable_iff hq ht).mp hsr,he⟩

end MO482736
end

section
open Polynomial ComplexConjugate
namespace MO482736

abbrev ReflectionParameter := Set.Ioo (-1 : ℝ) 1
abbrev StableReal (n : ℕ) :=
  {p : ℝ[X] // p.Monic ∧ p.natDegree=n ∧ InDisk (p.map (algebraMap ℝ ℂ))}

noncomputable def realStep (p : ℝ[X]) (t : ℝ) : ℝ[X] := X*p+C t*p.reverse
noncomputable def realPrev (p : ℝ[X]) (n : ℕ) : ℝ[X] :=
  C (1-(p.coeff 0)^2)⁻¹ * (p-C (p.coeff 0)*p.reflect (n+1)).divX

private theorem reflected_real (p : ℝ[X]) (n : ℕ) :
    reflectConj n (p.map (algebraMap ℝ ℂ)) = (p.reflect n).map (algebraMap ℝ ℂ) := by
  ext i
  simp [reflectConj,coeff_map]

theorem realStep_map (p : ℝ[X]) (t : ℝ) :
    (realStep p t).map (algebraMap ℝ ℂ) = schurStep (p.map (algebraMap ℝ ℂ)) (t:ℂ) := by
  simp [realStep,schurStep,natDegree_map,reflected_real,Polynomial.reverse]

theorem realPrev_map (p : ℝ[X]) (n : ℕ) :
    (realPrev p n).map (algebraMap ℝ ℂ) = schurPrev (p.map (algebraMap ℝ ℂ)) n := by
  ext j
  simp [realPrev,schurPrev,schurDen,coeff_map,coeff_divX,reflected_real,pow_two]

private theorem mapped_lt (t : ReflectionParameter) : ‖((t.val:ℝ):ℂ)‖<1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
  exact t.property

noncomputable def realExtend {n} (t : ReflectionParameter) (p : StableReal n) : StableReal (n+1) := by
  have hm := p.property.1.map (algebraMap ℝ ℂ)
  have hd := schurStep_degree hm (t:ℝ)
  have hmo := schurStep_monic hm (t:ℝ)
  rw [← realStep_map,monic_map_iff] at hmo
  rw [← realStep_map,natDegree_map,natDegree_map,p.property.2.1] at hd
  exact ⟨realStep p t,hmo,hd,by rw [realStep_map]; exact (schurStep_stable_iff hm (mapped_lt t)).mpr p.property.2.2⟩

private theorem constant_small {n} (p : StableReal (n+1)) : |p.val.coeff 0|<1 := by
  have hm := p.property.1.map (algebraMap ℝ ℂ)
  have hd : (p.val.map (algebraMap ℝ ℂ)).natDegree=n+1 := by rw [natDegree_map,p.property.2.1]
  simpa [coeff_map,Complex.norm_real,Real.norm_eq_abs] using inDisk_const_lt hm p.property.2.2 (show 0 < _ by omega)

private def constantParam {n} (p : StableReal (n+1)) : ReflectionParameter :=
  ⟨p.val.coeff 0,abs_lt.mp (constant_small p)⟩

noncomputable def realReduce {n} (p : StableReal (n+1)) : StableReal n := by
  have hm := p.property.1.map (algebraMap ℝ ℂ)
  have hd : (p.val.map (algebraMap ℝ ℂ)).natDegree=n+1 := by rw [natDegree_map,p.property.2.1]
  have ht : ‖(p.val.map (algebraMap ℝ ℂ)).coeff 0‖<1 := by
    simpa [coeff_map] using constant_small p
  have hmon := schurPrev_monic hd hm ht
  have hdeg := schurPrev_degree hd hm ht
  have heq := schurStep_prev hd hm ht
  have hs : InDisk (schurPrev (p.val.map (algebraMap ℝ ℂ)) n) :=
    (schurStep_stable_iff hmon ht).mp (by rw [heq]; exact p.property.2.2)
  rw [← realPrev_map,monic_map_iff] at hmon
  rw [← realPrev_map,natDegree_map] at hdeg
  exact ⟨realPrev p n,hmon,hdeg,by rw [realPrev_map]; exact hs⟩

noncomputable def realStageEquiv (n : ℕ) : ReflectionParameter × StableReal n ≃ StableReal (n+1) where
  toFun u := realExtend u.1 u.2
  invFun p := (constantParam p,realReduce p)
  left_inv := by
    rintro ⟨t,p⟩
    apply Prod.ext
    · apply Subtype.ext
      change (realStep p t).coeff 0=t.val
      apply Complex.ofReal_injective
      have h := schurStep_const (p.property.1.map (algebraMap ℝ ℂ)) (t.val:ℂ)
      simpa [← realStep_map,coeff_map] using h
    · apply Subtype.ext
      change realPrev (realStep p t) n=p.val
      apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      rw [realPrev_map,realStep_map]
      have h := schurPrev_step (p.property.1.map (algebraMap ℝ ℂ)) (mapped_lt t)
      simpa only [natDegree_map,p.property.2.1] using h
  right_inv := by
    intro p
    apply Subtype.ext
    change realStep (realPrev p n) (p.val.coeff 0)=p.val
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    rw [realStep_map,realPrev_map]
    have hm := p.property.1.map (algebraMap ℝ ℂ)
    have hd : (p.val.map (algebraMap ℝ ℂ)).natDegree=n+1 := by rw [natDegree_map,p.property.2.1]
    have ht : ‖(p.val.map (algebraMap ℝ ℂ)).coeff 0‖<1 := by
      simpa [coeff_map] using constant_small p
    simpa [coeff_map] using schurStep_prev hd hm ht

/-- The open cube of real Schur parameters in bijection with all monic stable real polynomials
of the prescribed degree. Coordinate zero is the constant term of the current polynomial. -/
noncomputable def schurParametersEquiv (n : ℕ) : (Fin n → ReflectionParameter) ≃ StableReal n :=
  match n with
  | 0 => {
    toFun := fun _ => ⟨1,monic_one,natDegree_one,fun _ _ => by simp⟩
    invFun := fun _ => Fin.elim0
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := by
      intro p
      apply Subtype.ext
      have hh := eq_C_of_natDegree_eq_zero p.property.2.1
      have hco := p.property.1.coeff_natDegree
      rw [p.property.2.1] at hco
      simpa [hco] using hh.symm }
  | n+1 =>
    ((Fin.consEquiv (fun _ : Fin (n+1) => ReflectionParameter)).symm.trans
      ((Equiv.refl _).prodCongr (schurParametersEquiv n))).trans (realStageEquiv n)

theorem schurParametersEquiv_succ (n) (u : Fin (n+1) → ReflectionParameter) :
    (schurParametersEquiv (n+1) u).val =
      realStep (schurParametersEquiv n (fun i => u i.succ)) (u 0) := rfl

end MO482736
end

section
open Matrix Polynomial Finset
namespace MO482736

def schurMatrix (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (if i.val=j.val then 1 else 0) + (if i.val+j.val+1=n then t else 0)

private def endsIndex {n : ℕ} : Fin 2 ⊕ Fin n → Fin (n+2)
  | .inl i => if i.val=0 then 0 else Fin.last (n+1)
  | .inr i => ⟨i.val+1,by omega⟩

private noncomputable def endsEquiv (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n+2) :=
  Equiv.ofBijective endsIndex (by
    constructor
    · intro a b e
      have h := congrArg Fin.val e
      cases a with
      | inl a =>
        cases b with
        | inl b => fin_cases a <;> fin_cases b <;> simp_all [endsIndex,Fin.last]
        | inr b =>
          fin_cases a <;> simp_all [endsIndex,Fin.last]
          omega
      | inr a =>
        cases b with
        | inl b =>
          fin_cases b <;> simp_all [endsIndex,Fin.last]
          omega
        | inr b =>
          congr 1
          exact Fin.ext (by simpa [endsIndex] using h)
    · intro i
      by_cases h : i.val=0
      · exact ⟨.inl 0,Fin.ext (by simp [endsIndex,h])⟩
      by_cases hj : i.val=n+1
      · exact ⟨.inl 1,Fin.ext (by simp [endsIndex,Fin.last,hj])⟩
      exact ⟨.inr ⟨i.val-1,by omega⟩,Fin.ext (by simp [endsIndex]; omega)⟩)

@[simp] private theorem ends_apply {n : ℕ} (x : Fin 2 ⊕ Fin n) : endsEquiv n x = endsIndex x := rfl

private theorem endsBlock (n : ℕ) (t : ℝ) :
    (schurMatrix (n+2) t).submatrix (endsEquiv n) (endsEquiv n) =
    Matrix.fromBlocks (schurMatrix 2 t) 0 0 (schurMatrix n t) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => fin_cases i <;> fin_cases j <;> simp [endsIndex,schurMatrix,Fin.last]
    | inr j =>
      fin_cases i <;> simp [endsIndex,schurMatrix,Fin.last] <;> omega
  | inr i =>
    cases j with
    | inl j => fin_cases j <;> simp [endsIndex,schurMatrix,Fin.last] <;> omega
    | inr j =>
      change (if i.val+1=j.val+1 then 1 else 0)+(if (i.val+1)+(j.val+1)+1=n+2 then t else 0) =
        (if i.val=j.val then 1 else 0)+(if i.val+j.val+1=n then t else 0)
      simp only [show (i.val+1)+(j.val+1)+1=n+2 ↔ i.val+j.val+1=n by omega,Nat.add_right_cancel_iff]

theorem det_schurMatrix_two (t : ℝ) : (schurMatrix 2 t).det=1-t^2 := by
  simp [Matrix.det_fin_two,schurMatrix,pow_two]

theorem det_schurMatrix (n : ℕ) (t : ℝ) :
    (schurMatrix n t).det = (1-t^2)^(n/2)*(1+t)^(n%2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Matrix.det_unique,schurMatrix]
  | more n ih _ =>
    rw [← Matrix.det_submatrix_equiv_self (endsEquiv n) (schurMatrix (n+2) t),endsBlock,
      Matrix.det_fromBlocks_zero₂₁,det_schurMatrix_two,ih]
    rw [show (n+2)/2=n/2+1 by omega,show (n+2)%2=n%2 by omega,pow_succ]
    ring

theorem schurMatrix_mulVec {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    (schurMatrix n t).mulVec x i=x i+t*x i.rev := by
  have hi (j : Fin n) : i.val=j.val ↔ i=j := Fin.val_inj
  have hr (j : Fin n) : i.val+j.val+1=n ↔ i.rev=j := by
    rw [← Fin.val_inj]
    change i.val+j.val+1=n ↔ n-(i.val+1)=j.val
    omega
  simp [mulVec,dotProduct,schurMatrix,hi,hr,add_mul,ite_mul,sum_add_distrib]

/-- With degree fixed, the nonconstant free coefficients are precisely this linear image.
The new constant coefficient is the reflection parameter. -/
theorem realStep_coefficients {n : ℕ} (p : StableReal n) (t : ℝ) (i : Fin n) :
    (realStep p t).coeff (i.val+1) =
    (schurMatrix n t).mulVec (fun j => p.val.coeff j.val) i := by
  rw [schurMatrix_mulVec]
  simp only [realStep,coeff_add,coeff_X_mul,coeff_C_mul,coeff_reverse,p.property.2.1,
    revAt_le (show i.val+1 ≤ n by omega)]
  rfl

theorem realStep_zero {n : ℕ} (p : StableReal n) (t : ℝ) :
    (realStep p t).coeff 0=t := by
  simp [realStep,coeff_reverse,p.property.1.coeff_natDegree]

end MO482736
end

section
open Polynomial Matrix Set
namespace MO482736

noncomputable def monicPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := X^n + ofFn n x

theorem monicPoly_map {n : ℕ} (x : Fin n → ℝ) :
    (monicPoly x).map (algebraMap ℝ ℂ) =
      (X : ℂ[X])^n + ofFn n (fun i => (x i : ℂ)) := by
  rw [monicPoly,Polynomial.map_add,Polynomial.map_pow,map_X]
  congr 1
  ext i
  by_cases h : i<n
  · simp [coeff_map,h]
  · simp [coeff_map,not_lt.mp h]

theorem monicPoly_monic {n} (x : Fin n → ℝ) : (monicPoly x).Monic := by
  apply (monic_X_pow _).add_of_left
  simpa only [degree_X_pow] using ofFn_degree_lt x

theorem monicPoly_degree {n} (x : Fin n → ℝ) : (monicPoly x).natDegree=n := by
  rw [monicPoly,natDegree_add_eq_left_of_degree_lt,natDegree_X_pow]
  simpa only [degree_X_pow] using ofFn_degree_lt x

theorem monicPoly_coeff {n} (x : Fin n → ℝ) (i : Fin n) : (monicPoly x).coeff i=x i := by
  simp [monicPoly,coeff_X_pow,ne_of_lt i.isLt]

theorem monicPoly_of_coeffs {n} (p : ℝ[X]) (hm : p.Monic) (hd : p.natDegree=n) :
    monicPoly (fun i : Fin n => p.coeff i) = p := by
  ext j
  by_cases hj : j<n
  · exact monicPoly_coeff _ ⟨j,hj⟩
  by_cases he : j=n
  · subst j
    have hco : p.coeff n=1 := by rw [← hd]; exact hm.coeff_natDegree
    simp [monicPoly,coeff_X_pow,hco]
  have hj' : n<j := by omega
  rw [coeff_eq_zero_of_natDegree_lt (p:=monicPoly _) (by rw [monicPoly_degree]; exact hj'),
    coeff_eq_zero_of_natDegree_lt (p:=p) (by omega)]

def stabilityRegion (n : ℕ) : Set (Fin n → ℝ) :=
  {x | InDisk ((monicPoly x).map (algebraMap ℝ ℂ))}

private theorem mem_region_iff {n} (x : Fin n → ℝ) :
    x ∈ stabilityRegion n ↔ ∃ p : StableReal n, ∀ i : Fin n, p.val.coeff i=x i := by
  constructor
  · intro hx
    exact ⟨⟨monicPoly x,monicPoly_monic x,monicPoly_degree x,hx⟩,monicPoly_coeff x⟩
  · rintro ⟨p,hp⟩
    have he := monicPoly_of_coeffs p.val p.property.1 p.property.2.1
    rw [funext hp] at he
    change InDisk ((monicPoly x).map _)
    rw [he]; exact p.property.2.2

set_option maxHeartbeats 1000000 in
/-- Each slice with a fixed constant coefficient is the linear Schur image of the previous region. -/
theorem stabilityRegion_slice (n : ℕ) (t : ℝ) :
    {u : Fin n → ℝ | Fin.cons t u ∈ stabilityRegion (n+1)} =
    if |t|<1 then (schurMatrix n t).mulVec '' stabilityRegion n else ∅ := by
  apply Set.ext
  intro u
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hu
    obtain ⟨p,hp⟩ := (mem_region_iff (Fin.cons t u)).mp hu
    obtain ⟨⟨s,q⟩,he⟩ := (realStageEquiv n).surjective p
    have he' : realStep q s=p.val := congrArg Subtype.val he
    have ht : s.val=t := (realStep_zero q _).symm.trans
      ((congrArg (fun P : ℝ[X] => P.coeff 0) he').trans (hp 0))
    have hs : |t|<1 := ht ▸ abs_lt.mpr s.property
    rw [if_pos hs]
    refine ⟨fun i => q.val.coeff i, (mem_region_iff _).mpr ⟨q,fun _ => rfl⟩,?_⟩
    funext i
    rw [← ht,← realStep_coefficients q,he']
    exact hp i.succ
  · by_cases ht : |t|<1
    · rw [if_pos ht]
      rintro ⟨x,hx,rfl⟩
      apply (mem_region_iff _).mpr
      obtain ⟨q,hq⟩ := (mem_region_iff x).mp hx
      let s : ReflectionParameter := ⟨t,abs_lt.mp ht⟩
      refine ⟨realExtend s q,?_⟩
      intro i
      refine Fin.cases (realStep_zero q t) (fun j => ?_) i
      change (realStep q t).coeff (j.val+1)=_
      rw [realStep_coefficients q t,funext hq]
      rfl
    · simp [ht]

theorem monicPoly_eval {n} (x : Fin n → ℝ) (z : ℂ) :
    ((monicPoly x).map (algebraMap ℝ ℂ)).eval z =
    z^n + ∑ i : Fin n, (x i : ℂ)*z^i.val := by
  simp [monicPoly,ofFn_eq_sum_monomial,Polynomial.map_sum,eval_finsetSum,eval_monomial]

/-- An exhaustion by compact root disks gives a Borel coefficient region in every degree. -/
theorem stabilityRegion_measurable (n : ℕ) : MeasurableSet (stabilityRegion n) := by
  let bad (R : ℕ) : Set (Fin n → ℝ) :=
    {x | ∃ z : ℂ, ‖z‖≤R ∧ 1≤‖z‖ ∧ ((monicPoly x).map (algebraMap ℝ ℂ)).eval z=0}
  have closed_bad (R : ℕ) : IsClosed (bad R) := by
    let D := Metric.closedBall (0:ℂ) (R:ℝ)
    let _ : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let C : Set ((Fin n → ℝ) × D) :=
      {p | 1≤‖(p.2:ℂ)‖ ∧ ((monicPoly p.1).map (algebraMap ℝ ℂ)).eval (p.2:ℂ)=0}
    have h₁ : Continuous (fun p : (Fin n → ℝ) × D => ((p.2:ℂ))^n+
        ∑ i : Fin n, (p.1 i:ℂ)*(p.2:ℂ)^i.val) := by fun_prop
    have hC : IsClosed C := by
      change IsClosed ({p : (Fin n → ℝ) × D | 1≤‖(p.2:ℂ)‖} ∩
        {p : (Fin n → ℝ) × D | ((monicPoly p.1).map (algebraMap ℝ ℂ)).eval (p.2:ℂ)=0})
      have hc' : Continuous (fun p : (Fin n→ℝ) × D => ‖(p.2:ℂ)‖) := by fun_prop
      exact (isClosed_le continuous_const hc').inter (by simpa only [monicPoly_eval] using
        (isClosed_eq h₁ (continuous_const (y:= (0:ℂ)))))
    have e : Prod.fst '' C = bad R := by
      ext x
      constructor
      · rintro ⟨⟨y,z⟩,hz,rfl⟩
        have hb := (Metric.mem_closedBall.mp z.property)
        exact ⟨z,by simpa only [dist_zero_right] using hb,hz⟩
      · rintro ⟨z,hz,ha,hf⟩
        exact ⟨⟨x,⟨z,by simpa [D,Metric.mem_closedBall,dist_zero_right] using hz⟩⟩,⟨ha,hf⟩,rfl⟩
    exact e ▸ (isClosedMap_fst_of_compactSpace C hC)
  have e : stabilityRegion n = (⋃ R : ℕ, bad R)ᶜ := by
    ext x
    change (∀ z : ℂ, 1≤‖z‖ → ((monicPoly x).map (algebraMap ℝ ℂ)).eval z≠0) ↔ _
    constructor
    · intro hs hx
      obtain ⟨R,hR⟩ := mem_iUnion.mp hx
      obtain ⟨z,_,hz,h⟩ := hR
      exact hs z hz h
    · intro hs z hz h
      obtain ⟨R,hR⟩ := exists_nat_ge ‖z‖
      exact hs (mem_iUnion.mpr ⟨R,z,hR,hz,h⟩)
  rw [e]
  exact (MeasurableSet.iUnion (fun R => (closed_bad R).measurableSet)).compl

end MO482736
end

section
open Polynomial Filter MeasureTheory Set
open scoped Topology ENNReal
noncomputable section
namespace MO482736

def extendCoeff {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i<n then x ⟨i,h⟩ else 0

def integerPisotEvent (d : ℕ) : Set (Fin (d+1) → ℤ) :=
  {z | IsPisotMonic (monicVector (d+1) (extendCoeff (fun i => (z i : ℝ))))}

noncomputable def densityAt (d M : ℕ) : ℝ≥0∞ :=
  Grid.integerCube (d+1) M (integerPisotEvent d)

open Classical in
theorem densityAt_count (d M : ℕ) :
    densityAt d M = (((Grid.box (d+1) M).filter (fun z => z ∈ integerPisotEvent d)).card : ℝ≥0∞)
      / (((2*M+1 : ℕ)^(d+1) : ℕ) : ℝ≥0∞) := by
  apply Grid.integerCube_event

def signedEvent (d : ℕ) : Set (Fin (d+1) → ℝ) :=
  {x | 2*x (Fin.last d)-1 < 0 ∧
    (fun i : Fin d => (2*x i.castSucc-1)/(2*x (Fin.last d)-1)) ∈ stabilityRegion d}

theorem measurable_signedEvent (d : ℕ) : MeasurableSet (signedEvent d) := by
  have hf : Measurable (fun x : Fin (d+1) → ℝ => 2*x (Fin.last d)-1) := by fun_prop
  have hg : Measurable (fun x : Fin (d+1) → ℝ => fun i : Fin d =>
      (2*x i.castSucc-1)/(2*x (Fin.last d)-1)) := by
    apply measurable_pi_lambda
    intro i
    fun_prop
  exact (measurableSet_lt hf (measurable_const (a:=(0:ℝ)))).inter (hg (stabilityRegion_measurable d))

private theorem scaled_eval (d : ℕ) (a : Fin (d+1) → ℝ) (hl : a (Fin.last d) ≠ 0) (z : ℂ) :
    (a (Fin.last d):ℂ)*(monicVector d (fun i => extendCoeff a i / a (Fin.last d))).eval z =
      ∑ i : Fin (d+1), (a i : ℂ)*z^i.val := by
  have hpoly : C (a (Fin.last d) : ℂ) * monicVector d (fun i => extendCoeff a i / a (Fin.last d)) =
      ofFn (d+1) (fun i => (a i:ℂ)) := by
    ext i
    rw [coeff_C_mul,monicVector_coeff]
    rcases lt_trichotomy i d with h | rfl | h
    · simp [h,extendCoeff,show i<d+1 by omega]
      field_simp [hl]
    · simp [Fin.last]
    · have hdi : d + 1 ≤ i := h
      simp [h.not_gt,Ne.symm h.ne,ofFn_coeff_eq_zero_of_ge _ hdi]
  have hh := congrArg (fun p : ℂ[X] => p.eval z) hpoly
  simpa [eval_mul,ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial] using hh

theorem signed_limit (d : ℕ) :
    Tendsto (densityAt d) atTop (𝓝 (Grid.cubeLaw (d+1) (signedEvent d))) := by
  classical
  apply Grid.grid_event_limit _ _ _ (measurable_signedEvent d)
    (fun _ => (Set.to_countable _).measurableSet)
  filter_upwards [Grid.ae_lead_ne_zero d, Grid.ae_no_circle d] with x hl hc
  let v : Fin (d+1) → ℝ := fun i => 2*x i-1
  let A := extendCoeff v
  let j (M : ℕ) := extendCoeff (fun i : Fin (d+1) => (Grid.roundCoeff M (x i) : ℝ))
  let a (M i : ℕ) := j M i / M
  let e (M : ℕ) := (M:ℝ)⁻¹
  have lead : A d = v (Fin.last d) := by simp [A,extendCoeff,Fin.last]
  have hn : A d ≠ 0 := lead ▸ hl
  have cv (i : ℕ) : Tendsto (fun M => a M i) atTop (𝓝 (A i)) := by
    by_cases h : i<d+1
    · simpa only [a,j,A,v,extendCoeff,dif_pos h] using Grid.normalized_tendsto (x ⟨i,h⟩)
    · simp only [a,j,A,v,extendCoeff,dif_neg h,zero_div]
      exact tendsto_const_nhds
  have circ (z : ℂ) (hz : ‖z‖=1) : (monicVector d (fun i => A i/A d)).eval z ≠ 0 := by
    intro h
    apply hc z hz
    change (∑ i : Fin (d+1), (v i : ℂ)*z^i.val) = 0
    rw [← scaled_eval d v hl,← lead]
    change (A d : ℂ) * (monicVector d (fun i => A i/A d)).eval z = 0
    simp [h]
  have he : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have pos : ∀ᶠ M in atTop, 0 < e M := by
    filter_upwards [eventually_ge_atTop 1] with M h
    dsimp [e]
    positivity
  have pp := eventual_pisot_iff cv he pos hn circ
  have body : (monicPoly (fun i : Fin d => v i.castSucc/v (Fin.last d))).map (algebraMap ℝ ℂ) =
      monicVector d (fun i => A i/A d) := by
    rw [monicPoly_map,monicVector,lead]
    congr 2
    funext i
    simp [A,extendCoeff,show i.val<d+1 by omega]
    rfl
  filter_upwards [pp,eventually_ge_atTop 1] with M hp hM
  have hne : (M:ℝ) ≠ 0 := by positivity
  have eq : (fun i => a M i/e M) = j M := by funext i; simp [a,e,hne]
  rw [eq] at hp
  change IsPisotMonic (monicVector (d+1) (j M)) ↔ v (Fin.last d)<0 ∧
    InDisk ((monicPoly (fun i : Fin d => v i.castSucc / v (Fin.last d))).map (algebraMap ℝ ℂ))
  rw [body,←lead]
  exact hp

end MO482736
end
end

section
open MeasureTheory Set
open scoped ENNReal Pointwise
namespace MO482736

/-- A positive leading coefficient in (0,1] and lower coefficients in the unit box,
such that division by the leading coefficient puts the lower vector in E. -/
def signedCoefficientBox {d : ℕ} (E : Set (Fin d → ℝ)) : Set (ℝ × (Fin d → ℝ)) :=
  {p | p.1 ∈ Ioc 0 1 ∧ ‖p.2‖ ≤ 1 ∧ p.1⁻¹ • p.2 ∈ E}

theorem signedCoefficientBox_volume_le {d : ℕ} {E : Set (Fin d → ℝ)}
    (hE : MeasurableSet E) :
    ((volume : Measure ℝ).prod volume) (signedCoefficientBox E) ≤
      ENNReal.ofReal (1/((d:ℝ)+1)) * volume E := by
  have hm : MeasurableSet (signedCoefficientBox E) :=
    (measurable_fst measurableSet_Ioc).inter
      ((measurableSet_le measurable_snd.norm measurable_const).inter
        ((measurable_fst.inv.smul measurable_snd) hE))
  rw [Measure.prod_apply hm]
  let f := fun t : ℝ => ENNReal.ofReal (t^d) * volume E
  calc
    _ ≤ ∫⁻ t, (Ioc (0:ℝ) 1).indicator f t := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ Ioc (0:ℝ) 1
      · rw [indicator_of_mem ht]
        calc
          _ ≤ volume (t • E) := by
            apply measure_mono
            intro v hv
            have he : t⁻¹ • v ∈ E := hv.2.2
            exact ⟨t⁻¹ • v, he, smul_inv_smul₀ ht.1.ne' v⟩
          _ = f t := by simp [f, Measure.addHaar_smul_of_nonneg volume ht.1.le E]
      · rw [indicator_of_notMem ht]
        have hx : ¬(0 < t ∧ t ≤ 1) := ht
        simp [signedCoefficientBox, hx]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioc]
      dsimp only [f]
      rw [lintegral_mul_const _ (by fun_prop)]
      congr 1
      have hi : IntegrableOn (fun t : ℝ => t^d) (Ioc 0 1) :=
        (continuous_id.pow d).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun t => t^d) :=
        (ae_restrict_mem measurableSet_Ioc).mono fun t ht => pow_nonneg ht.1.le _
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le zero_le_one]
      simp [integral_pow]

end MO482736
end

section
open MeasureTheory Set
open scoped ENNReal Pointwise
namespace MO482736

private noncomputable def cutoff {d : ℕ} (b : Fin d → ℝ) : ℝ := 1 / max 1 ‖b‖

private theorem cutoff_iff {d : ℕ} (b : Fin d → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    t ≤ cutoff b ↔ t ≤ 1 ∧ t * ‖b‖ ≤ 1 := by
  have hpos : 0 < max 1 ‖b‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [cutoff, le_div_iff₀ hpos, mul_max_of_nonneg _ _ ht, mul_one, max_le_iff]

/-- Exact integration over the leading coefficient in the uniform real coefficient box. -/
theorem signedCoefficientBox_volume {d : ℕ} {E : Set (Fin d → ℝ)} (hE : MeasurableSet E) :
    ((volume : Measure ℝ).prod volume) (signedCoefficientBox E) =
      ∫⁻ b in E, ENNReal.ofReal ((1/max 1 ‖b‖)^(d+1)/((d:ℝ)+1)) := by
  classical
  let gate (t : ℝ) (b : Fin d → ℝ) : ℝ≥0∞ :=
    (Ioc 0 (cutoff b)).indicator (fun t => ENNReal.ofReal (t^d)) t
  have hgate : Measurable (Function.uncurry gate) := by
    simp only [gate, indicator]
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (by unfold cutoff; fun_prop))
    · fun_prop
    · exact measurable_const
  have hm : MeasurableSet (signedCoefficientBox E) :=
    (measurable_fst measurableSet_Ioc).inter ((measurableSet_le measurable_snd.norm
      measurable_const).inter ((measurable_fst.inv.smul measurable_snd) hE))
  rw [Measure.prod_apply hm]
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ b in E, gate t b := by
      apply lintegral_congr
      intro t
      by_cases hp : 0 < t
      · let S : Set (Fin d → ℝ) := {b | t ≤ cutoff b}
        have hS : MeasurableSet S := measurableSet_le measurable_const (by unfold cutoff; fun_prop)
        have heq : (Prod.mk t) ⁻¹' signedCoefficientBox E = t • (S ∩ E) := by
          ext v
          constructor
          · intro hv
            have hs : t ≤ cutoff (t⁻¹ • v) := (cutoff_iff _ _ hp.le).mpr
              ⟨hv.1.2, by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hp,
                abs_inv, mul_inv_cancel_left₀ hp.ne', mul_assoc] using hv.2.1⟩
            exact ⟨t⁻¹ • v, ⟨hs, hv.2.2⟩, smul_inv_smul₀ hp.ne' v⟩
          · rintro ⟨b, ⟨hb, hbe⟩, rfl⟩
            obtain ⟨ht, hr⟩ := (cutoff_iff b t hp.le).mp hb
            exact ⟨⟨hp, ht⟩, by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hp] using hr,
              by simpa [hp.ne'] using hbe⟩
        rw [heq, Measure.addHaar_smul_of_nonneg volume hp.le]
        have eqf : gate t = S.indicator (fun _ => ENNReal.ofReal (t^d)) := by
          funext b
          simp only [gate, S, indicator, mem_ofPred_eq, mem_Ioc, hp, true_and]
        rw [eqf, lintegral_indicator_const hS, Measure.restrict_apply hS]
        simp
      · have he : (Prod.mk t) ⁻¹' signedCoefficientBox E = ∅ := by
          ext v
          simp [signedCoefficientBox, hp]
        simp [he, gate, indicator, hp]
    _ = ∫⁻ b in E, ∫⁻ t : ℝ, gate t b :=
      lintegral_lintegral_swap hgate.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro b
      dsimp only [gate]
      rw [lintegral_indicator measurableSet_Ioc]
      have hb : 0 ≤ cutoff b := by unfold cutoff; positivity
      have hi : IntegrableOn (fun t : ℝ => t^d) (Ioc 0 (cutoff b)) :=
        (continuous_id.pow d).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 (cutoff b))] (fun t => t^d) :=
        (ae_restrict_mem measurableSet_Ioc).mono fun t ht => pow_nonneg ht.1.le _
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le hb]
      simp [integral_pow, cutoff]

end MO482736
end

section
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace MO482736

def centeredFlip {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i => 1-2*x i

def negativeLeading {d : ℕ} (E : Set (Fin d → ℝ)) : Set (Fin (d+1) → ℝ) :=
  {x | 0 < centeredFlip x (Fin.last d) ∧
    (centeredFlip x (Fin.last d))⁻¹ • (fun i => centeredFlip x i.castSucc) ∈ E}

theorem negativeLeading_measurable {d : ℕ} {E : Set (Fin d → ℝ)} (hE : MeasurableSet E) :
    MeasurableSet (negativeLeading E) := by
  have ht : Measurable (fun x : Fin (d+1) → ℝ => centeredFlip x (Fin.last d)) := by
    unfold centeredFlip; fun_prop
  have hv : Measurable (fun x : Fin (d+1) → ℝ => fun i : Fin d => centeredFlip x i.castSucc) := by
    apply measurable_pi_lambda
    intro i
    unfold centeredFlip; fun_prop
  exact (measurableSet_lt (measurable_const (a:=(0:ℝ))) ht).inter ((ht.inv.smul hv) hE)

private theorem cubeLaw_closed (n : ℕ) :
    Grid.cubeLaw n = volume.restrict (Icc (0 : Fin n → ℝ) 1) := by
  unfold Grid.cubeLaw Grid.unitLaw
  rw [← Measure.restrict_pi_pi]
  exact Measure.restrict_congr_set Measure.univ_pi_Ico_ae_eq_Icc

theorem negativeLeading_volume {d : ℕ} {E : Set (Fin d → ℝ)} (hE : MeasurableSet E) :
    Grid.cubeLaw (d+1) (negativeLeading E) =
      ENNReal.ofReal ((2:ℝ)^(d+1))⁻¹ * ((volume : Measure ℝ).prod volume) (signedCoefficientBox E) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) (Fin.last d)
  let B := e ⁻¹' signedCoefficientBox E
  have hbox : MeasurableSet (signedCoefficientBox E) := by
    exact (measurable_fst measurableSet_Ioc).inter
      ((measurableSet_le measurable_snd.norm measurable_const).inter
        ((measurable_fst.inv.smul measurable_snd) hE))
  have split : ∀ x : Fin (d+1) → ℝ, e x = (x (Fin.last d), fun i => x i.castSucc) := by
    intro x
    ext i <;> simp [e,MeasurableEquiv.piFinSuccAbove,Fin.init]
  have cut : negativeLeading E ∩ Icc (0 : Fin (d+1) → ℝ) 1 =
      centeredFlip ⁻¹' B := by
    ext x
    simp only [B,Set.mem_preimage,split,signedCoefficientBox,negativeLeading,Set.mem_ofPred_eq,
      Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hlead,hE'⟩,h0,h1⟩
      refine ⟨⟨hlead,?_⟩,?_,hE'⟩
      · have := h0 (Fin.last d)
        change 1-2*x _ ≤ 1
        change 0 ≤ x _ at this
        linarith
      · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro i
        have lo : 0 ≤ x (Fin.castSucc i) := h0 _
        have hi : x (Fin.castSucc i) ≤ 1 := h1 _
        change |1-2*x _| ≤ 1
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rintro ⟨⟨hl,hu⟩,hn,hE'⟩
      have hcoords := (pi_norm_le_iff_of_nonneg zero_le_one).mp hn
      change 0 < 1-2*x _ at hl
      change 1-2*x _ ≤ 1 at hu
      refine ⟨⟨hl,hE'⟩,?_,?_⟩
      all_goals
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · dsimp
          linarith
        · have hc : |1-2*x j.castSucc| ≤ 1 := hcoords j
          obtain ⟨a,b⟩ := abs_le.mp hc
          dsimp
          linarith
  rw [cubeLaw_closed,Measure.restrict_apply (negativeLeading_measurable hE),cut]
  have affine : centeredFlip ⁻¹' B =
      (fun x : Fin (d+1) → ℝ => (-2:ℝ) • x) ⁻¹' ((fun x => (1 : Fin (d+1) → ℝ)+x) ⁻¹' B) := by
    ext x
    have hh : centeredFlip x = (1 : Fin (d+1) → ℝ) + (-2:ℝ) • x := by
      funext i
      change 1-2*x i = 1+(-2)*x i
      ring
    simp [hh]
  rw [affine,Measure.addHaar_preimage_smul volume (by norm_num : (-2:ℝ) ≠ 0),
    measure_preimage_add]
  have hv := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) (Fin.last d)).measure_preimage hbox.nullMeasurableSet
  have hb : volume B = ((volume : Measure ℝ).prod volume) (signedCoefficientBox E) := hv
  rw [hb]
  simp [abs_inv,abs_pow]

end MO482736
end
end

section
open Finset MeasureTheory
open scoped Interval
namespace MO482736

noncomputable def schurMoment (h : ℕ) : ℝ := ∫ u in (-1:ℝ)..1, (1-u^2)^h

theorem schurMoment_zero : schurMoment 0 = 2 := by norm_num [schurMoment]

theorem schurMoment_succ (h : ℕ) :
    (2*(h:ℝ)+3)*schurMoment (h+1) = (2*(h:ℝ)+2)*schurMoment h := by
  let u := fun x : ℝ => 1-x^2
  have hu : Continuous u := by dsimp [u]; fun_prop
  have der (x : ℝ) : HasDerivAt (fun t => t * (u t)^(h+1))
      ((2*(h:ℝ)+3)*(u x)^(h+1) - (2*(h:ℝ)+2)*(u x)^h) x := by
    have du : HasDerivAt u (-(2*x)) x := by
      dsimp [u]
      have hd := (hasDerivAt_const x (1:ℝ)).fun_sub ((hasDerivAt_id x).fun_pow 2)
      simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, zero_sub] using hd
    have hd := (hasDerivAt_id x).fun_mul (du.fun_pow (h+1))
    convert! hd using 1
    simp only [u, id_eq, Nat.add_one_sub_one, one_mul, Nat.cast_succ, pow_succ _ h]
    ring
  have hi (r : ℕ) : IntervalIntegrable (fun x => (u x)^r) volume (-1) 1 :=
    (hu.pow r).intervalIntegrable ..
  have ider : IntervalIntegrable (fun x => (2*(h:ℝ)+3)*(u x)^(h+1) - (2*(h:ℝ)+2)*(u x)^h)
      volume (-1) 1 := ((hi _).const_mul _).sub ((hi _).const_mul _)
  have idiff := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t) ider
  rw [intervalIntegral.integral_sub ((hi _).const_mul _) ((hi _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at idiff
  change _ = _ at idiff
  simp [u] at idiff
  unfold schurMoment
  linarith

noncomputable def schurVolumeProduct (d : ℕ) : ℝ :=
  ∏ i ∈ range d, schurMoment (i/2)

theorem schurVolumeProduct_nine :
    schurVolumeProduct 9 / ((2:ℝ)^10*10) = 2097152/3906984375 := by
  have h0 := schurMoment_zero
  have h1 := schurMoment_succ 0
  have h2 := schurMoment_succ 1
  have h3 := schurMoment_succ 2
  have h4 := schurMoment_succ 3
  norm_num at h1 h2 h3 h4
  have v1 : schurMoment 1 = 4/3 := by linarith
  have v2 : schurMoment 2 = 16/15 := by linarith
  have v3 : schurMoment 3 = 32/35 := by linarith
  have v4 : schurMoment 4 = 256/315 := by linarith
  norm_num [schurVolumeProduct, prod_range_succ, h0, v1, v2, v3, v4]

theorem schurVolumeProduct_nine_lt :
    schurVolumeProduct 9 / ((2:ℝ)^10*10) < 537/1000000 := by
  rw [schurVolumeProduct_nine]
  norm_num

end MO482736
end

section
open MeasureTheory Set
open scoped ENNReal
namespace MO482736

private def stageWeight (n : ℕ) (t : ℝ) : ℝ :=
  (1-t^2)^(n/2)*(1+t)^(n%2)

private lemma stageWeight_nonneg (n : ℕ) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    0 ≤ stageWeight n t := by
  have h : 0 ≤ (1-t)*(1+t) := mul_nonneg (by linarith [ht.2]) (by linarith [ht.1])
  exact mul_nonneg (pow_nonneg (by nlinarith) _) (pow_nonneg (by linarith [ht.1]) _)

theorem integral_stageWeight (n : ℕ) :
    (∫ t in (-1:ℝ)..1, stageWeight n t) = schurMoment (n/2) := by
  let f := fun t : ℝ => (1-t^2)^(n/2)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hfun (t : ℝ) : -t*f (-t) = -(t*f t) := by simp [f]
  have hz := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := (1:ℝ)) (fun t => t * f t)
  simp only [neg_neg, hfun, intervalIntegral.integral_neg] at hz
  have hz0 : (∫ t in (-1:ℝ)..1, t * f t) = 0 := by linarith
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · simp [stageWeight, h, schurMoment]
  · have eq (t : ℝ) : stageWeight n t = f t + t*f t := by
      simp only [stageWeight, h, pow_one, f]
      ring
    simp_rw [eq]
    have hc' : Continuous (fun t : ℝ => t * f t) := continuous_id.mul hc
    rw [intervalIntegral.integral_add (hc.intervalIntegrable ..)
      (hc'.intervalIntegrable ..), hz0, add_zero]
    rfl

/-- Recurrence for a measurable region whose first-coordinate slices are linear
images with the Schur determinant. -/
theorem volume_schur_stage {n : ℕ} (E : Set (Fin n → ℝ)) (S : Set (Fin (n+1) → ℝ))
    (hS : MeasurableSet S) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hdet : ∀ t, (A t).det = (1-t^2)^(n/2)*(1+t)^(n%2))
    (hsl : ∀ t, {v | Fin.cons t v ∈ S} =
      if |t| < 1 then (A t).mulVec '' E else ∅) :
    volume S = ENNReal.ofReal (schurMoment (n/2)) * volume E := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  rw [← he.measure_preimage hS.nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) (e.symm ⁻¹' S) = _
  rw [Measure.prod_apply (e.symm.measurable hS)]
  have hc : Continuous (stageWeight n) := by unfold stageWeight; fun_prop
  calc
    _ = ∫⁻ t in Ioo (-1:ℝ) 1, ENNReal.ofReal (stageWeight n t) * volume E := by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro t
      have heq : (Prod.mk t) ⁻¹' (e.symm ⁻¹' S) = {v | Fin.cons t v ∈ S} := by
        ext v
        change e.symm (t,v) ∈ S ↔ _
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.consEquiv]
      rw [heq, hsl]
      by_cases ht : |t| < 1
      · have hm : t ∈ Ioo (-1:ℝ) 1 := abs_lt.mp ht
        rw [if_pos ht, indicator_of_mem hm]
        change volume ((A t).toLin' '' E) = _
        rw [Measure.addHaar_image_linearMap volume, LinearMap.det_toLin', hdet]
        change ENNReal.ofReal |stageWeight n t| * _ = _
        rw [abs_of_nonneg (stageWeight_nonneg n ⟨hm.1.le, hm.2.le⟩)]
      · have hm : t ∉ Ioo (-1:ℝ) 1 := fun h => ht (abs_lt.mpr h)
        rw [if_neg ht, indicator_of_notMem hm, measure_empty]
    _ = _ := by
      rw [lintegral_mul_const _ (by fun_prop)]
      congr 1
      have hi : IntegrableOn (stageWeight n) (Ioo (-1:ℝ) 1) :=
        hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hn : 0 ≤ᵐ[volume.restrict (Ioo (-1:ℝ) 1)] stageWeight n :=
        (ae_restrict_mem measurableSet_Ioo).mono fun t ht => stageWeight_nonneg n ⟨ht.1.le,ht.2.le⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, restrict_Ioo_eq_restrict_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1), integral_stageWeight]

end MO482736
end

section
open Finset
namespace MO482736

theorem schurMoment_square_le (h : ℕ) : ((h:ℝ)+1) * schurMoment h ^ 2 ≤ 4 := by
  induction h with
  | zero => norm_num [schurMoment_zero]
  | succ h ih =>
    have hr := schurMoment_succ h
    have hs := congrArg (fun x : ℝ => x^2) hr
    have hnn : 0 ≤ (h:ℝ) := by positivity
    have hratio : (2*(h:ℝ)+2)^2*((h:ℝ)+2) ≤ (2*(h:ℝ)+3)^2*((h:ℝ)+1) := by
      nlinarith
    have hcomp := mul_le_mul_of_nonneg_right hratio (sq_nonneg (schurMoment h))
    have hprev := mul_le_mul_of_nonneg_left ih (sq_nonneg (2*(h:ℝ)+3))
    have hp : 0 < (2*(h:ℝ)+3)^2 := by positivity
    apply (le_of_mul_le_mul_left (a := (2*(h:ℝ)+3)^2) · hp)
    push_cast
    nlinarith only [hcomp,hprev,congrArg (fun x : ℝ => x*((h:ℝ)+2)) hs]

theorem schurVolumeProduct_square_le (d : ℕ) :
    (d.factorial:ℝ) * schurVolumeProduct d ^ 2 ≤ 8^d := by
  induction d with
  | zero => simp [schurVolumeProduct]
  | succ d ih =>
    have hslot : (d:ℝ)+1 ≤ 2*((d/2:ℕ):ℝ)+2 := by
      exact_mod_cast (show d+1 ≤ 2*(d/2)+2 by omega)
    have hw := mul_le_mul_of_nonneg_right hslot (sq_nonneg (schurMoment (d/2)))
    have hval : ((d:ℝ)+1)*schurMoment (d/2)^2 ≤ 8 := by linarith [schurMoment_square_le (d/2)]
    have hh := mul_le_mul ih hval (by positivity) (by positivity)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ 8]
    change _ * (∏ i ∈ range (d+1), schurMoment (i/2))^2 ≤ _
    rw [prod_range_succ]
    change _ * (schurVolumeProduct d * schurMoment (d/2))^2 ≤ _
    linear_combination hh

end MO482736
end

section
open Finset Set MeasureTheory
open scoped ENNReal
namespace MO482736

theorem schurMoment_nonneg (h : ℕ) : 0 ≤ schurMoment h := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  have h₁ : 0 ≤ 1+t := by linarith [ht.1]
  have h₂ : 0 ≤ 1-t := by linarith [ht.2]
  exact pow_nonneg (by nlinarith [mul_nonneg h₁ h₂]) _

theorem schurVolumeProduct_nonneg (d : ℕ) : 0 ≤ schurVolumeProduct d :=
  prod_nonneg (fun _ _ => schurMoment_nonneg _)

/-- The true Lebesgue volume of the real monic Schur stability region. -/
theorem volume_stabilityRegion (d : ℕ) :
    volume (stabilityRegion d) = ENNReal.ofReal (schurVolumeProduct d) := by
  induction d with
  | zero =>
    have he : stabilityRegion 0 = univ := by
      ext x
      simp [stabilityRegion, monicPoly, InDisk]
    simp [he, schurVolumeProduct, MeasureTheory.volume_pi]
  | succ d ih =>
    rw [volume_schur_stage (stabilityRegion d) (stabilityRegion (d+1))
      (stabilityRegion_measurable _) (schurMatrix d) (det_schurMatrix d) (stabilityRegion_slice d), ih]
    rw [← ENNReal.ofReal_mul (schurMoment_nonneg _)]
    congr 1
    simp [schurVolumeProduct, prod_range_succ, mul_comm]

/-- The positively oriented stable half of the continuous coefficient cube,
normalized by the volume of the full box. -/
noncomputable def signedSchurMass (d : ℕ) : ℝ :=
  (((volume : Measure ℝ).prod volume) (signedCoefficientBox (stabilityRegion d))).toReal / 2^(d+1)

theorem signedSchurMass_le (d : ℕ) :
    signedSchurMass d ≤ schurVolumeProduct d / (2^(d+1)*((d:ℝ)+1)) := by
  have h := signedCoefficientBox_volume_le (stabilityRegion_measurable d)
  rw [volume_stabilityRegion] at h
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (schurVolumeProduct_nonneg d)] at hreal
  unfold signedSchurMass
  calc
    _ ≤ ((1/((d:ℝ)+1))*schurVolumeProduct d)/2^(d+1) :=
      div_le_div_of_nonneg_right hreal (by positivity)
    _ = _ := by
      have hn : (d:ℝ)+1 ≠ 0 := by positivity
      field_simp

theorem signedSchurMass_nine : signedSchurMass 9 ≤ 2097152/3906984375 := by
  rw [← schurVolumeProduct_nine]
  convert signedSchurMass_le 9 using 1
  norm_num

end MO482736
end

section
open Filter Set MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace MO482736

theorem signedEvent_negativeLeading (d : ℕ) :
    signedEvent d = negativeLeading (stabilityRegion d) := by
  ext x
  have val (i : Fin (d+1)) : centeredFlip x i = -(2*x i-1) := by
    unfold centeredFlip
    ring
  have rr : (centeredFlip x (Fin.last d))⁻¹ • (fun i : Fin d => centeredFlip x i.castSucc) =
      fun i : Fin d => (2*x i.castSucc-1)/(2*x (Fin.last d)-1) := by
    funext i
    change (centeredFlip x (Fin.last d))⁻¹ * centeredFlip x i.castSucc = _
    simp only [val,inv_neg,neg_mul_neg,div_eq_mul_inv,mul_comm]
  change (_ < 0 ∧ _ ∈ _) ↔ 0 < centeredFlip x (Fin.last d) ∧ _ ∈ _
  rw [rr,val,neg_pos]

theorem probability_signedBox (d : ℕ) :
    Grid.cubeLaw (d+1) (signedEvent d) = ENNReal.ofReal ((2:ℝ)^(d+1))⁻¹ *
      ((volume : Measure ℝ).prod volume) (signedCoefficientBox (stabilityRegion d)) := by
  rw [signedEvent_negativeLeading,negativeLeading_volume (stabilityRegion_measurable _)]

/-- The finite uniform integer-coefficient Pisot probability converges to the weighted
Lebesgue integral over true Schur-stable monic coefficients, in every positive degree. -/
theorem pisot_density_integral (d : ℕ) :
    Tendsto (densityAt d) atTop (𝓝 (ENNReal.ofReal ((2:ℝ)^(d+1))⁻¹ *
      (∫⁻ b in stabilityRegion d, ENNReal.ofReal ((1/max 1 ‖b‖)^(d+1)/((d:ℝ)+1))))) := by
  simpa only [probability_signedBox,signedCoefficientBox_volume (stabilityRegion_measurable _)]
    using signed_limit d

theorem pisot_density_real (d : ℕ) :
    Tendsto (fun M => (densityAt d M).toReal) atTop (𝓝 (signedSchurMass d)) := by
  have hn : Grid.cubeLaw (d+1) (signedEvent d) ≠ ⊤ := measure_ne_top _ _
  have h := (ENNReal.continuousAt_toReal hn).tendsto.comp (signed_limit d)
  convert h using 1
  congr 1
  rw [probability_signedBox,ENNReal.toReal_mul]
  simp [signedSchurMass,div_eq_mul_inv,mul_comm]

/-- The original degree ten density has a rigorous numerical upper bound. -/
theorem pisot_degree_ten :
    ∃ D : ℝ, Tendsto (fun M => (densityAt 9 M).toReal) atTop (𝓝 D) ∧
      D ≤ 2097152/3906984375 := ⟨_,pisot_density_real 9,signedSchurMass_nine⟩

end MO482736
end
end

section
open Polynomial
namespace MO482736

theorem monicPoly_map_eq_monicVector {d : ℕ} (a : ℕ → ℝ) :
    (monicPoly (fun i : Fin d => a i.val)).map (algebraMap ℝ ℂ) = monicVector d a :=
  monicPoly_map _

theorem mem_stabilityRegion_iff_monicVector {d : ℕ} (a : ℕ → ℝ) :
    (fun i : Fin d => a i.val) ∈ stabilityRegion d ↔ InDisk (monicVector d a) := by
  change InDisk ((monicPoly _).map _) ↔ _
  rw [monicPoly_map_eq_monicVector]

end MO482736
end

section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace MO482736.Grid

private theorem unit_reflection : MeasurePreserving (fun x : ℝ => 1-x) unitLaw unitLaw := by
  have h := (volume.measurePreserving_sub_left (1:ℝ)).restrict_preimage
    (measurableSet_Ico (a:=(0:ℝ)) (b:=1))
  have hs : (fun x : ℝ => 1-x) ⁻¹' Ico 0 1 = Ioc 0 1 := by
    ext x
    change 0 ≤ 1-x ∧ 1-x < 1 ↔ 0 < x ∧ x ≤ 1
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  change MeasurePreserving (fun x : ℝ => 1-x)
    (volume.restrict ((fun x : ℝ => 1-x) ⁻¹' Ico 0 1)) unitLaw at h
  rw [hs, ← Measure.restrict_congr_set (μ:=volume) Ico_ae_eq_Ioc] at h
  exact h

theorem cube_reflection (n : ℕ) :
    MeasurePreserving (fun (x : Fin n → ℝ) i => 1-x i) (cubeLaw n) (cubeLaw n) :=
  measurePreserving_pi (fun _ => unitLaw) (fun _ => unitLaw) (fun _ => unit_reflection)

theorem negative_half (d : ℕ) (A : Set (Fin (d+1) → ℝ)) (hA : MeasurableSet A)
    (hsymm : ∀ x, (fun i => 1-x i) ∈ A ↔ x ∈ A) :
    2 * cubeLaw (d+1) {x ∈ A | 2*x (Fin.last d)-1 < 0} = cubeLaw (d+1) A := by
  let N := {x ∈ A | 2*x (Fin.last d)-1 < 0}
  let P := {x ∈ A | 0 < 2*x (Fin.last d)-1}
  have hc : Continuous (fun x : Fin (d+1) → ℝ => 2*x (Fin.last d)-1) := by fun_prop
  have hn : MeasurableSet N := hA.inter (isOpen_lt hc continuous_const).measurableSet
  have hp : MeasurableSet P := hA.inter (isOpen_lt continuous_const hc).measurableSet
  have he : (fun (x : Fin (d+1) → ℝ) i => 1-x i) ⁻¹' N = P := by
    ext x
    change ((fun i => 1-x i) ∈ A ∧ 2*(1-x (Fin.last d))-1 < 0) ↔ _
    rw [hsymm]
    change (_ ∧ _) ↔ _ ∧ _
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
  have heq : cubeLaw (d+1) P = cubeLaw (d+1) N := by
    rw [← he]
    exact (cube_reflection _).measure_preimage hn.nullMeasurableSet
  have hd : Disjoint N P := by
    apply Set.disjoint_left.mpr
    exact fun x hn hp => hn.2.not_gt hp.2
  have hcover : (N ∪ P : Set (Fin (d+1) → ℝ)) =ᵐ[cubeLaw (d+1)] A := by
    filter_upwards [ae_lead_ne_zero d] with x hx
    apply propext
    change ((x ∈ A ∧ 2*x (Fin.last d)-1 < 0) ∨ (x ∈ A ∧ 0 < 2*x (Fin.last d)-1)) ↔ x ∈ A
    rcases lt_or_gt_of_ne hx with h|h <;> simp [h,h.asymm]
  calc _ = cubeLaw (d+1) N + cubeLaw (d+1) P := by rw [heq,two_mul]
       _ = cubeLaw (d+1) (N ∪ P) := (measure_union hd hp).symm
       _ = _ := measure_congr hcover

end MO482736.Grid
end
end

section
open Set MeasureTheory Polynomial
open scoped ENNReal
namespace MO482736

/-- The continuous degree-d random draw, normalized by its nonzero leading coefficient. -/
def stableDraw (d : ℕ) : Set (Fin (d+1) → ℝ) :=
  {x | 2*x (Fin.last d)-1 ≠ 0 ∧
    (fun i : Fin d => (2*x i.castSucc-1)/(2*x (Fin.last d)-1)) ∈ stabilityRegion d}

theorem stableDraw_measurable (d : ℕ) : MeasurableSet (stableDraw d) := by
  have h₁ : Measurable (fun x : Fin (d+1) → ℝ => 2*x (Fin.last d)-1) := by fun_prop
  have h₂ : Measurable (fun x : Fin (d+1) → ℝ => fun i : Fin d =>
      (2*x i.castSucc-1)/(2*x (Fin.last d)-1)) := by
    apply measurable_pi_lambda
    intro i
    fun_prop
  exact (h₁ (measurableSet_singleton (0:ℝ)).compl).inter (h₂ (stabilityRegion_measurable d))

theorem twice_signedEvent (d : ℕ) :
    2*Grid.cubeLaw (d+1) (signedEvent d) = Grid.cubeLaw (d+1) (stableDraw d) := by
  have hs (x : Fin (d+1) → ℝ) : (fun i => 1-x i) ∈ stableDraw d ↔ x ∈ stableDraw d := by
    have h (i : Fin (d+1)) : 2*(1-x i)-1 = -(2*x i-1) := by ring
    simp only [stableDraw,Set.mem_ofPred_eq,h,neg_ne_zero,neg_div_neg_eq]
  have he : signedEvent d = {x ∈ stableDraw d | 2*x (Fin.last d)-1 < 0} := by
    ext x
    change (_ ∧ _) ↔ (_ ≠ 0 ∧ _) ∧ _ < 0
    exact ⟨fun h => ⟨⟨h.1.ne,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [he]
  exact Grid.negative_half d _ (stableDraw_measurable d) hs

theorem stableDraw_iff_raw {d : ℕ} (x : Fin (d+1) → ℝ) :
    x ∈ stableDraw d ↔ 2*x (Fin.last d)-1 ≠ 0 ∧
      InDisk (Polynomial.ofFn (d+1) (fun i : Fin (d+1) => ((2*x i-1 : ℝ) : ℂ))) := by
  apply and_congr_right
  intro h
  let a (i : Fin (d+1)) := 2*x i-1
  have hn : (a (Fin.last d) : ℂ) ≠ 0 := by exact_mod_cast h
  have he (z : ℂ) : (a (Fin.last d) : ℂ) *
      ((monicPoly (fun i : Fin d => a i.castSucc / a (Fin.last d))).map (algebraMap ℝ ℂ)).eval z =
      (Polynomial.ofFn (d+1) (fun i => (a i : ℂ))).eval z := by
    rw [monicPoly_eval,ofFn_eq_sum_monomial,eval_finsetSum,Fin.sum_univ_castSucc]
    simp only [eval_monomial,Fin.val_castSucc,Fin.val_last, mul_add,Finset.mul_sum,Complex.ofReal_div]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  change (∀ z : ℂ, 1≤‖z‖ → _) ↔ ∀ z : ℂ, 1≤‖z‖ → _
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  rw [← he z]
  constructor
  · intro hz
    exact mul_ne_zero hn hz
  · intro hw hz
    exact hw (mul_eq_zero_of_right _ hz)

theorem twice_signedEvent_raw (d : ℕ) :
    2*Grid.cubeLaw (d+1) (signedEvent d) =
      Grid.cubeLaw (d+1) {x | InDisk (Polynomial.ofFn (d+1)
        (fun i : Fin (d+1) => ((2*x i-1 : ℝ) : ℂ)))} := by
  rw [twice_signedEvent]
  apply measure_congr
  filter_upwards [Grid.ae_lead_ne_zero d] with x hx
  exact propext ((stableDraw_iff_raw x).trans (and_iff_right hx))

end MO482736
end

section
open Set MeasureTheory
open scoped ENNReal
namespace MO482736

theorem signedSchurMass_core_lower {d : ℕ} (T : Set (Fin d → ℝ))
    (hsub : T ⊆ stabilityRegion d) (hT : MeasurableSet T) (hnorm : ∀ x ∈ T, ‖x‖ ≤ 1) :
    (volume T).toReal / (((d:ℝ)+1)*2^(d+1)) ≤ signedSchurMass d := by
  let E := stabilityRegion d
  let w := fun x : Fin d → ℝ => ENNReal.ofReal ((1/max 1 ‖x‖)^(d+1)/((d:ℝ)+1))
  have hI : (∫⁻ x in T, w x) = ENNReal.ofReal (1/((d:ℝ)+1)) * volume T := by
    calc
      _ = ∫⁻ _x in T, ENNReal.ofReal (1/((d:ℝ)+1)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hT] with x hx
        simp [w, max_eq_left (hnorm x hx)]
      _ = _ := by simp
  have hmono : (∫⁻ x in T, w x) ≤ ∫⁻ x in E, w x :=
    lintegral_mono_set hsub
  rw [hI, ← signedCoefficientBox_volume (stabilityRegion_measurable d)] at hmono
  have hfin : ((volume : Measure ℝ).prod volume)
      (signedCoefficientBox (stabilityRegion d)) ≠ ⊤ := by
    have h := signedCoefficientBox_volume_le (stabilityRegion_measurable d)
    rw [volume_stabilityRegion] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
  have h := ENNReal.toReal_mono hfin hmono
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  unfold signedSchurMass
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [div_eq_mul_inv, mul_comm] using h

theorem signedSchurMass_nonneg (d : ℕ) : 0 ≤ signedSchurMass d := by
  unfold signedSchurMass
  positivity

theorem signedSchurMass_factorial_bound (d : ℕ) :
    (d.factorial:ℝ)*(signedSchurMass d*(2^(d+1)*((d:ℝ)+1)))^2 ≤ 8^d := by
  have hpos : 0 < (2:ℝ)^(d+1)*((d:ℝ)+1) := by positivity
  have h := (le_div_iff₀ hpos).mp (signedSchurMass_le d)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (signedSchurMass_nonneg d) hpos.le) h 2) (by positivity)).trans
    (schurVolumeProduct_square_le d)

end MO482736
end

section
namespace MO482736

noncomputable def energyDelta (d : ℕ) : ℝ := (2 * Real.sqrt ((d:ℝ)+1))⁻¹

theorem energyDelta_pos (d : ℕ) : 0 < energyDelta d := by unfold energyDelta; positivity

theorem energyDelta_le (d : ℕ) : energyDelta d ≤ 1/2 := by
  have h : 1 ≤ Real.sqrt ((d:ℝ)+1) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) d]
  unfold energyDelta
  rw [inv_eq_one_div]
  gcongr
  linarith

theorem energyDelta_sq (d : ℕ) : (energyDelta d)^2*(4*((d:ℝ)+1)) = 1 := by
  have hp : 0 < Real.sqrt ((d:ℝ)+1) := by positivity
  unfold energyDelta
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (d:ℝ)+1)]

theorem energyDelta_det {d n : ℕ} (hn : n ≤ d) {t : ℝ} (ht : |t| ≤ energyDelta d) :
    3/8 ≤ |(schurMatrix n t).det| := by
  have hd := energyDelta_sq d
  have hδ := energyDelta_le d
  have h₁ := abs_le.mp ht
  have ht2 : t^2 ≤ (energyDelta d)^2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hsmall : t^2 ≤ 1 := by nlinarith [abs_nonneg t, energyDelta_pos d]
  have hnat : ((n/2:ℕ):ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast (show n/2≤d+1 by omega)
  have hbound := mul_le_mul hnat ht2 (sq_nonneg t) (by positivity : (0:ℝ)≤d+1)
  have hbern := one_add_mul_le_pow (show (-2:ℝ) ≤ -(t^2) by linarith) (n/2)
  have hp : (3:ℝ)/4 ≤ (1-t^2)^(n/2) := by
    rw [sub_eq_add_neg]
    nlinarith [hbound]
  have hq : (1:ℝ)/2 ≤ (1+t)^(n%2) := by
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · norm_num [h]
    · rw [h, pow_one]
      linarith
  rw [det_schurMatrix]
  have hh := mul_le_mul hp hq (by norm_num) (by positivity : 0≤(1-t^2)^(n/2))
  exact (show 3/8 ≤ (1-t^2)^(n/2)*(1+t)^(n%2) by linarith).trans (le_abs_self _)

theorem energyDelta_budget {d i : ℕ} (hi : i ≤ d) :
    (1+(energyDelta d)^2)^i ≤ 1+(i:ℝ)/((d:ℝ)+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := ih (by omega)
    have h' : (i:ℝ) / ((d:ℝ)+1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      exact_mod_cast (show i ≤ 1*(d+1) by omega)
    have hpos : 0 < (d:ℝ)+1 := by positivity
    have delta := energyDelta_sq d
    have hδ : 2*(energyDelta d)^2 ≤ 1/((d:ℝ)+1) := by
      apply (le_div_iff₀ hpos).mpr
      nlinarith
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (energyDelta d))
    have hh' := mul_le_mul_of_nonneg_right h' (sq_nonneg (energyDelta d))
    rw [pow_succ, Nat.cast_succ, add_div]
    nlinarith

end MO482736
end

section
open Set MeasureTheory
open scoped ENNReal
namespace MO482736

theorem volume_eq_lintegral_cons {n : ℕ} (S : Set (Fin (n+1) → ℝ)) (hS : MeasurableSet S) :
    volume S = ∫⁻ t : ℝ, volume {v : Fin n → ℝ | Fin.cons t v ∈ S} := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  rw [← he.measure_preimage hS.nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) (e.symm ⁻¹' S) = _
  rw [Measure.prod_apply (e.symm.measurable hS)]
  apply lintegral_congr
  intro t
  congr 1
  ext v
  change e.symm (t,v) ∈ S ↔ _
  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.consEquiv]

theorem volume_image_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (E : Set (Fin n → ℝ)) :
    volume (A.mulVec '' E) = ENNReal.ofReal |A.det| * volume E := by
  change volume (A.toLin' '' E) = _
  rw [Measure.addHaar_image_linearMap volume, LinearMap.det_toLin']

end MO482736
end

section
open Set MeasureTheory
open scoped ENNReal
namespace MO482736

noncomputable def coeffEnergy {n : ℕ} (x : Fin n → ℝ) : ℝ := 1 + ∑ i, x i ^ 2

def energyRegion (n : ℕ) (B : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ stabilityRegion n ∧ coeffEnergy x ≤ B}

theorem energyRegion_measurable (n : ℕ) (B : ℝ) : MeasurableSet (energyRegion n B) := by
  have hc : Continuous (coeffEnergy (n:=n)) := by unfold coeffEnergy; fun_prop
  exact (stabilityRegion_measurable n).inter ((isClosed_le hc continuous_const).measurableSet)

theorem energyRegion_zero {B : ℝ} (h : 1 ≤ B) : energyRegion 0 B = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  constructor
  · change InDisk ((monicPoly x).map _)
    rw [monicPoly_map]
    simp [InDisk,Polynomial.ofFn_eq_sum_monomial]
  · simpa [coeffEnergy] using h

noncomputable def extendCoeffs {n : ℕ} (t : ℝ) (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons t ((schurMatrix n t).mulVec x)

theorem coeffEnergy_opposite {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    coeffEnergy (extendCoeffs t x) + coeffEnergy (extendCoeffs (-t) x) =
      2 * (1+t^2) * coeffEnergy x := by
  have hr : (∑ i : Fin n, x i.rev ^ 2) = ∑ i, x i ^ 2 :=
    Equiv.sum_comp Fin.revPerm (fun i => x i ^ 2)
  have hs : (∑ i : Fin n, (x i+t*x i.rev)^2) + (∑ i : Fin n, (x i+(-t)*x i.rev)^2) =
      2 * (∑ i, x i ^ 2) + 2*t^2*(∑ i, x i ^ 2) := by
    calc
      _ = ∑ i, (2*x i^2 + (2*t^2)*x i.rev^2) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hr]
  simp only [coeffEnergy,extendCoeffs,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    schurMatrix_mulVec]
  linarith only [hs]

private theorem extendCoeffs_stable {n : ℕ} {t : ℝ} (ht : |t|<1)
    {x : Fin n→ℝ} (hx : x ∈ stabilityRegion n) : extendCoeffs t x ∈ stabilityRegion (n+1) := by
  have h := stabilityRegion_slice n t
  rw [if_pos ht] at h
  exact (Set.ext_iff.mp h ((schurMatrix n t).mulVec x)).mpr ⟨x,hx,rfl⟩

private theorem image_volume_le_slice {n : ℕ} (t : ℝ) (G : Set (Fin n→ℝ))
    (S : Set (Fin (n+1)→ℝ)) (h : ∀ x∈G, extendCoeffs t x ∈ S) :
    volume ((schurMatrix n t).mulVec '' G) ≤ volume {u : Fin n→ℝ | Fin.cons t u ∈ S} := by
  apply measure_mono
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

set_option maxHeartbeats 600000 in
/-- Pair the Schur slices at opposite parameters before integrating. -/
theorem volume_energy_step {n : ℕ} {δ J B : ℝ} (hd : 0<δ) (hd1 : δ<1)
    (_hJ : 0≤J) (hB : 0≤B)
    (hdet : ∀ t : ℝ, |t|≤δ → J ≤ |(schurMatrix n t).det|) :
    ENNReal.ofReal δ * ENNReal.ofReal J * volume (energyRegion n B) ≤
      volume (energyRegion (n+1) ((1+δ^2)*B)) := by
  let E := energyRegion n B
  let c := (1+δ^2)*B
  let S := energyRegion (n+1) c
  let G (t : ℝ) : Set (Fin n → ℝ) := {x | x∈E ∧ coeffEnergy (extendCoeffs t x) ≤ c}
  let f (t : ℝ) := volume {v : Fin n → ℝ | Fin.cons t v ∈ S}
  have hS : MeasurableSet S := energyRegion_measurable _ _
  have bound (t : ℝ) (ht : |t|≤δ) : ENNReal.ofReal J * volume (G t) ≤ f t := by
    calc
      _ ≤ ENNReal.ofReal |(schurMatrix n t).det| * volume (G t) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal (hdet t ht)) le_rfl (by positivity) (by positivity)
      _ = volume ((schurMatrix n t).mulVec '' G t) := (volume_image_mulVec _ _).symm
      _ ≤ f t := image_volume_le_slice t (G t) S fun x hx =>
        ⟨extendCoeffs_stable (ht.trans_lt hd1) hx.1.1,hx.2⟩
  have cover (t : ℝ) (ht : |t|≤δ) : E ⊆ G t ∪ G (-t) := by
    intro x hx
    by_cases h : coeffEnergy (extendCoeffs t x) ≤ c
    · exact Or.inl ⟨hx,h⟩
    · refine Or.inr ⟨hx,?_⟩
      have hpow : t^2≤δ^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
      have haux : (1+t^2)*coeffEnergy x ≤ (1+δ^2)*B :=
        (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hpow]) hB)
      dsimp [c] at h ⊢
      linarith only [coeffEnergy_opposite t x, haux,not_le.mp h]
  let R := ENNReal.ofReal J * volume E
  have pair (t : ℝ) (ht : |t|≤δ) : R ≤ f t + f (-t) := by
    calc
      _ ≤ ENNReal.ofReal J * (volume (G t)+volume (G (-t))) :=
        mul_le_mul le_rfl ((measure_mono (cover t ht)).trans (measure_union_le _ _))
          (by positivity) (by positivity)
      _ ≤ _ := by rw [mul_add]; exact add_le_add (bound t ht) (bound (-t) (by simpa using ht))
  have hf : Measurable f := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have he : f = fun t => volume (Prod.mk t ⁻¹' (e.symm ⁻¹' S)) := by
      funext t
      change volume {v : Fin n → ℝ | Fin.cons t v ∈ S} = _
      congr 1
      ext v
      change Fin.cons t v ∈ S ↔ e.symm (t,v) ∈ S
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.consEquiv]
    rw [he]
    exact measurable_measure_prodMk_left (e.symm.measurable hS)
  have hp : ∫⁻ _ in Ioo (-δ) δ, R ≤ ∫⁻ t : ℝ, f t + f (-t) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ Ioo (-δ) δ
    · rw [indicator_of_mem ht]
      exact pair t (abs_lt.mpr ht).le
    · simp [indicator_of_notMem ht]
  have hneg : (∫⁻ t : ℝ, f (-t)) = ∫⁻ t : ℝ, f t :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hf
  have hlen : ENNReal.ofReal (δ- -δ) = 2*ENNReal.ofReal δ := by
    rw [sub_neg_eq_add,ENNReal.ofReal_add hd.le hd.le,two_mul]
  rw [setLIntegral_const,Real.volume_Ioo,hlen,lintegral_add_left hf,hneg,← two_mul] at hp
  rw [volume_eq_lintegral_cons S hS]
  apply (ENNReal.mul_le_mul_iff_right (a:=2) (by simp) (by simp)).mp
  simpa only [R,E,f,mul_comm,mul_left_comm,mul_assoc] using hp

end MO482736
end

section
open Set MeasureTheory
open scoped ENNReal
namespace MO482736

theorem volume_energy_iter (d i : ℕ) (hi : i ≤ d) :
    (ENNReal.ofReal (energyDelta d)*ENNReal.ofReal (3/8:ℝ))^i ≤
      volume (energyRegion i ((1+(energyDelta d)^2)^i)) := by
  induction i with
  | zero =>
    rw [pow_zero, pow_zero, energyRegion_zero le_rfl]
    simp [MeasureTheory.volume_pi]
  | succ i ih =>
    have h := volume_energy_step (n:=i) (B:=(1+(energyDelta d)^2)^i)
      (δ:=energyDelta d) (J:=3/8) (energyDelta_pos d)
      (lt_of_le_of_lt (energyDelta_le d) (by norm_num)) (by norm_num) (by positivity)
      (fun _ ht => energyDelta_det (by omega) ht)
    rw [pow_succ', pow_succ']
    exact (mul_le_mul le_rfl (ih (by omega)) (by positivity) (by positivity)).trans h

theorem energy_final_norm {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ energyRegion d ((1+(energyDelta d)^2)^d)) : ‖x‖ ≤ 1 := by
  have hb := energyDelta_budget (d:=d) (i:=d) le_rfl
  have hr : (d:ℝ)/((d:ℝ)+1) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he := hx.2
  change 1 + ∑ j : Fin d, x j ^ 2 ≤ _ at he
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  have hs : x i^2 ≤ ∑ j : Fin d, x j^2 :=
    Finset.single_le_sum (f:=fun j : Fin d => x j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

theorem signedSchurMass_lower (d : ℕ) :
    (energyDelta d*(3/8:ℝ))^d / (((d:ℝ)+1)*2^(d+1)) ≤ signedSchurMass d := by
  let T := energyRegion d ((1+(energyDelta d)^2)^d)
  have hsub : T ⊆ stabilityRegion d := fun _ hx => hx.1
  have hfin : volume T ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono hsub)
    rw [volume_stabilityRegion]
    exact ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono hfin (volume_energy_iter d d le_rfl)
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (energyDelta_pos d).le, ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3/8)] at h
  exact (div_le_div_of_nonneg_right h (by positivity)).trans
    (signedSchurMass_core_lower T hsub (energyRegion_measurable _ _) (fun _ hx => energy_final_norm hx))

end MO482736
end

section
namespace MO482736

theorem signedSchurMass_log_bounds_of_lower {d : ℕ} (hd : 1 ≤ d)
    (hl : (energyDelta d*(3/8:ℝ))^d / (((d:ℝ)+1)*2^(d+1)) ≤ signedSchurMass d) :
    (d:ℝ)*(Real.log (3/8) - (7/2)*Real.log 2 - 1) ≤
        Real.log (signedSchurMass d) + (d:ℝ)/2*Real.log d ∧
      Real.log (signedSchurMass d) + (d:ℝ)/2*Real.log d ≤
        (d:ℝ)/2*(Real.log 8+1) := by
  have hn : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd' : 0 < (d:ℝ) := by linarith
  have hD : 0 < energyDelta d := energyDelta_pos d
  have hmass : 0 < signedSchurMass d := lt_of_lt_of_le (by positivity) hl
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg hn
  have hlogs : 0 ≤ Real.log ((d:ℝ)+1) := Real.log_nonneg (by linarith)
  have hadd : Real.log ((d:ℝ)+1) ≤ Real.log 2 + Real.log d := by
    rw [← Real.log_mul (by norm_num) hd'.ne']
    apply Real.log_le_log (by positivity)
    linarith
  have hs := Real.log_le_sub_one_of_pos (by positivity : 0 < (d:ℝ)+1)
  have hsmall := Real.log_le_log (by positivity) hl
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul hD.ne' (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, energyDelta, Real.log_inv, Real.log_mul (by norm_num) (by positivity),
    Real.log_sqrt (by positivity), Nat.cast_succ] at hsmall
  constructor
  · nlinarith only [hsmall,hs,mul_le_mul_of_nonneg_left hadd hd'.le,
      mul_le_mul_of_nonneg_right hn htwo]
  · have hu := signedSchurMass_factorial_bound d
    have hr := Real.log_le_log (by positivity) hu
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hmass.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_succ] at hr
    push_cast at hr
    have hst := Stirling.le_log_factorial_stirling (n:=d) (by omega)
    have hpi : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    nlinarith only [hst,hr,hpi,hlog,hlogs,htwo,mul_nonneg hd'.le htwo]

end MO482736
end

section
open Filter Asymptotics
open scoped Topology
namespace MO482736

theorem signedSchurMass_log_bounds {d : ℕ} (hd : 1 ≤ d) :
    (d:ℝ)*(Real.log (3/8) - (7/2)*Real.log 2 - 1) ≤
        Real.log (signedSchurMass d) + (d:ℝ)/2*Real.log d ∧
      Real.log (signedSchurMass d) + (d:ℝ)/2*Real.log d ≤
        (d:ℝ)/2*(Real.log 8+1) :=
  signedSchurMass_log_bounds_of_lower hd (signedSchurMass_lower d)

theorem signedSchurMass_log_asymptotic :
    (fun d : ℕ => Real.log (signedSchurMass d) + (d:ℝ)/2*Real.log d)
      =O[atTop] (fun d : ℕ => (d:ℝ)) := by
  let lo : ℝ := -(Real.log (3/8) - (7/2)*Real.log 2 - 1)
  let hi : ℝ := (Real.log 8+1)/2
  refine isBigO_iff.mpr ⟨max lo hi, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [Real.norm_eq_abs, abs_le, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg d)]
  have hb := signedSchurMass_log_bounds hd
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left lo hi) (Nat.cast_nonneg (α:=ℝ) d)
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right lo hi) (Nat.cast_nonneg (α:=ℝ) d)
  dsimp [lo] at h₁
  dsimp [hi] at h₂
  constructor <;> nlinarith [hb.1,hb.2]

end MO482736
end

section
open Filter Asymptotics
open scoped Topology
namespace MO482736

private theorem log_degree_shift {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ ((d:ℝ)+1)*Real.log ((d:ℝ)+1) - (d:ℝ)*Real.log d ∧
      ((d:ℝ)+1)*Real.log ((d:ℝ)+1) - (d:ℝ)*Real.log d ≤ 2*(d:ℝ) := by
  have hn : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hl := Real.log_le_log hp (show (d:ℝ) ≤ d+1 by linarith)
  have hpos := Real.log_nonneg (show 1 ≤ (d:ℝ)+1 by linarith)
  have hl' : Real.log ((d:ℝ)+1) ≤ 1 + Real.log d := by
    have ha := Real.log_le_log (by positivity : 0 < (d:ℝ)+1) (show (d:ℝ)+1 ≤ 2*d by linarith)
    rw [Real.log_mul (by norm_num) hp.ne'] at ha
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := mul_le_mul_of_nonneg_left hl hp.le
  have h₂ := mul_le_mul_of_nonneg_left hl' hp.le
  have h₃ := Real.log_le_sub_one_of_pos (by positivity : 0 < (d:ℝ)+1)
  constructor <;> nlinarith only [h₁,h₂,h₃,hpos]

theorem signedSchurMass_log_by_degree :
    (fun n : ℕ => Real.log (signedSchurMass (n-1)) + (n:ℝ)/2*Real.log n)
      =O[atTop] (fun n : ℕ => (n:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := isBigO_iff'.mp signedSchurMass_log_asymptotic
  obtain ⟨N,hN⟩ := eventually_atTop.1 hbound
  refine isBigO_iff.mpr ⟨C+1, eventually_atTop.2 ⟨N+2, ?_⟩⟩
  intro n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=n) (by omega)
  have h₀ := hN d (by omega)
  have hd : 1 ≤ d := by omega
  have hs := log_degree_shift hd
  rw [Real.norm_eq_abs, abs_le, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg d)] at h₀
  simp only [Nat.succ_sub_one, Nat.cast_succ, Real.norm_eq_abs, abs_le,
    abs_of_nonneg (show (0:ℝ) ≤ d+1 by positivity)]
  constructor <;> nlinarith [h₀.1,h₀.2,hs.1,hs.2,hC,Nat.cast_nonneg (α:=ℝ) d]

end MO482736
end

section
open OMA.S_mo_482736 in
lemma pisot_iff (a b : ℤ) : IsPisot2 a b ↔ a ≤ b ∧ b ≤ -a - 2 := by
  constructor
  · rintro ⟨x1, x2, hx1, hx2, hid⟩
    have h0 : (b : ℂ) = x1 * x2 := by linear_combination hid 0
    have h1 : (1 : ℂ) + a + b = (1 - x1) * (1 - x2) := by linear_combination hid 1
    have hm : (1 : ℂ) - a + b = (1 + x1) * (1 + x2) := by linear_combination hid (-1)
    have him : x1 * x2.im = 0 := by
      have := congrArg Complex.im h0
      rw [Complex.intCast_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at this
      linarith
    have him' : x2.im = 0 := (mul_eq_zero.mp him).resolve_left (by linarith)
    have ht := abs_lt.mp ((Complex.abs_re_le_norm x2).trans_lt hx2)
    have r1 := congrArg Complex.re h1
    have rm := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.intCast_re, Complex.mul_re,
      Complex.ofReal_re, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im,
      him'] at r1 rm
    have e1 : (1 : ℝ) + a + b < 0 := by nlinarith [mul_pos (sub_pos.mpr hx1) (sub_pos.mpr ht.2)]
    have e2 : (0 : ℝ) < 1 - a + b := by
      nlinarith [mul_pos (show (0 : ℝ) < 1 + x1 by linarith) (show (0 : ℝ) < 1 + x2.re by linarith)]
    have e1' : (1 : ℤ) + a + b < 0 := by exact_mod_cast e1
    have e2' : (0 : ℤ) < 1 - a + b := by exact_mod_cast e2
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have h1r : (a : ℝ) ≤ b := by exact_mod_cast h1
    have h2r : (b : ℝ) ≤ -a - 2 := by exact_mod_cast h2
    have hD : ((a : ℝ) + 2) ^ 2 < (a : ℝ) ^ 2 - 4 * b := by nlinarith
    have hr2 : Real.sqrt ((a : ℝ) ^ 2 - 4 * b) ^ 2 = (a : ℝ) ^ 2 - 4 * b :=
      Real.sq_sqrt (by nlinarith [sq_nonneg ((a : ℝ) + 2)])
    have hr0 : 0 ≤ Real.sqrt ((a : ℝ) ^ 2 - 4 * b) := Real.sqrt_nonneg _
    generalize Real.sqrt ((a : ℝ) ^ 2 - 4 * b) = r at hr2 hr0
    have lo1 : (a : ℝ) + 2 < r := by
      by_contra h
      have h' := not_lt.mp h
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show (0 : ℝ) ≤ a + 2 + r by linarith)]
    have lo2 : -(a : ℝ) - 2 < r := by
      by_contra h
      have h' := not_lt.mp h
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show (0 : ℝ) ≤ -a - 2 + r by linarith)]
    have hi : r < 2 - (a : ℝ) := by
      by_contra h
      have h' := not_lt.mp h
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show (0 : ℝ) ≤ r + (2 - a) by linarith)]
    refine ⟨(-a + r) / 2, (((-a - r) / 2 : ℝ) : ℂ), by linarith, ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    · intro z
      have hrc : ((r : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 - 4 * b := by
        have := congrArg Complex.ofReal hr2
        push_cast at this
        exact this
      push_cast
      linear_combination (1 / 4 : ℂ) * hrc

noncomputable def pisotF (M : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Ioo (-(M : ℤ)) M) ×ˢ (Finset.Ioo (-(M : ℤ)) M)).filter
    (fun p => p.1 ≤ p.2 ∧ p.2 ≤ -p.1 - 2)

lemma pisotF_card (M : ℕ) : ((pisotF (M + 1)).card : ℤ) = (M : ℤ) ^ 2 := by
  induction M with
  | zero => decide
  | succ M ih =>
    have hU : pisotF (M + 1 + 1) = pisotF (M + 1) ∪
        (({-((M : ℤ) + 1)} : Finset ℤ) ×ˢ Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) - 1)) := by
      ext ⟨a, b⟩
      simp only [pisotF, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo,
        Finset.mem_singleton, Finset.mem_Icc]
      push_cast
      omega
    have hd : Disjoint (pisotF (M + 1))
        (({-((M : ℤ) + 1)} : Finset ℤ) ×ˢ Finset.Icc (-((M : ℤ) + 1)) ((M : ℤ) - 1)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [pisotF, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo,
        Finset.mem_singleton, Finset.mem_Icc] at h1 h2
      push_cast at h1
      omega
    rw [hU, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_singleton,
      Int.card_Icc]
    push_cast
    rw [ih, Int.toNat_of_nonneg (by omega)]
    ring

open OMA.S_mo_482736 in
theorem OMA.solution : type_of% @OMA.S_mo_482736.main := by
  have hset : ∀ M : ℕ, {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ IsPisot2 p.1 p.2}
      = ↑(pisotF M) := by
    intro M
    ext ⟨a, b⟩
    change (|a| < (M : ℤ) ∧ |b| < (M : ℤ) ∧ IsPisot2 a b) ↔ (a, b) ∈ pisotF M
    simp only [pisotF, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, pisot_iff, abs_lt]
    tauto
  have hval : ∀ k : ℕ,
      (Set.ncard {p : ℤ × ℤ | |p.1| < ((k + 1 : ℕ) : ℤ) ∧ |p.2| < ((k + 1 : ℕ) : ℤ) ∧
        IsPisot2 p.1 p.2} : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2
      = ((1 - 1 / ((k : ℝ) + 1)) / (2 - 1 / ((k : ℝ) + 1))) ^ 2 := by
    intro k
    rw [hset, Set.ncard_coe_finset]
    have hc : ((pisotF (k + 1)).card : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast pisotF_card k
    rw [hc]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have e1 : 1 - 1 / ((k : ℝ) + 1) = k / (k + 1) := by field_simp; ring
    have e2 : 2 - 1 / ((k : ℝ) + 1) = (2 * k + 1) / (k + 1) := by field_simp; ring
    rw [e1, e2, div_div_div_cancel_right₀ hk, div_pow]
    push_cast
    congr 2
    ring
  have hu := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Filter.Tendsto
      (fun k : ℕ => ((1 - 1 / ((k : ℝ) + 1)) / (2 - 1 / ((k : ℝ) + 1))) ^ 2) Filter.atTop
      (nhds (((1 - 0) / (2 - 0)) ^ 2)) :=
    ((tendsto_const_nhds.sub hu).div (tendsto_const_nhds.sub hu) (by norm_num)).pow 2
  have h14 : (((1 : ℝ) - 0) / (2 - 0)) ^ 2 = 1 / 4 := by norm_num
  rw [h14] at hlim
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  exact Filter.Tendsto.congr (fun k => (hval k).symm) hlim
end

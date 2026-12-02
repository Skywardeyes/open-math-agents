import OMAStatements.S_mo_470136
import Mathlib

/-!
# Complex powers of the sides of a random inscribed triangle

Problem posed by Nilotpal Kanti Sinha: https://mathoverflow.net/questions/470136.
The upstream statement is by Sudharsan Rajendiran (SudharsanAnimations).
Skywardeyes developed this extension with OpenAI Codex.

The angle-to-side-ratio coordinates follow fedja and GH from MO, whose
real-exponent probability calculation appears at https://mathoverflow.net/a/469736.
Parts of the coordinate inverse, Jacobian and circle anchoring arguments adapt
Apache-2.0 Lean code by zzzfu411 in open-math-agents pull request 170006.
The present version proves exact event-area identities for complex exponents
and carries the calculation through angular averaging. Earlier formal proofs
of the registered strict inequality include submissions by xor2k and zzzfu411
and the public proof by Oceanswave. See the accompanying research note.

Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/

section
open Real Set MeasureTheory

namespace MO470136

noncomputable section

def angleDomain : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < π}

def logSides (p : ℝ × ℝ) : ℝ × ℝ :=
  (log (sin p.2) - log (sin p.1), log (sin p.2) - log (sin (p.1+p.2)))

private theorem sin_pos_all {p : ℝ × ℝ} (h : p ∈ angleDomain) :
    0 < sin p.1 ∧ 0 < sin p.2 ∧ 0 < sin (p.1+p.2) := by
  obtain ⟨ha,hb,hc⟩ := h
  exact ⟨sin_pos_of_pos_of_lt_pi ha (by linarith), sin_pos_of_pos_of_lt_pi hb (by linarith),
    sin_pos_of_pos_of_lt_pi (by linarith) hc⟩

def DlogSides (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-(cos p.1 / sin p.1), cos p.2 / sin p.2;
      -(cos (p.1+p.2) / sin (p.1+p.2)), cos p.2 / sin p.2-cos (p.1+p.2) / sin (p.1+p.2)]).toContinuousLinearMap

theorem hasFDerivAt_logSides {p : ℝ × ℝ} (hp : p ∈ angleDomain) :
    HasFDerivAt logSides (DlogSides p) p := by
  obtain ⟨ha,hb,hc⟩ := sin_pos_all hp
  have da := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sin.log ha.ne'
  have db := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sin.log hb.ne'
  have dc := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add hasFDerivAt_snd).sin.log hc.ne'
  unfold DlogSides
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! (db.sub da).prodMk (db.sub dc) using 1
  ext <;> simp [smul_smul, div_eq_mul_inv] <;> ring

theorem det_logSides {p : ℝ × ℝ} (hp : p ∈ angleDomain) : (DlogSides p).det = -1 := by
  obtain ⟨ha,hb,hc⟩ := sin_pos_all hp
  simp only [DlogSides,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  field_simp [ha.ne',hb.ne',hc.ne']
  rw [sin_add,cos_add]
  ring

private theorem law_cos_sines (a b : ℝ) :
    sin b ^ 2 + sin (a+b)^2 - sin a ^ 2 = 2*sin (a+b)*sin b*cos a := by
  rw [sin_add]
  linear_combination (sin a)^2*(sin_sq_add_cos_sq b) - (sin b)^2*(sin_sq_add_cos_sq a)

private theorem first_cos_ratio {a b : ℝ} (hb : sin b ≠ 0) (hc : sin (a+b) ≠ 0) :
    cos a = (1+(sin (a+b)/sin b)^2-(sin a/sin b)^2)/(2*(sin (a+b)/sin b)) := by
  field_simp
  linear_combination -(law_cos_sines a b)

private theorem second_cos_ratio {a b : ℝ} (ha : sin a ≠ 0) (hb : sin b ≠ 0) (hc : sin (a+b) ≠ 0) :
    cos b = ((sin a/sin b)^2+(sin (a+b)/sin b)^2-1)/(2*(sin a/sin b)*(sin (a+b)/sin b)) := by
  field_simp
  have h := law_cos_sines b a
  rw [add_comm b a] at h
  linear_combination -h

theorem logSides_injOn : InjOn logSides angleDomain := by
  intro p hp q hq h
  obtain ⟨pa,pb,pc⟩ := sin_pos_all hp
  obtain ⟨qa,qb,qc⟩ := sin_pos_all hq
  have e₁ := congrArg (fun z : ℝ × ℝ => exp (-z.1)) h
  have e₂ := congrArg (fun z : ℝ × ℝ => exp (-z.2)) h
  simp only [logSides,neg_sub,exp_sub,exp_log pa,exp_log pb,exp_log pc,exp_log qa,exp_log qb,exp_log qc] at e₁ e₂
  obtain ⟨hpa,hpb,hpc⟩ := hp
  obtain ⟨hqa,hqb,hqc⟩ := hq
  apply Prod.ext
  · apply injOn_cos (show p.1∈Icc 0 π from ⟨hpa.le,by linarith⟩) (show q.1∈Icc 0 π from ⟨hqa.le,by linarith⟩)
    rw [first_cos_ratio pb.ne' pc.ne',first_cos_ratio qb.ne' qc.ne',e₁,e₂]
  · apply injOn_cos (show p.2∈Icc 0 π from ⟨hpb.le,by linarith⟩) (show q.2∈Icc 0 π from ⟨hqb.le,by linarith⟩)
    rw [second_cos_ratio pa.ne' pb.ne' pc.ne',second_cos_ratio qa.ne' qb.ne' qc.ne',e₁,e₂]

theorem volume_logSides_image {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hsub : S ⊆ angleDomain) :
    volume (logSides '' S) = volume S := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS
    (fun p hp => (hasFDerivAt_logSides (hsub hp)).hasFDerivWithinAt) (logSides_injOn.mono hsub)]
  calc
    _ = ∫⁻ _ in S, (1 : ENNReal) := setLIntegral_congr_fun hS (fun p hp => by simp [det_logSides (hsub hp)])
    _ = _ := by simp

end
end MO470136
end

section
/-! The inverse by the cosine rule follows the proof by zzzfu411 in
lefttosolve2/open-math-agents PR 170006, commit 04e858b3694b (Apache-2.0).
The inequalities here allow ties in the three ordered sides. -/

open Real Set MeasureTheory

namespace MO470136

noncomputable section

def sortedAngleDomain : Set (ℝ × ℝ) :=
  {p | p ∈ angleDomain ∧ p.1 ≤ p.2 ∧ p.2 ≤ π-p.1-p.2}

def logRegion : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ q.2 ≤ 0 ∧ exp (-q.2) < 1 + exp (-q.1)}

private theorem sin_lt_triangle {A B : ℝ} (ha : 0<A) (_hb : 0<B) (hc : A+B<π)
    (h : A<B) : sin A < sin B := by
  rw [← sub_pos,sin_sub_sin]
  have hs : 0 < sin ((B-A)/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ht : 0 < cos ((B+A)/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  positivity

theorem sin_le_triangle_iff {A B : ℝ} (ha : 0<A) (hb : 0<B) (hc : A+B<π) :
    sin A ≤ sin B ↔ A ≤ B := by
  constructor
  · intro h
    by_contra! h'
    exact (sin_lt_triangle hb ha (by linarith) h').not_ge h
  · intro h
    rcases h.lt_or_eq with h|h
    · exact (sin_lt_triangle ha hb hc h).le
    · rw [h]

private theorem triangle_sin_sum {A B:ℝ} (ha:0<A) (hb:0<B) (hc:A+B<π) :
    sin (A+B) < sin A + sin B := by
  have hA := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hB := sin_pos_of_pos_of_lt_pi hb (by linarith)
  have ca : cos A < 1 := by simpa using strictAntiOn_cos (show (0:ℝ)∈Icc 0 π by simp [pi_pos.le]) (show A∈Icc 0 π from ⟨ha.le,by linarith⟩) ha
  rw [sin_add]
  nlinarith [mul_lt_mul_of_pos_right ca hB, mul_le_mul_of_nonneg_left (cos_le_one B) hA.le]

private theorem angles_of_ratios {u v : ℝ} (hu : 0<u) (hv : 0<v) (hu1 : u≤1) (hv1 : v≤1)
    (hs : 1<u+v) : ∃ p ∈ angleDomain, sin p.1 / sin (p.1+p.2) = u ∧ sin p.2 / sin (p.1+p.2) = v := by
  let cA := (v^2+1-u^2)/(2*v)
  let cB := (u^2+1-v^2)/(2*u)
  have ac : 0<cA := div_pos (by nlinarith [sq_pos_of_pos hv, mul_self_le_mul_self hu.le hu1]) (by positivity)
  have bc : 0<cB := div_pos (by nlinarith [sq_pos_of_pos hu, mul_self_le_mul_self hv.le hv1]) (by positivity)
  have ac1 : cA < 1 := by
    apply (div_lt_one (by positivity : 0<2*v)).2
    nlinarith [mul_pos (show 0<u+v-1 by linarith) (show 0<u+1-v by linarith)]
  have bc1 : cB < 1 := by
    apply (div_lt_one (by positivity : 0<2*u)).2
    nlinarith [mul_pos (show 0<u+v-1 by linarith) (show 0<v+1-u by linarith)]
  let A := arccos cA
  let B := arccos cB
  have hA : 0<A := arccos_pos.mpr ac1
  have hB : 0<B := arccos_pos.mpr bc1
  have ha : A<π/2 := arccos_lt_pi_div_two.mpr ac
  have hb : B<π/2 := arccos_lt_pi_div_two.mpr bc
  have hca : cos A=cA := cos_arccos (by linarith) ac1.le
  have hcb : cos B=cB := cos_arccos (by linarith) bc1.le
  let D := (u+v+1)*(u+v-1)*(1+u-v)*(1+v-u)
  have dpos : 0<D := by
    dsimp [D]
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have sinA : sin A = sqrt D/(2*v) := by
    rw [sin_arccos]
    have eqn : 1-cA^2=D/(2*v)^2 := by dsimp [cA,D]; field_simp; ring
    rw [eqn,sqrt_div dpos.le,sqrt_sq (by positivity)]
  have sinB : sin B = sqrt D/(2*u) := by
    rw [sin_arccos]
    have eqn : 1-cB^2=D/(2*u)^2 := by dsimp [cB,D]; field_simp; ring
    rw [eqn,sqrt_div dpos.le,sqrt_sq (by positivity)]
  have sinAB : sin (A+B)=sqrt D/(2*u*v) := by
    rw [sin_add,sinA,sinB,hca,hcb]
    dsimp [cA,cB]
    field_simp
    ring
  refine ⟨(A,B),⟨hA,hB,by dsimp; linarith⟩,?_,?_⟩ <;>
    simp only [sinA,sinB,sinAB] <;> field_simp [(sqrt_pos.mpr dpos).ne']

theorem image_sortedAngleDomain : logSides '' sortedAngleDomain = logRegion := by
  ext q
  constructor
  · rintro ⟨p,⟨hp,hab,hbc⟩,rfl⟩
    rcases hp with ⟨ha,hb,hc⟩
    have hsA := sin_pos_of_pos_of_lt_pi ha (by linarith)
    have hsB := sin_pos_of_pos_of_lt_pi hb (by linarith)
    have hsC := sin_pos_of_pos_of_lt_pi (show 0<p.1+p.2 by linarith) hc
    have sab := (sin_le_triangle_iff ha hb hc).2 hab
    have sbc := (sin_le_triangle_iff hb (show 0<π-(p.1+p.2) by linarith) (by linarith)).2 (by linarith [hbc])
    rw [sin_pi_sub] at sbc
    refine ⟨sub_nonneg.mpr (Real.log_le_log hsA sab),sub_nonpos.mpr (Real.log_le_log hsB sbc),?_⟩
    simp only [logSides,neg_sub,exp_sub,exp_log hsA,exp_log hsB,exp_log hsC]
    apply (div_lt_iff₀ hsB).2
    have hs := triangle_sin_sum ha hb hc
    field_simp at *
    linarith
  · rintro ⟨hr,ht,htri⟩
    let u := exp (-q.1)*exp q.2
    let v := exp q.2
    have hu : 0<u := by dsimp [u]; positivity
    have hv : 0<v := exp_pos _
    have hv1 : v ≤ 1 := exp_le_one_iff.mpr ht
    have huv : u ≤ v := mul_le_of_le_one_left hv.le (exp_le_one_iff.mpr (by linarith))
    have hsum : 1<u+v := by
      have h := mul_lt_mul_of_pos_right htri hv
      dsimp [v] at h
      rw [← exp_add,neg_add_cancel,exp_zero] at h
      dsimp [u,v]; linarith
    obtain ⟨p,hp,hx,hy⟩ := angles_of_ratios hu hv (huv.trans hv1) hv1 hsum
    rcases hp with ⟨ha,hb,hc⟩
    have hsA := sin_pos_of_pos_of_lt_pi ha (by linarith)
    have hsB := sin_pos_of_pos_of_lt_pi hb (by linarith)
    have hsC := sin_pos_of_pos_of_lt_pi (show 0<p.1+p.2 by linarith) hc
    have hab : p.1 ≤ p.2 := (sin_le_triangle_iff ha hb hc).1 (by rw [← hx,← hy] at huv; exact (div_le_div_iff_of_pos_right hsC).mp huv)
    have hbc : p.2 ≤ π-(p.1+p.2) := (sin_le_triangle_iff hb (by linarith) (by linarith)).1 (by rw [sin_pi_sub]; rw [← hy] at hv1; exact (div_le_one hsC).mp hv1)
    refine ⟨p,⟨⟨ha,hb,hc⟩,hab,by linarith⟩,?_⟩
    have hxlog := congrArg log hx
    have hylog := congrArg log hy
    simp [u,v,Real.log_div hsA.ne' hsC.ne',Real.log_div hsB.ne' hsC.ne',Real.log_mul] at hxlog hylog
    apply Prod.ext <;> dsimp [logSides] <;> linarith

theorem measurableSet_sortedAngleDomain : MeasurableSet sortedAngleDomain := by
  have d : MeasurableSet angleDomain := (isOpen_lt continuous_const continuous_fst).measurableSet.inter
    ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).measurableSet)
  exact d.inter ((isClosed_le continuous_fst continuous_snd).measurableSet.inter
    (isClosed_le continuous_snd ((continuous_const.sub continuous_fst).sub continuous_snd)).measurableSet)

theorem volume_sorted_preimage {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume (sortedAngleDomain ∩ logSides ⁻¹' S) = volume (logRegion ∩ S) := by
  have hf : Measurable logSides := by unfold logSides; fun_prop
  rw [← volume_logSides_image (measurableSet_sortedAngleDomain.inter (hS.preimage hf))
    (fun _ hp => hp.1.1), Set.image_inter_preimage, image_sortedAngleDomain]

end
end MO470136
end

section
open Real Set MeasureTheory
open scoped ENNReal

namespace MO470136

noncomputable section

private def third (p : ℝ × ℝ) := π-p.1-p.2
private def cyc (p : ℝ × ℝ) : ℝ × ℝ := (p.2,third p)

private lemma vol_cyc {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) :
    volume (cyc ⁻¹' S) = volume S := by
  have hm : Measurable cyc := by unfold cyc third; fun_prop
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm (hs.preimage hm),Measure.prod_apply hs]
  apply lintegral_congr
  intro y
  have eqn : (fun x : ℝ => (x,y)) ⁻¹' (cyc ⁻¹' S) =
      (fun x : ℝ => (π-y)-x) ⁻¹' ((Prod.mk y) ⁻¹' S) := by
    ext x
    simp only [Set.mem_preimage,cyc,third]
    ring_nf
  rw [eqn]
  exact (volume.measurePreserving_sub_left (π-y)).measure_preimage (hs.preimage (by fun_prop)).nullMeasurableSet

private lemma vol_swap {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) :
    volume (Prod.swap ⁻¹' S) = volume S :=
  (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).measure_preimage hs.nullMeasurableSet

private lemma angle_graph_null (f : ℝ → ℝ) (hf : Continuous f) :
    (volume : Measure (ℝ × ℝ)) {p | p.2 = f p.1} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 = f p.1} := (isClosed_eq continuous_snd (hf.comp continuous_fst)).measurableSet
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  simp [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = f p.1} = {f x} by intro x; rfl]

theorem sorted_sines {p : ℝ × ℝ} (hp : p ∈ sortedAngleDomain) :
    sin p.1 ≤ sin p.2 ∧ sin p.2 ≤ sin (p.1+p.2) := by
  obtain ⟨⟨ha,hb,hc⟩,hab,hbc⟩ := hp
  refine ⟨(sin_le_triangle_iff ha hb hc).2 hab,?_⟩
  rw [← sin_pi_sub (p.1+p.2)]
  exact (sin_le_triangle_iff hb (by linarith) (by linarith)).2 (by linarith)

theorem volume_sorted_factor (F : ℝ → ℝ → ℝ → Prop)
    (swap : ∀ a b c, F a b c ↔ F b a c)
    (cycle : ∀ a b c, F a b c ↔ F b c a)
    (hm : MeasurableSet {p : ℝ × ℝ | p ∈ angleDomain ∧ F p.1 p.2 (π-p.1-p.2)}) :
    volume {p : ℝ × ℝ | p ∈ angleDomain ∧ F p.1 p.2 (π-p.1-p.2)} =
      6 * volume {p : ℝ × ℝ | p ∈ sortedAngleDomain ∧ F p.1 p.2 (π-p.1-p.2)} := by
  let E : Set (ℝ × ℝ) := {p | p ∈ angleDomain ∧ F p.1 p.2 (third p)}
  let A : Set (ℝ × ℝ) := {p ∈ E | p.2 ≤ p.1 ∧ third p ≤ p.1}
  let B : Set (ℝ × ℝ) := {p ∈ E | third p ≤ p.2 ∧ p.1 ≤ p.2}
  let C : Set (ℝ × ℝ) := {p ∈ E | p.1 ≤ third p ∧ p.2 ≤ third p}
  let U : Set (ℝ × ℝ) := {p ∈ C | p.1 ≤ p.2}
  let V : Set (ℝ × ℝ) := {p ∈ C | p.2 ≤ p.1}
  have hE : MeasurableSet E := hm
  have ct : Continuous third := by unfold third; fun_prop
  have hA : MeasurableSet A := hE.inter ((isClosed_le continuous_snd continuous_fst).measurableSet.inter (isClosed_le ct continuous_fst).measurableSet)
  have hB : MeasurableSet B := hE.inter ((isClosed_le ct continuous_snd).measurableSet.inter (isClosed_le continuous_fst continuous_snd).measurableSet)
  have hC : MeasurableSet C := hE.inter ((isClosed_le continuous_fst ct).measurableSet.inter (isClosed_le continuous_snd ct).measurableSet)
  have hU : MeasurableSet U := hC.inter (isClosed_le continuous_fst continuous_snd).measurableSet
  have hV : MeasurableSet V := hC.inter (isClosed_le continuous_snd continuous_fst).measurableSet
  have ct3 (p : ℝ × ℝ) : third (cyc p) = p.1 := by simp [third,cyc]
  have st3 (p : ℝ × ℝ) : third p.swap = third p := by simp [third]; ring
  have ecyc (p : ℝ × ℝ) : cyc p ∈ E ↔ p ∈ E := by
    change (cyc p∈angleDomain ∧ F p.2 (third p) (third (cyc p))) ↔ _
    rw [ct3,← cycle p.1 p.2 (third p)]
    change ((0 < p.2 ∧ 0 < π-p.1-p.2 ∧ p.2+(π-p.1-p.2)<π) ∧ _) ↔ ((0<p.1 ∧ 0<p.2 ∧ p.1+p.2<π) ∧ _)
    grind
  have eswap (p : ℝ × ℝ) : p.swap ∈ E ↔ p ∈ E := by
    change (p.swap∈angleDomain ∧ F p.2 p.1 (third p.swap)) ↔ _
    rw [st3,← swap p.1 p.2 (third p)]
    change ((0 < p.2 ∧ 0 < p.1 ∧ p.2+p.1<π) ∧ _) ↔ ((0<p.1 ∧ 0<p.2 ∧ p.1+p.2<π) ∧ _)
    grind
  have rA : cyc ⁻¹' A = B := by
    ext p; change (cyc p ∈ E ∧ third p ≤ p.2 ∧ third (cyc p) ≤ p.2) ↔ _; rw [ecyc,ct3]; rfl
  have rB : cyc ⁻¹' B = C := by
    ext p; change (cyc p ∈ E ∧ third (cyc p) ≤ third p ∧ p.2 ≤ third p) ↔ _; rw [ecyc,ct3]; rfl
  have sU : Prod.swap ⁻¹' U = V := by
    ext p; change ((p.swap∈E ∧ p.2 ≤ third p.swap ∧ p.1 ≤ third p.swap) ∧ p.2 ≤ p.1) ↔ _
    rw [eswap,st3]; change _ ↔ ((p∈E ∧ p.1≤third p ∧ p.2≤third p) ∧ p.2≤p.1); tauto
  have qA : volume A = volume B := rA ▸ (vol_cyc hA).symm
  have qB : volume B = volume C := rB ▸ (vol_cyc hB).symm
  have qU : volume U = volume V := sU ▸ (vol_swap hU).symm
  have split : E = A ∪ B ∪ C := by
    ext p; change p∈E ↔ ((p∈E ∧ _ ∧ _) ∨ (p∈E ∧ _ ∧ _)) ∨ (p∈E ∧ _ ∧ _); grind
  have split' : C = U ∪ V := by
    ext p; change p∈C ↔ (p∈C ∧ p.1≤p.2) ∨ (p∈C ∧ p.2≤p.1); grind
  have dAB : AEDisjoint volume A B := by
    refine measure_mono_null (t := {p : ℝ × ℝ | p.2 = id p.1}) ?_ (angle_graph_null id continuous_id)
    intro p h; exact le_antisymm h.1.2.1 h.2.2.2
  have dAC : AEDisjoint volume A C := by
    refine measure_mono_null (t := {p : ℝ × ℝ | p.2 = (fun x => π-2*x) p.1}) ?_ (angle_graph_null (fun x => π-2*x) (by fun_prop))
    intro p h; change p.2 = π-2*p.1; have h₁ := h.1.2.2; have h₂ := h.2.2.1; dsimp [third] at h₁ h₂; linarith
  have dBC : AEDisjoint volume B C := by
    refine measure_mono_null (t := {p : ℝ × ℝ | p.2 = (fun x => (π-x)/2) p.1}) ?_ (angle_graph_null (fun x => (π-x)/2) (by fun_prop))
    intro p h; change p.2 = (π-p.1)/2; have h₁ := h.1.2.1; have h₂ := h.2.2.2; dsimp [third] at h₁ h₂; linarith
  have dUV : AEDisjoint volume U V := by
    refine measure_mono_null (t := {p : ℝ × ℝ | p.2 = id p.1}) ?_ (angle_graph_null id continuous_id)
    intro p h; exact le_antisymm h.2.2 h.1.2
  have us : U = {p : ℝ × ℝ | p ∈ sortedAngleDomain ∧ F p.1 p.2 (π-p.1-p.2)} := by
    ext p
    change (((p∈angleDomain ∧ _) ∧ p.1≤third p ∧ p.2≤third p) ∧ p.1≤p.2) ↔ (p∈angleDomain ∧ p.1≤p.2 ∧ p.2≤third p) ∧ _
    constructor
    · rintro ⟨⟨⟨hd,hf⟩,_,hbc⟩,hab⟩
      exact ⟨⟨hd,hab,hbc⟩,hf⟩
    · rintro ⟨⟨hd,hab,hbc⟩,hf⟩
      exact ⟨⟨⟨hd,hf⟩,hab.trans hbc,hbc⟩,hab⟩
  change volume E = _
  rw [← us,split, measure_union₀ hC.nullMeasurableSet (dAC.union_left dBC), measure_union₀ hB.nullMeasurableSet dAB,qA,qB,split',measure_union₀ hV.nullMeasurableSet dUV,← qU]
  ring

end
end MO470136
end

section
/-! The translation of a fixed circle vertex and the area Jacobian below adapt
the quadrant and derivative arguments by zzzfu411 in open-math-agents PR 170006.
Here they are applied to arbitrary complex exponents and give exact area identities. -/
open Real Set MeasureTheory Filter Topology OMA.S_mo_470136
open scoped ENNReal Pointwise
namespace MO470136
noncomputable section

private lemma chord_nonneg (s t : ℝ) : 0 ≤ chord s t := by
  unfold chord
  positivity

private lemma chord_comm (s t : ℝ) : chord s t = chord t s := by
  unfold chord
  rw [show (s - t) / 2 = -((t - s) / 2) by ring, Real.sin_neg, abs_neg]

private lemma chord_add_right (s t d : ℝ) : chord (s + d) (t + d) = chord s t := by
  unfold chord
  congr 2
  ring

private lemma chord_add_two_pi_left (s t : ℝ) : chord (s + 2 * π) t = chord s t := by
  unfold chord
  rw [show (s + 2 * π - t) / 2 = (s - t) / 2 + π by ring, Real.sin_add_pi, abs_neg]

private lemma chord_add_two_pi_right (s t : ℝ) : chord s (t + 2 * π) = chord s t := by
  rw [chord_comm, chord_add_two_pi_left, chord_comm]


private lemma det_prod_clm (p q r s : ℝ) :
    LinearMap.det ((ContinuousLinearMap.prod
      (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (r • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ) :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).toLinearMap) = p * s - q * r := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun x => ![x.1, x.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (ContinuousLinearMap.prod
    (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (r • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap
  have hconj : LinearMap.det L = LinearMap.det (e.symm.toLinearMap ∘ₗ L ∘ₗ e.toLinearMap) := by
    exact (LinearMap.det_conj L e.symm).symm
  rw [hconj]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![p, q], ![r, s]]
  have hmat : e.symm.toLinearMap ∘ₗ L ∘ₗ e.toLinearMap = Matrix.toLin' M := by
    apply LinearMap.ext
    intro v
    ext i
    fin_cases i
    · change p * v 0 + q * v 1 = (M.mulVec v) 0
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change r * v 0 + s * v 1 = (M.mulVec v) 1
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hmat, LinearMap.det_toLin', Matrix.det_fin_two]
  rfl

private lemma volume_image_eq_of_det_eq {f : ℝ × ℝ → ℝ × ℝ}
    {f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)} {s : Set (ℝ × ℝ)} {c : ℝ}
    (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivAt f (f' x) x)
    (hdet : ∀ x ∈ s, |(LinearMap.det (f' x).toLinearMap)| = c)
    (hinj : InjOn f s) :
    volume (f '' s) = ENNReal.ofReal c * volume s := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure (ℝ × ℝ))) hs
    (fun x hx => (hf' x hx).hasFDerivWithinAt) hinj (fun _ => 1)
  simp only [setLIntegral_one, mul_one] at h
  rw [h]
  have hcongr : ∫⁻ x in s, ENNReal.ofReal |(f' x).det| ∂(volume : Measure (ℝ × ℝ)) =
      ∫⁻ _ in s, ENNReal.ofReal c ∂(volume : Measure (ℝ × ℝ)) := by
    refine setLIntegral_congr_fun hs (fun x hx => ?_)
    rw [ContinuousLinearMap.det, hdet x hx]
  rw [hcongr, setLIntegral_const]

private lemma volume_line_zero {α β γ : ℝ} (hβ : β ≠ 0) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | α * p.1 + β * p.2 = γ} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | α * p.1 + β * p.2 = γ} :=
    isClosed_eq (by fun_prop) continuous_const |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | α * p.1 + β * p.2 = γ}) = 0 := by
    intro x
    have hsub : Prod.mk x ⁻¹' {p : ℝ × ℝ | α * p.1 + β * p.2 = γ} = {(γ - α * x) / β} := by
      ext y
      simp only [mem_preimage, mem_setOf_eq, mem_singleton_iff]
      constructor
      · intro h
        field_simp [hβ]
        linarith
      · intro h
        rw [h]
        field_simp [hβ]
        ring
    rw [hsub, Real.volume_singleton]
  simp_rw [hslice]
  exact lintegral_zero

private lemma volume_vertical_line_zero (c : ℝ) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = c} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = c} :=
    isClosed_eq continuous_fst continuous_const |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  have hslice : ∀ y : ℝ, volume ((fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = c}) = 0 := by
    intro y
    have hsub : (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = c} = {c} := by
      ext x; simp
    rw [hsub, Real.volume_singleton]
  simp_rw [hslice]
  exact lintegral_zero


private lemma chord_shift_zero {t x d : ℝ} (hd : d = t ∨ d = t - 2 * π) :
    chord t (x + d) = chord 0 x := by
  rcases hd with hd | hd
  · rw [hd]; simpa using chord_add_right 0 x t
  · rw [hd, ← chord_add_two_pi_right t (x + (t - 2 * π)),
      show x + (t - 2 * π) + 2 * π = x + t by ring]
    simpa using chord_add_right 0 x t

private lemma chord_shift_pair {t x y d1 d2 : ℝ}
    (hd1 : d1 = t ∨ d1 = t - 2 * π) (hd2 : d2 = t ∨ d2 = t - 2 * π) :
    chord (x + d1) (y + d2) = chord x y := by
  rcases hd1 with hd1 | hd1 <;> rcases hd2 with hd2 | hd2
  · rw [hd1, hd2]; exact chord_add_right x y t
  · rw [hd1, hd2, ← chord_add_two_pi_right (x + t) (y + (t - 2 * π)),
      show y + (t - 2 * π) + 2 * π = y + t by ring]
    exact chord_add_right x y t
  · rw [hd1, hd2, ← chord_add_two_pi_left (x + (t - 2 * π)) (y + t),
      show x + (t - 2 * π) + 2 * π = x + t by ring]
    exact chord_add_right x y t
  · rw [hd1, hd2]; exact chord_add_right x y (t - 2 * π)

private lemma event_shift {c : ℂ} {t x y d1 d2 : ℝ}
    (hd1 : d1 = t ∨ d1 = t - 2 * π) (hd2 : d2 = t ∨ d2 = t - 2 * π) :
    Event c ![t, x + d1, y + d2] ↔ Event c ![0, x, y] := by
  unfold Event
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [chord_shift_zero hd1, chord_shift_zero hd2, chord_shift_pair hd1 hd2]

private lemma volume_shift_slice {t : ℝ} {c : ℂ} (ht : t ∈ Ico 0 (2 * π)) :
    (volume : Measure (ℝ × ℝ))
      {p : ℝ × ℝ | p.1 ∈ Ico 0 (2 * π) ∧ p.2 ∈ Ico 0 (2 * π) ∧ Event c ![t, p.1, p.2]} =
    (volume : Measure (ℝ × ℝ))
      {p : ℝ × ℝ | p.1 ∈ Ico 0 (2 * π) ∧ p.2 ∈ Ico 0 (2 * π) ∧ Event c ![0, p.1, p.2]} := by
  let S_t : Set (ℝ × ℝ) := {p | p.1 ∈ Ico 0 (2 * π) ∧ p.2 ∈ Ico 0 (2 * π) ∧ Event c ![t, p.1, p.2]}
  let S_0 : Set (ℝ × ℝ) := {p | p.1 ∈ Ico 0 (2 * π) ∧ p.2 ∈ Ico 0 (2 * π) ∧ Event c ![0, p.1, p.2]}
  let I1 : Set ℝ := Ico 0 (2 * π - t)
  let I2 : Set ℝ := Ico (2 * π - t) (2 * π)
  let J1 : Set ℝ := Ico t (2 * π)
  let J2 : Set ℝ := Ico 0 t
  have hI_part : Ico 0 (2 * π) = I1 ∪ I2 := (Ico_union_Ico_eq_Ico (by linarith [ht.2]) (by linarith [ht.1])).symm
  have hJ_part : Ico 0 (2 * π) = J1 ∪ J2 := by
    rw [union_comm]; exact (Ico_union_Ico_eq_Ico ht.1 ht.2.le).symm
  have hI_disj : Disjoint I1 I2 :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have hJ_disj : Disjoint J1 J2 :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.1, h2.2]
  have hI1_sub : I1 ⊆ Ico 0 (2 * π) := fun x hx => ⟨hx.1, by linarith [hx.2, ht.1]⟩
  have hI2_sub : I2 ⊆ Ico 0 (2 * π) := fun x hx => ⟨by linarith [hx.1, ht.2], hx.2⟩
  have hJ1_sub : J1 ⊆ Ico 0 (2 * π) := fun x hx => ⟨by linarith [hx.1, ht.1], hx.2⟩
  have hJ2_sub : J2 ⊆ Ico 0 (2 * π) := fun x hx => ⟨hx.1, by linarith [hx.2, ht.2]⟩
  have hIJ1 : ∀ x, x ∈ I1 ↔ x + t ∈ J1 := fun x => by
    simp only [I1, J1, mem_Ico]; constructor <;> intro h <;> constructor <;> linarith
  have hIJ2 : ∀ x, x ∈ I2 ↔ x + (t - 2 * π) ∈ J2 := fun x => by
    simp only [I2, J2, mem_Ico]; constructor <;> intro h <;> constructor <;> linarith
  have hpiece : ∀ (A B C D : Set ℝ) (d1 d2 : ℝ),
      A ⊆ Ico 0 (2 * π) → B ⊆ Ico 0 (2 * π) → C ⊆ Ico 0 (2 * π) → D ⊆ Ico 0 (2 * π) →
      (∀ x, x ∈ A ↔ x + d1 ∈ C) → (∀ y, y ∈ B ↔ y + d2 ∈ D) →
      (d1 = t ∨ d1 = t - 2 * π) → (d2 = t ∨ d2 = t - 2 * π) →
      volume (S_t ∩ (C ×ˢ D)) = volume (S_0 ∩ (A ×ˢ B)) := by
    intro A B C D d1 d2 hAs hBs hCs hDs hAC hBD hd1 hd2
    have hpre : (fun p : ℝ × ℝ => p + (d1, d2)) ⁻¹' (S_t ∩ (C ×ˢ D)) = S_0 ∩ (A ×ˢ B) := by
      ext ⟨x, y⟩
      simp only [mem_preimage, mem_inter_iff, mem_prod, Prod.mk_add_mk, S_t, S_0, mem_setOf_eq]
      rw [event_shift hd1 hd2, ← hAC x, ← hBD y]
      constructor
      · rintro ⟨⟨_, _, hev⟩, hxA, hyB⟩
        exact ⟨⟨hAs hxA, hBs hyB, hev⟩, hxA, hyB⟩
      · rintro ⟨⟨_, _, hev⟩, hxA, hyB⟩
        exact ⟨⟨hCs ((hAC x).mp hxA), hDs ((hBD y).mp hyB), hev⟩, hxA, hyB⟩
    rw [← hpre, measure_preimage_add_right]
  have hsplit : ∀ (S : Set (ℝ × ℝ)) (U V : Set ℝ),
      S ⊆ (U ∪ V) ×ˢ (U ∪ V) → Disjoint U V → MeasurableSet U → MeasurableSet V →
      volume S = volume (S ∩ (U ×ˢ U)) + volume (S ∩ (U ×ˢ V)) +
        volume (S ∩ (V ×ˢ U)) + volume (S ∩ (V ×ˢ V)) := by
    intro S U V hS hUV hUm hVm
    have h1 : S = (S ∩ (U ×ˢ U) ∪ S ∩ (U ×ˢ V)) ∪ (S ∩ (V ×ˢ U) ∪ S ∩ (V ×ˢ V)) := by
      ext ⟨x, y⟩
      constructor
      · intro hx
        have hmem := hS hx
        rcases hmem.1 with hxU | hxV <;> rcases hmem.2 with hyU | hyV
        · exact Or.inl (Or.inl ⟨hx, hxU, hyU⟩)
        · exact Or.inl (Or.inr ⟨hx, hxU, hyV⟩)
        · exact Or.inr (Or.inl ⟨hx, hxV, hyU⟩)
        · exact Or.inr (Or.inr ⟨hx, hxV, hyV⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h
    have hdisj_row : Disjoint (S ∩ (U ×ˢ U) ∪ S ∩ (U ×ˢ V)) (S ∩ (V ×ˢ U) ∪ S ∩ (V ×ˢ V)) := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ (⟨_, hxU, _⟩ | ⟨_, hxU, _⟩) (⟨_, hxV, _⟩ | ⟨_, hxV, _⟩) <;>
        exact Set.disjoint_left.mp hUV hxU hxV
    have hdisj_1 : Disjoint (S ∩ (U ×ˢ U)) (S ∩ (U ×ˢ V)) := by
      rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨_, _, hyU⟩ ⟨_, _, hyV⟩
      exact Set.disjoint_left.mp hUV hyU hyV
    have hdisj_2 : Disjoint (S ∩ (V ×ˢ U)) (S ∩ (V ×ˢ V)) := by
      rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨_, _, hyU⟩ ⟨_, _, hyV⟩
      exact Set.disjoint_left.mp hUV hyU hyV
    have hS_meas_union : ∀ (A B : Set (ℝ × ℝ)), Disjoint A B →
        (∃ M : Set (ℝ × ℝ), MeasurableSet M ∧ A ⊆ M ∧ Disjoint M B) →
        volume (A ∪ B) = volume A + volume B := by
      intro A B _ ⟨M, hMm, hAM, hMB⟩
      have h1 : (A ∪ B) ∩ M = A := by
        ext p; simp only [mem_inter_iff, mem_union]
        constructor
        · rintro ⟨hA | hB, hM⟩
          · exact hA
          · exact (Set.disjoint_left.mp hMB hM hB).elim
        · intro hA; exact ⟨Or.inl hA, hAM hA⟩
      have h2 : (A ∪ B) \ M = B := by
        ext p; simp only [mem_diff, mem_union]
        constructor
        · rintro ⟨hA | hB, hnM⟩
          · exact (hnM (hAM hA)).elim
          · exact hB
        · intro hB; exact ⟨Or.inr hB, fun hM => Set.disjoint_left.mp hMB hM hB⟩
      rw [← measure_inter_add_diff (A ∪ B) hMm, h1, h2]
    conv_lhs => rw [h1]
    rw [hS_meas_union _ _ hdisj_row ⟨U ×ˢ univ, hUm.prod MeasurableSet.univ,
        union_subset (fun _ h => ⟨h.2.1, trivial⟩) (fun _ h => ⟨h.2.1, trivial⟩),
        Set.disjoint_left.mpr fun _ hM hR => by
          rcases hR with ⟨_, hxV, _⟩ | ⟨_, hxV, _⟩ <;> exact Set.disjoint_left.mp hUV hM.1 hxV⟩]
    rw [hS_meas_union _ _ hdisj_1 ⟨univ ×ˢ U, MeasurableSet.univ.prod hUm,
        fun _ h => ⟨trivial, h.2.2⟩,
        Set.disjoint_left.mpr fun _ hM hR => Set.disjoint_left.mp hUV hM.2 hR.2.2⟩]
    rw [hS_meas_union _ _ hdisj_2 ⟨univ ×ˢ U, MeasurableSet.univ.prod hUm,
        fun _ h => ⟨trivial, h.2.2⟩,
        Set.disjoint_left.mpr fun _ hM hR => Set.disjoint_left.mp hUV hM.2 hR.2.2⟩]
    ring
  have hSt_sub : S_t ⊆ (J1 ∪ J2) ×ˢ (J1 ∪ J2) := fun p hp => by
    rw [← hJ_part]; exact ⟨hp.1, hp.2.1⟩
  have hS0_sub : S_0 ⊆ (I1 ∪ I2) ×ˢ (I1 ∪ I2) := fun p hp => by
    rw [← hI_part]; exact ⟨hp.1, hp.2.1⟩
  rw [hsplit S_t J1 J2 hSt_sub hJ_disj measurableSet_Ico measurableSet_Ico,
    hsplit S_0 I1 I2 hS0_sub hI_disj measurableSet_Ico measurableSet_Ico,
    hpiece I1 I1 J1 J1 t t hI1_sub hI1_sub hJ1_sub hJ1_sub hIJ1 hIJ1 (Or.inl rfl) (Or.inl rfl),
    hpiece I1 I2 J1 J2 t (t - 2 * π) hI1_sub hI2_sub hJ1_sub hJ2_sub hIJ1 hIJ2 (Or.inl rfl) (Or.inr rfl),
    hpiece I2 I1 J2 J1 (t - 2 * π) t hI2_sub hI1_sub hJ2_sub hJ1_sub hIJ2 hIJ1 (Or.inr rfl) (Or.inl rfl),
    hpiece I2 I2 J2 J2 (t - 2 * π) (t - 2 * π) hI2_sub hI2_sub hJ2_sub hJ2_sub hIJ2 hIJ2 (Or.inr rfl) (Or.inr rfl)]



def sideEvent (c : ℂ) (x y z : ℝ) : Prop :=
  (x ≤ z ∧ y ≤ z → Holds c x y z) ∧
  (x ≤ y ∧ z ≤ y → Holds c x z y) ∧
  (y ≤ x ∧ z ≤ x → Holds c y z x)

private theorem holds_swap (c : ℂ) (x y z : ℝ) : Holds c x y z ↔ Holds c y x z := by
  simp [Holds, add_comm]

private theorem choose_event (c : ℂ) (x y z : ℝ) :
    (if x ≤ z ∧ y ≤ z then Holds c x y z else if x ≤ y then Holds c x z y else Holds c y z x)
      ↔ sideEvent c x y z := by
  unfold sideEvent
  split_ifs <;> grind [holds_swap]

theorem sideEvent_swap (c : ℂ) (x y z : ℝ) :
    sideEvent c x y z ↔ sideEvent c y x z := by
  unfold sideEvent
  grind [holds_swap]

theorem sideEvent_cycle (c : ℂ) (x y z : ℝ) :
    sideEvent c x y z ↔ sideEvent c y z x := by
  unfold sideEvent
  grind [holds_swap]

private theorem event_iff_sideEvent (c : ℂ) (θ : Fin 3 → ℝ) :
    Event c θ ↔ sideEvent c (chord (θ 0) (θ 1)) (chord (θ 0) (θ 2)) (chord (θ 1) (θ 2)) :=
  choose_event c _ _ _

private theorem measurable_holds {α : Type*} [MeasurableSpace α] (c : ℂ) {x y z : α → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    MeasurableSet {t | Holds c (x t) (y t) (z t)} := by
  unfold Holds
  apply measurableSet_le <;> fun_prop

theorem measurable_sideEvent {α : Type*} [MeasurableSpace α] (c : ℂ) {x y z : α → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    MeasurableSet {t | sideEvent c (x t) (y t) (z t)} := by
  unfold sideEvent
  apply MeasurableSet.inter
  · exact ((measurableSet_le hx hz).inter (measurableSet_le hy hz)).compl.union
      (measurable_holds c hx hy hz) |>.congr (by ext t; change (¬ (_ ∧ _) ∨ _) ↔ ((_ ∧ _) → _); tauto)
  apply MeasurableSet.inter
  · exact ((measurableSet_le hx hy).inter (measurableSet_le hz hy)).compl.union
      (measurable_holds c hx hz hy) |>.congr (by ext t; change (¬ (_ ∧ _) ∨ _) ↔ ((_ ∧ _) → _); tauto)
  · exact ((measurableSet_le hy hx).inter (measurableSet_le hz hx)).compl.union
      (measurable_holds c hy hz hx) |>.congr (by ext t; change (¬ (_ ∧ _) ∨ _) ↔ ((_ ∧ _) → _); tauto)

private theorem measurableSet_event (c : ℂ) : MeasurableSet {θ : Fin 3 → ℝ | Event c θ} := by
  simp only [event_iff_sideEvent]
  apply measurable_sideEvent <;> unfold chord <;> fun_prop

def unsortedEvent (c : ℂ) : Set (ℝ × ℝ) := {p | p ∈ angleDomain ∧
    sideEvent c (2 * sin p.1) (2 * sin (p.1+p.2)) (2 * sin p.2)}

theorem measurable_unsortedEvent (c : ℂ) : MeasurableSet (unsortedEvent c) := by
  apply MeasurableSet.inter
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt
        (measurable_fst.add measurable_snd) measurable_const))
  · apply measurable_sideEvent <;> fun_prop

theorem cube_volume_eq (c : ℂ) :
    (volume : Measure (Fin 3 → ℝ)) {θ | (∀ i, θ i ∈ Ico 0 (2 * π)) ∧ Event c θ}
      = ENNReal.ofReal (2*π) * (2 * (ENNReal.ofReal 4 * volume (unsortedEvent c))) := by
  let E : Set (Fin 3 → ℝ) := {θ | (∀ i, θ i ∈ Ico 0 (2 * π)) ∧ Event c θ}
  let E2 : Set (ℝ × ℝ) := {p | p.1 ∈ Ico 0 (2 * π) ∧ p.2 ∈ Ico 0 (2 * π) ∧ Event c ![0, p.1, p.2]}
  let W : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 2 * π ∧ Event c ![0, p.1, p.2]}
  have hE_meas : MeasurableSet E := by
    have hbox : MeasurableSet {θ : Fin 3 → ℝ | ∀ i, θ i ∈ Ico 0 (2 * π)} := by
      have : {θ : Fin 3 → ℝ | ∀ i, θ i ∈ Ico 0 (2 * π)} = ⋂ i : Fin 3, (fun θ : Fin 3 → ℝ => θ i) ⁻¹' Ico 0 (2 * π) := by
        ext θ; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (measurable_pi_apply i)
    exact hbox.inter (measurableSet_event c)
  -- Step A: volume E = ENNReal.ofReal (2 * π) * volume E2
  let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
  have he3_mp : MeasurePreserving e3 (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have h2 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
        ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
        ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
      (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
    exact h2.comp h1
  have hE_eq : volume E = ENNReal.ofReal (2 * π) * volume E2 := by
    have hmeas_img : MeasurableSet (e3 '' E) := e3.measurableSet_image.mpr hE_meas
    rw [← e3.preimage_image E, he3_mp.measure_preimage_equiv, Measure.prod_apply hmeas_img]
    have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' (e3 '' E)) =
        Set.indicator (Ico 0 (2 * π)) (fun _ => volume E2) t := by
      intro t
      have hpre_eq : Prod.mk t ⁻¹' (e3 '' E) =
          if t ∈ Ico 0 (2 * π) then
            {p : ℝ × ℝ | p.1 ∈ Ico 0 (2 * π) ∧ p.2 ∈ Ico 0 (2 * π) ∧ Event c ![t, p.1, p.2]}
          else ∅ := by
        ext ⟨u, v⟩
        have hmem_e3 : (t, (u, v)) ∈ e3 '' E ↔ ![t, u, v] ∈ E := by
          have hsym : e3.symm (t, (u, v)) = ![t, u, v] := by
            ext i
            fin_cases i <;> rfl
          constructor
          · rintro ⟨θ, hθ, hEq⟩
            have hθeq : θ = ![t, u, v] := by
              calc θ = e3.symm (e3 θ) := (e3.symm_apply_apply θ).symm
                _ = e3.symm (t, (u, v)) := by rw [hEq]
                _ = ![t, u, v] := hsym
            rwa [← hθeq]
          · intro hmem
            refine ⟨![t, u, v], hmem, ?_⟩
            rw [← hsym, e3.apply_symm_apply]
        simp only [mem_preimage, hmem_e3, E, mem_setOf_eq]
        by_cases ht : t ∈ Ico 0 (2 * π)
        · rw [if_pos ht]
          simp only [mem_setOf_eq]
          constructor
          · rintro ⟨hall, hev⟩
            exact ⟨by simpa using hall 1, by simpa using hall 2, hev⟩
          · rintro ⟨hu, hv, hev⟩
            refine ⟨fun i => ?_, hev⟩
            fin_cases i
            · simpa using ht
            · simpa using hu
            · simpa using hv
        · rw [if_neg ht]
          simp only [mem_empty_iff_false, iff_false]
          rintro ⟨hall, _⟩
          exact ht (by simpa using hall 0)
      rw [hpre_eq]
      by_cases ht : t ∈ Ico 0 (2 * π)
      · rw [if_pos ht, Set.indicator_of_mem ht]
        exact volume_shift_slice ht
      · rw [if_neg ht, Set.indicator_of_notMem ht, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm]

  -- Step B: volume E2 ≤ 2 * volume W
  have hE2_le : volume E2 ≤ 2 * volume W := by
    let L1 : Set (ℝ × ℝ) := {p | p.1 = 0}
    let L2 : Set (ℝ × ℝ) := {p | 0 * p.1 + 1 * p.2 = 0}
    let L3 : Set (ℝ × ℝ) := {p | 1 * p.1 + (-1 : ℝ) * p.2 = 0}
    have hcov : E2 ⊆ W ∪ Prod.swap '' W ∪ L1 ∪ L2 ∪ L3 := by
      rintro ⟨u, v⟩ ⟨hu, hv, hev⟩
      by_cases hu0 : u = 0
      · left; left; right; exact hu0
      by_cases hv0 : v = 0
      · left; right; simp [L2, hv0]
      by_cases huv : u = v
      · right; simp [L3, huv]
      left; left; left
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · left
        exact ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), hlt, hv.2, hev⟩
      · right
        refine ⟨(v, u), ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), hgt, hu.2, ?_⟩, rfl⟩
        rw [event_iff_sideEvent] at hev ⊢
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] at hev ⊢
        rw [chord_comm v u]
        exact (sideEvent_swap _ _ _ _).mp hev
    have hswap : volume (Prod.swap '' W) = volume W := by
      have hpre : Prod.swap '' W = (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) ⁻¹' W := by
        ext ⟨u, v⟩; simp [Prod.swap]; rfl
      rw [hpre, Measure.volume_eq_prod]
      have hmp : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
          ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
        Measure.measurePreserving_swap
      exact hmp.measure_preimage_equiv W
    have hL1 : volume L1 = 0 := volume_vertical_line_zero 0
    have hL2 : volume L2 = 0 := volume_line_zero (by norm_num)
    have hL3 : volume L3 = 0 := volume_line_zero (by norm_num)
    calc
      volume E2 ≤ volume (W ∪ Prod.swap '' W ∪ L1 ∪ L2 ∪ L3) := measure_mono hcov
      _ ≤ volume (W ∪ Prod.swap '' W ∪ L1 ∪ L2) + volume L3 := measure_union_le _ _
      _ ≤ volume (W ∪ Prod.swap '' W ∪ L1) + volume L2 + volume L3 := by gcongr; exact measure_union_le _ _
      _ ≤ volume (W ∪ Prod.swap '' W) + volume L1 + volume L2 + volume L3 := by gcongr; exact measure_union_le _ _
      _ ≤ volume W + volume (Prod.swap '' W) + volume L1 + volume L2 + volume L3 := by gcongr; exact measure_union_le _ _
      _ = 2 * volume W := by rw [hswap, hL1, hL2, hL3]; ring


  have hE2_ge : 2 * volume W ≤ volume E2 := by
    have hmW : MeasurableSet W := by
      apply MeasurableSet.inter (measurableSet_lt measurable_const measurable_fst)
      apply MeasurableSet.inter (measurableSet_lt measurable_fst measurable_snd)
      apply MeasurableSet.inter (measurableSet_lt measurable_snd measurable_const)
      exact (measurableSet_event c).preimage (by fun_prop)
    let Z := (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) ⁻¹' W
    have hZ : MeasurableSet Z := hmW.preimage MeasurableEquiv.prodComm.measurable
    have hvZ : volume Z = volume W := by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap.measure_preimage_equiv W
    have hdis : Disjoint W Z := by
      rw [Set.disjoint_left]
      rintro ⟨u,v⟩ hu hv
      change 0 < v ∧ v < u ∧ u < 2*π ∧ _ at hv
      exact (lt_asymm hu.2.1 hv.2.1)
    have hsub : W ∪ Z ⊆ E2 := by
      rintro ⟨u,v⟩ (⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩)
      · exact ⟨⟨h1.le,h2.trans h3⟩,⟨(h1.trans h2).le,h3⟩,h4⟩
      · refine ⟨⟨(h1.trans h2).le,h3⟩,⟨h1.le,h2.trans h3⟩,?_⟩
        rw [event_iff_sideEvent] at h4 ⊢
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] at h4 ⊢
        rw [chord_comm u v]
        exact (sideEvent_swap _ _ _ _).mp h4
    have h := measure_mono (μ := volume) hsub
    rwa [measure_union hdis hZ, hvZ, ← two_mul] at h
  -- Step C: W = ψ '' unsortedEvent c with ψ(A, B) = (2A, 2A + 2B), det = 4
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p => (2 * p.1, 2 * p.1 + 2 * p.2)
  have hW_eq_img : W = ψ '' unsortedEvent c := by
    ext ⟨u, v⟩

    constructor
    · rintro ⟨hu, huv, hv, hev⟩
      refine ⟨(u / 2, (v - u) / 2), ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩, ?_⟩
      · rw [event_iff_sideEvent] at hev
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, chord] at hev
        have hs1 : 0 < Real.sin (u / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hs2 : 0 < Real.sin ((v - u) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hs12 : 0 < Real.sin (v / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hc1 : 2 * |Real.sin ((0 - u) / 2)| = 2 * Real.sin (u / 2) := by
          rw [show (0 - u) / 2 = -(u / 2) by ring, Real.sin_neg, abs_neg, abs_of_pos hs1]
        have hc2 : 2 * |Real.sin ((0 - v) / 2)| = 2 * Real.sin (v / 2) := by
          rw [show (0 - v) / 2 = -(v / 2) by ring, Real.sin_neg, abs_neg, abs_of_pos hs12]
        have hc3 : 2 * |Real.sin ((u - v) / 2)| = 2 * Real.sin ((v - u) / 2) := by
          rw [show (u - v) / 2 = -((v - u) / 2) by ring, Real.sin_neg, abs_neg, abs_of_pos hs2]
        rw [hc1, hc2, hc3] at hev
        have hsum : u / 2 + (v - u) / 2 = v / 2 := by ring
        simpa only [hsum] using hev
      · ext <;> simp [ψ] <;> ring
    · rintro ⟨⟨A, B⟩, ⟨⟨hA, hB, hAB⟩, hev⟩, hEq⟩
      simp only [ψ, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rw [event_iff_sideEvent]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, chord]
      have hs1 : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
      have hs2 : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
      have hs12 : 0 < Real.sin (A + B) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hAB
      have hc1 : 2 * |Real.sin ((0 - 2 * A) / 2)| = 2 * Real.sin A := by
        rw [show (0 - 2 * A) / 2 = -A by ring, Real.sin_neg, abs_neg, abs_of_pos hs1]
      have hc2 : 2 * |Real.sin ((0 - (2 * A + 2 * B)) / 2)| = 2 * Real.sin (A + B) := by
        rw [show (0 - (2 * A + 2 * B)) / 2 = -(A + B) by ring, Real.sin_neg, abs_neg, abs_of_pos hs12]
      have hc3 : 2 * |Real.sin ((2 * A - (2 * A + 2 * B)) / 2)| = 2 * Real.sin B := by
        rw [show (2 * A - (2 * A + 2 * B)) / 2 = -B by ring, Real.sin_neg, abs_neg, abs_of_pos hs2]
      rw [hc1, hc2, hc3]
      exact hev
  have hW_vol : volume W = ENNReal.ofReal 4 * volume (unsortedEvent c) := by
    rw [hW_eq_img]
    let Lψ : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.prod
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hderiv : ∀ x ∈ unsortedEvent c, HasFDerivAt ψ Lψ x := by
      intro x _
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => 2 * p.1)
          ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul 2
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => 2 * p.1 + 2 * p.2)
          ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul 2).add
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul 2)
      exact h1.prodMk h2
    have hdet : ∀ x ∈ unsortedEvent c, |LinearMap.det Lψ.toLinearMap| = 4 := fun _ _ => by
      dsimp only [Lψ]; rw [det_prod_clm]; norm_num
    have hinj : InjOn ψ (unsortedEvent c) := fun x _ y _ h => by
      simp only [ψ, Prod.mk.injEq] at h; ext <;> linarith
    exact volume_image_eq_of_det_eq (measurable_unsortedEvent c) hderiv hdet hinj

  exact hE_eq.trans (by rw [le_antisymm hE2_le hE2_ge, hW_vol])

theorem prob_eq_unsorted_area (a b : ℝ) :
    OMA.S_mo_470136.prob a b = (2 / π^2) *
      (volume (unsortedEvent ((a : ℂ) + (b : ℂ) * Complex.I))).toReal := by
  unfold OMA.S_mo_470136.prob
  rw [cube_volume_eq]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*π),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 4), ENNReal.toReal_ofNat]
  field_simp [Real.pi_ne_zero]
  <;> ring

end
end MO470136
end

section
open Real Set MeasureTheory OMA.S_mo_470136
namespace MO470136
noncomputable section

def orderedEvent (c : ℂ) : Set (ℝ × ℝ) := {p | p ∈ sortedAngleDomain ∧
  Holds c (2 * sin p.1) (2 * sin p.2) (2 * sin (p.1+p.2))}

private theorem side_sort (c : ℂ) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    sideEvent c x y z ↔ Holds c x y z := by
  unfold sideEvent
  have comm (v w u : ℝ) : Holds c v w u ↔ Holds c w v u := by simp [Holds,add_comm]
  grind

theorem volume_unsorted_eq_six_ordered (c : ℂ) :
    volume (unsortedEvent c) = 6 * volume (orderedEvent c) := by
  let F (u v w : ℝ) := sideEvent c (2*sin u) (2*sin v) (2*sin w)
  have third (a b : ℝ) : sin (π-a-b) = sin (a+b) := by
    rw [show π-a-b = π-(a+b) by ring, sin_pi_sub]
  have input : {p : ℝ × ℝ | p ∈ angleDomain ∧ F p.1 p.2 (π-p.1-p.2)} = unsortedEvent c := by
    ext p
    simp only [Set.mem_setOf_eq, F, unsortedEvent, third]
    constructor <;> rintro ⟨hp,h⟩ <;> refine ⟨hp,?_⟩
    · exact ((sideEvent_cycle c _ _ _).trans ((sideEvent_swap c _ _ _).trans (sideEvent_cycle c _ _ _).symm)).mp h
    · exact ((sideEvent_cycle c _ _ _).trans ((sideEvent_swap c _ _ _).trans (sideEvent_cycle c _ _ _).symm)).mp h
  have output : {p : ℝ × ℝ | p ∈ sortedAngleDomain ∧ F p.1 p.2 (π-p.1-p.2)} = orderedEvent c := by
    ext p
    simp only [Set.mem_setOf_eq, F, orderedEvent, third]
    exact and_congr_right fun hp => side_sort c (by linarith [(sorted_sines hp).1]) (by linarith [(sorted_sines hp).2])
  rw [← input,← output]
  apply volume_sorted_factor
  · intro u v w; exact sideEvent_swap c _ _ _
  · intro u v w; exact sideEvent_cycle c _ _ _
  · rw [input]; exact measurable_unsortedEvent c

theorem prob_eq_ordered_area (a b : ℝ) :
    OMA.S_mo_470136.prob a b = (12 / π^2) *
      (volume (orderedEvent ((a : ℂ) + (b : ℂ) * Complex.I))).toReal := by
  rw [prob_eq_unsorted_area,volume_unsorted_eq_six_ordered,ENNReal.toReal_mul]
  norm_num
  ring

end
end MO470136
end

section
open Real Set MeasureTheory
open OMA.S_mo_470136
open scoped ENNReal ComplexConjugate

namespace MO470136
noncomputable section

/-- Amplitude relative to the middle side, with logarithmic side gap s. -/
def amp (a b s : ℝ) : ℝ :=
  ‖1 + Complex.exp ((-(a*s) : ℝ) - ((b*s : ℝ) : ℂ) * Complex.I)‖

def height (a b s : ℝ) : ℝ := Real.log (max 1 (amp a b s)) / a

theorem amp_cont (a b : ℝ) : Continuous (amp a b) := by unfold amp; fun_prop

theorem height_cont (a b : ℝ) : Continuous (height a b) := by
  unfold height
  exact ((continuous_const.max (amp_cont a b)).log (fun s => ne_of_gt
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).div_const _

theorem height_nonneg {a : ℝ} (ha : 0 < a) (b s : ℝ) : 0 ≤ height a b s :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) ha.le

theorem amp_le (a b s : ℝ) : amp a b s ≤ 1 + Real.exp (-(a*s)) := by
  unfold amp
  simpa [Complex.norm_exp] using norm_add_le (1 : ℂ)
    (Complex.exp ((-(a*s) : ℝ) - ((b*s : ℝ) : ℂ) * Complex.I))

theorem height_le_baseline {a : ℝ} (ha : 1 ≤ a) (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    height a b s ≤ Real.log (1 + Real.exp (-s)) := by
  have h0 : 0 < a := by linarith
  have he : Real.exp (-(a*s)) ≤ Real.exp (-s) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hs]
  have hm : max 1 (amp a b s) ≤ 1 + Real.exp (-s) :=
    max_le (by linarith [Real.exp_pos (-s)]) ((amp_le a b s).trans (by linarith))
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hm
  have hp : 0 ≤ Real.log (1+Real.exp (-s)) := Real.log_nonneg (by linarith [Real.exp_pos (-s)])
  rw [height, div_le_iff₀ h0]
  nlinarith [mul_nonneg hp (sub_nonneg.mpr ha)]

theorem height_integrable {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    IntegrableOn (height a b) (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono' (height_cont a b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (height_nonneg (by linarith : 0<a) b s)]
  apply (height_le_baseline ha b (le_of_lt hs)).trans
  have hb := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-s) by positivity)
  linarith

private theorem norm_cpow_pos (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ ((a : ℂ) + (b : ℂ)*Complex.I)‖ = Real.exp (Real.log x * a) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le,
    Complex.norm_exp]
  simp

private theorem cpow_ratio (a b : ℝ) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    let c : ℂ := (a : ℂ) + (b : ℂ)*Complex.I
    (x : ℂ)^c = (y : ℂ)^c * Complex.exp
      ((-(a*(Real.log y-Real.log x)) : ℝ) - ((b*(Real.log y-Real.log x) : ℝ) : ℂ)*Complex.I) := by
  dsimp only
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
      ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hy.le, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem holds_iff_amp (a b : ℝ) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Holds ((a : ℂ) + (b : ℂ)*Complex.I) x y z ↔
      Real.exp (a*(Real.log z-Real.log y)) ≤ amp a b (Real.log y-Real.log x) := by
  let c : ℂ := (a : ℂ)+(b : ℂ)*Complex.I
  have he : (x : ℂ)^c + (y : ℂ)^c = (y : ℂ)^c *
      (1 + Complex.exp ((-(a*(Real.log y-Real.log x)) : ℝ) -
         ((b*(Real.log y-Real.log x) : ℝ) : ℂ)*Complex.I)) := by
    calc
      _ = _ := congrArg (fun w => w + (y : ℂ)^c) (cpow_ratio a b hx hy)
      _ = _ := by ring
  change ‖(z : ℂ)^c‖ ≤ ‖(x : ℂ)^c+(y : ℂ)^c‖ ↔ _
  rw [he,norm_mul]
  dsimp only [c]
  rw [norm_cpow_pos a b hz,norm_cpow_pos a b hy]
  have hz' : Real.exp (Real.log z*a) =
      Real.exp (Real.log y*a) * Real.exp (a*(Real.log z-Real.log y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hz', mul_le_mul_iff_right₀ (Real.exp_pos _)]
  rfl

theorem holds_iff_height {a : ℝ} (ha : 0 < a) (b : ℝ) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hyz : y < z) :
    Holds ((a : ℂ) + (b : ℂ)*Complex.I) x y z ↔
      Real.log z-Real.log y ≤ height a b (Real.log y-Real.log x) := by
  rw [holds_iff_amp _ _ hx hy (hy.trans hyz), height, le_div_iff₀ ha, mul_comm _ a,
      Real.le_log_iff_exp_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  have h : 1 < Real.exp (a*(Real.log z - Real.log y)) := by
    rw [Real.one_lt_exp_iff]
    exact mul_pos ha (sub_pos.mpr (Real.log_lt_log hy hyz))
  exact ⟨fun h' => h'.trans (le_max_right _ _), fun h' => (le_max_iff.mp h').resolve_left (not_le.mpr h)⟩

/-- Subgraph in signed log coordinates. Side ties and graph endpoints have measure zero. -/
def logBand (a b : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun s => -height a b s) 0 (Ioi 0)

theorem logBand_volume {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    volume (logBand a b) = ENNReal.ofReal (∫ s in Ioi 0, height a b s) := by
  change (volume.prod volume) (regionBetween (fun s => -height a b s) 0 (Ioi 0)) = _
  simpa only [Pi.neg_def, Pi.zero_def, Pi.sub_apply, Pi.zero_apply, Pi.neg_apply, zero_sub, neg_neg] using volume_regionBetween_eq_integral (μ := (volume : Measure ℝ)) (height_integrable ha b).neg
    (integrableOn_zero (μ := (volume : Measure ℝ)) : IntegrableOn (0 : ℝ → ℝ) (Ioi 0) volume)
    measurableSet_Ioi (fun s _ => neg_nonpos.mpr (height_nonneg (by linarith : 0<a) b s))

end
end MO470136
end

section
open Real Set MeasureTheory
open scoped ENNReal
namespace MO470136
noncomputable section

def cutAngles (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ sortedAngleDomain ∧ 0 < (logSides p).1 ∧ (logSides p).2 < 0 ∧
       -(logSides p).2 ≤ height a b (logSides p).1}

def cutLog (a b : ℝ) : Set (ℝ × ℝ) :=
  {q | q ∈ logRegion ∧ 0 < q.1 ∧ q.2 < 0 ∧ -q.2 ≤ height a b q.1}

theorem cut_image (a b : ℝ) : logSides '' cutAngles a b = cutLog a b := by
  ext q
  constructor
  · rintro ⟨p,⟨hp,h1,h2,h3⟩,rfl⟩
    exact ⟨image_sortedAngleDomain ▸ (show logSides p ∈ logSides '' sortedAngleDomain from ⟨p,hp,rfl⟩),h1,h2,h3⟩
  · rintro ⟨hq,h1,h2,h3⟩
    rw [← image_sortedAngleDomain] at hq
    obtain ⟨p,hp,rfl⟩ := hq
    exact ⟨p,⟨hp,h1,h2,h3⟩,rfl⟩

theorem cut_measurable (a b : ℝ) : MeasurableSet (cutAngles a b) := by
  have hm : Measurable logSides := by unfold logSides; fun_prop
  have hD : MeasurableSet sortedAngleDomain := by
    unfold sortedAngleDomain angleDomain
    measurability
  unfold cutAngles
  exact hD.inter ((measurableSet_lt measurable_const hm.fst).inter
    ((measurableSet_lt hm.snd measurable_const).inter
    (measurableSet_le hm.snd.neg ((height_cont a b).measurable.comp hm.fst))))

private theorem graph_null (a b : ℝ) :
    volume {q : ℝ × ℝ | q.2 = -height a b q.1} = 0 := by
  have hm : MeasurableSet {q : ℝ × ℝ | q.2 = -height a b q.1} :=
    measurableSet_eq_fun measurable_snd ((height_cont a b).measurable.comp measurable_fst).neg
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply hm]
  have he (s : ℝ) : (Prod.mk s) ⁻¹' {q : ℝ × ℝ | q.2 = -height a b q.1}
      = {-height a b s} := rfl
  simp [he]

theorem cut_volume {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    volume (cutAngles a b) = ENNReal.ofReal (∫ s in Ioi 0, height a b s) := by
  rw [← volume_logSides_image (cut_measurable a b) (fun _ h => h.1.1), cut_image,
    ← logBand_volume ha b]
  apply le_antisymm
  · calc
      _ ≤ volume (logBand a b ∪ {q : ℝ × ℝ | q.2 = -height a b q.1}) := by
        apply measure_mono
        intro q h
        rcases h with ⟨_,hs,hv,hh⟩
        rcases hh.lt_or_eq with hh|hh
        · exact Or.inl ⟨hs,by linarith,hv⟩
        · exact Or.inr (by change q.2 = _; linarith)
      _ ≤ _ := (measure_union_le _ _).trans (by rw [graph_null,add_zero])
  · apply measure_mono
    intro q h
    rcases h with ⟨hs,hv,ht⟩
    change 0 < q.1 at hs
    change -height a b q.1 < q.2 at hv
    change q.2 < 0 at ht
    have he : -q.2 < log (1+exp (-q.1)) := lt_of_lt_of_le (by linarith) (height_le_baseline ha b hs.le)
    have htri := (Real.lt_log_iff_exp_lt (show 0 < 1+exp (-q.1) by positivity)).mp he
    exact ⟨⟨hs.le,ht.le,htri⟩,hs,ht,by linarith⟩

theorem cutAngles_iff {a b : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    p ∈ cutAngles a b ↔ p ∈ angleDomain ∧
      sin p.1 < sin p.2 ∧ sin p.2 < sin (p.1+p.2) ∧
      OMA.S_mo_470136.Holds ((a : ℂ)+(b:ℂ)*Complex.I)
        (2*sin p.1) (2*sin p.2) (2*sin (p.1+p.2)) := by
  by_cases hd : p ∈ angleDomain
  · obtain ⟨hp,hq,hsum⟩ := hd
    have h0 : 0 < sin p.1 := sin_pos_of_pos_of_lt_pi hp (by linarith)
    have h1 : 0 < sin p.2 := sin_pos_of_pos_of_lt_pi hq (by linarith)
    have h2 : 0 < sin (p.1+p.2) := sin_pos_of_pos_of_lt_pi (by linarith) hsum
    have hs : 0 < (logSides p).1 ↔ sin p.1 < sin p.2 := by
      dsimp [logSides]; rw [sub_pos, Real.log_lt_log_iff h0 h1]
    have ht : (logSides p).2 < 0 ↔ sin p.2 < sin (p.1+p.2) := by
      dsimp [logSides]; rw [sub_neg, Real.log_lt_log_iff h1 h2]
    have he (hh : sin p.2 < sin (p.1+p.2)) :
        OMA.S_mo_470136.Holds ((a : ℂ)+(b:ℂ)*Complex.I)
          (2*sin p.1) (2*sin p.2) (2*sin (p.1+p.2)) ↔
        -(logSides p).2 ≤ height a b (logSides p).1 := by
      rw [holds_iff_height ha b (by positivity) (by positivity) (by linarith)]
      simp only [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) h0.ne',
        Real.log_mul (by norm_num : (2:ℝ) ≠ 0) h1.ne',
        Real.log_mul (by norm_num : (2:ℝ) ≠ 0) h2.ne', add_sub_add_left_eq_sub, logSides, neg_sub]
    constructor
    · rintro ⟨_,hS,hT,hH⟩
      exact ⟨⟨hp,hq,hsum⟩, hs.mp hS, ht.mp hT, (he (ht.mp hT)).mpr hH⟩
    · rintro ⟨_,hS,hT,hH⟩
      have hc := (sin_le_triangle_iff hq (show 0 < π-(p.1+p.2) by linarith) (by linarith)).mp
        (show sin p.2 ≤ sin (π-(p.1+p.2)) by rw [sin_pi_sub]; exact hT.le)
      exact ⟨⟨⟨hp,hq,hsum⟩,(sin_le_triangle_iff hp hq hsum).mp hS.le,by linarith⟩,
        hs.mpr hS, ht.mpr hT, (he hT).mp hH⟩
  · exact ⟨fun h => (hd h.1.1).elim, fun h => (hd h.1).elim⟩

end
end MO470136
end

section
open Real MeasureTheory Set Filter
open scoped Topology

namespace MO470136

noncomputable def wave (s θ : ℝ) : ℝ :=
  Real.log (max 1 ‖1 + (Real.exp (-s) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖)

theorem wave_continuous : Continuous (fun p : ℝ × ℝ => wave p.1 p.2) := by
  unfold wave
  apply Continuous.log
  · fun_prop
  · intro x
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem wave_periodic (s : ℝ) : Function.Periodic (wave s) (2*Real.pi) := by
  intro θ
  unfold wave
  push_cast
  rw [show ((θ : ℂ) + 2 * (Real.pi : ℂ)) * Complex.I =
    θ * Complex.I + 2 * Real.pi * Complex.I by ring, Complex.exp_periodic]

theorem wave_nonneg (s θ : ℝ) : 0 ≤ wave s θ :=
  Real.log_nonneg (le_max_left _ _)

theorem wave_le (s θ : ℝ) : wave s θ ≤ Real.exp (-s) := by
  unfold wave
  set w := (Real.exp (-s) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw : ‖w‖ = Real.exp (-s) := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 : max 1 ‖(1 : ℂ) + w‖ ≤ 1 + Real.exp (-s) := by
    apply max_le
    · linarith [Real.exp_pos (-s)]
    · simpa [hw] using norm_add_le (1:ℂ) w
  have hp : 0 < max 1 ‖(1 : ℂ) + w‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  linarith [Real.log_le_sub_one_of_pos hp]

private theorem log_gap {a b : ℝ} (hb : 1 ≤ b) (hab : b ≤ a) :
    Real.log a - Real.log b ≤ a-b := by
  have hbp : 0 < b := by linarith
  have hap : 0 < a := by linarith
  rw [← Real.log_div hap.ne' hbp.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hap hbp)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hbp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb)]

private theorem logmax_lip (a b : ℝ) :
    |Real.log (max 1 a) - Real.log (max 1 b)| ≤ |a-b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this b a (le_of_not_ge h)
  have h' : max 1 b ≤ max 1 a := max_le_max_left 1 h
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h')), abs_of_nonneg (sub_nonneg.mpr h)]
  apply (log_gap (le_max_left _ _) h').trans
  rcases le_total a 1 with ha|ha
  · rw [max_eq_left ha, max_eq_left (h.trans ha)]
    linarith
  · rw [max_eq_right ha]
    linarith [le_max_right (1:ℝ) b]

theorem wave_radial (s z θ : ℝ) : |wave s θ-wave z θ| ≤ |Real.exp (-s)-Real.exp (-z)| := by
  unfold wave
  apply (logmax_lip _ _).trans
  apply (abs_norm_sub_norm_le _ _).trans
  rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem wave_int (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ) :
    IntegrableOn (fun s => wave s (f s)) (Ioi a) := by
  apply (integrableOn_exp_neg_Ioi a).mono'
  · exact (wave_continuous.comp (continuous_id.prodMk hf)).aestronglyMeasurable
  · filter_upwards with s
    simpa [Real.norm_eq_abs, abs_of_nonneg (wave_nonneg _ _)] using wave_le s (f s)


noncomputable def oscillation (t u : ℝ) : ℝ :=
  ∫ s in Ioi 0, wave s (t*s+u)

private theorem integral_shift (f : ℝ → ℝ) (d : ℝ) :
    (∫ s in Ioi (0:ℝ), f (s+d)) = ∫ s in Ioi d, f s := by
  have h : (fun x : ℝ => x+d) ⁻¹' Ioi d = Ioi 0 := by
    ext x
    change (d < x+d) ↔ (0 < x)
    constructor <;> intro hx <;> linarith
  rw [← h]
  exact (measurePreserving_add_right volume d).setIntegral_preimage_emb
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding f _

theorem oscillation_shift (t d : ℝ) (hd : 0 ≤ d) :
    |oscillation t (t*d)-oscillation t 0| ≤ 2*d := by
  let f := fun s : ℝ => wave s (t*s)
  let g := fun s : ℝ => wave s (t*(s+d))
  have hf : IntegrableOn f (Ioi 0) := wave_int _ (by fun_prop) _
  have hg : IntegrableOn g (Ioi 0) := wave_int _ (by fun_prop) _
  have hg' : IntegrableOn (fun s : ℝ => f (s+d)) (Ioi 0) := by
    apply (integrableOn_exp_neg_Ioi 0).mono'
    · exact (wave_continuous.comp (by fun_prop : Continuous (fun s : ℝ => (s+d,t*(s+d))))).aestronglyMeasurable
    · filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (wave_nonneg _ _)]
      apply (wave_le _ _).trans
      apply Real.exp_le_exp.mpr
      linarith
  have hrad : |(∫ s in Ioi (0:ℝ), g s) - ∫ s in Ioi (0:ℝ), f (s+d)| ≤ d := by
    rw [← integral_sub hg hg']
    calc
      _ ≤ ∫ s in Ioi (0:ℝ), |g s-f (s+d)| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioi (0:ℝ), Real.exp (-s)*d := by
        apply integral_mono_ae (hg.sub hg').abs ((integrableOn_exp_neg_Ioi 0).mul_const d)
        filter_upwards with s
        have h1 : Real.exp (-(s+d)) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
        calc
          _ ≤ |Real.exp (-s)-Real.exp (-(s+d))| := wave_radial _ _ _
          _ = Real.exp (-s)*(1-Real.exp (-d)) := by
            rw [abs_of_nonneg (sub_nonneg.mpr h1), neg_add_rev, Real.exp_add]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-d)]) (Real.exp_pos _).le
      _ = d := by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  have htail : |(∫ s in Ioi (0:ℝ), f s) - ∫ s in Ioi d, f s| ≤ d := by
    rw [intervalIntegral.integral_Ioi_sub_Ioi hf hd, intervalIntegral.integral_of_le hd,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s _ => wave_nonneg _ _)]
    calc
      _ ≤ ∫ s in Ioc (0:ℝ) d, (1:ℝ) := by
        apply setIntegral_mono_on (hf.mono_set fun _ hs => hs.1) (by simp) measurableSet_Ioc
        intro s hs
        exact (wave_le _ _).trans (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
      _ = d := by simp [Real.volume_real_Ioc_of_le hd]
  rw [integral_shift] at hrad
  have hg0 : oscillation t (t*d) = ∫ s in Ioi (0:ℝ), g s := by
    simp [oscillation,g,mul_add]
  have hf0 : oscillation t 0 = ∫ s in Ioi (0:ℝ), f s := by simp [oscillation,f]
  rw [hg0,hf0]
  linarith [abs_sub_le (∫ s in Ioi (0:ℝ), g s) (∫ s in Ioi d, f s) (∫ s in Ioi (0:ℝ), f s),
    abs_sub_comm (∫ s in Ioi d, f s) (∫ s in Ioi (0:ℝ), f s)]

noncomputable def kernel (s θ : ℝ) : ℝ :=
  Real.log (max 1 ‖1 + Complex.exp ((-s : ℂ) + (θ : ℂ) * Complex.I)‖)

theorem kernel_eq_wave (s θ : ℝ) : kernel s θ = wave s θ := by
  simp only [kernel, wave, Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg]

theorem kernel_neg (s θ : ℝ) : kernel s (-θ) = kernel s θ := by
  unfold kernel
  congr 2
  let z : ℂ := 1 + Complex.exp ((-s : ℂ) + (θ : ℂ)*Complex.I)
  have h : starRingEnd ℂ z = 1 + Complex.exp ((-s : ℂ) + ((-θ : ℝ) : ℂ)*Complex.I) := by
    simp [z, ← Complex.exp_conj]
  rw [← h]
  exact Complex.norm_conj z
noncomputable def meanIntegral : ℝ :=
  ∫ s in Ioi (0:ℝ), (2*Real.pi)⁻¹*(∫ θ in (0:ℝ)..(2*Real.pi), kernel s θ)

private theorem periodic_mean (s t : ℝ) :
    (∫ u in Ioc (0:ℝ) (2*Real.pi), wave s (t*s+u)) =
      ∫ θ in (0:ℝ)..(2*Real.pi), wave s θ := by
  rw [← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  rw [intervalIntegral.integral_comp_add_left]
  simpa [add_comm] using (wave_periodic s).intervalIntegral_add_eq (t*s) 0

theorem oscillation_error {t : ℝ} (ht : 0 < t) :
    |(∫ s in Ioi (0:ℝ), kernel s (t*s)) - meanIntegral| ≤ 4*Real.pi/t := by
  set T := 2*Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let U : Measure ℝ := volume.restrict (Ioc 0 T)
  let S : Measure ℝ := volume.restrict (Ioi 0)
  let : IsFiniteMeasure U := ⟨by simp [U]⟩
  let h : ℝ × ℝ → ℝ := fun p => wave p.1 (t*p.1+p.2)
  have hprod : Integrable h (S.prod U) := by
    apply ((integrableOn_exp_neg_Ioi 0).comp_fst U).mono'
    · exact (wave_continuous.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1,t*p.1+p.2)))).aestronglyMeasurable
    · filter_upwards with p
      simpa [h,Real.norm_eq_abs,abs_of_nonneg (wave_nonneg _ _)] using wave_le p.1 (t*p.1+p.2)
  have hosc : Integrable (oscillation t) U := hprod.integral_prod_right
  have havg : T*meanIntegral = ∫ u, oscillation t u ∂U := by
    rw [show (∫ u, oscillation t u ∂U) = ∫ s, ∫ u, wave s (t*s+u) ∂U ∂S from
      (integral_integral_swap (f:=fun s u => wave s (t*s+u)) hprod).symm]
    change T*(∫ s in Ioi (0:ℝ), T⁻¹* (∫ u in (0:ℝ)..T, kernel s u)) = _
    simp_rw [kernel_eq_wave]
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => (periodic_mean s t).symm)
  have htvol : U.real univ = T := by simp [U, Real.volume_real_Ioc_of_le hT.le]
  have hconst : (∫ _ : ℝ, oscillation t 0 ∂U) = T * oscillation t 0 := by
    rw [integral_const, smul_eq_mul, htvol]
  have H : |T*(oscillation t 0-meanIntegral)| ≤ T*(2*T/t) := by
    rw [mul_sub, ←hconst, havg, ←integral_sub (integrable_const _) hosc]
    calc
      _ ≤ ∫ u, |oscillation t 0-oscillation t u| ∂U := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, 2*T/t ∂U := by
        apply integral_mono_ae ((integrable_const _).sub hosc).abs (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hd : 0 ≤ u/t := div_nonneg hu.1.le ht.le
        have hbound := oscillation_shift t (u/t) hd
        rw [mul_div_cancel₀ u ht.ne'] at hbound
        change |oscillation t 0 - oscillation t u| ≤ _
        rw [abs_sub_comm]
        apply hbound.trans
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith [hu.2]) ht.le
      _ = _ := by rw [integral_const, smul_eq_mul, htvol]
  rw [abs_mul,abs_of_pos hT] at H
  have he := (mul_le_mul_iff_right₀ hT).mp H
  simpa only [oscillation, add_zero, ← kernel_eq_wave, T, show 2*(2*Real.pi)=4*Real.pi by ring] using he

theorem kernel_high_frequency :
    Tendsto (fun t : ℝ => ∫ s in Ioi (0:ℝ), kernel s (t*s)) atTop (𝓝 meanIntegral) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (max 0 (4*Real.pi/ε))] with t ht
  have h₁ : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have h₂ : 4*Real.pi/ε < t := lt_of_le_of_lt (le_max_right _ _) ht
  rw [Real.dist_eq]
  apply (oscillation_error h₁).trans_lt
  apply (div_lt_iff₀ h₁).mpr
  simpa [mul_comm] using (div_lt_iff₀ hε).mp h₂

end MO470136
end

section
open Real Set Filter MeasureTheory
open scoped Topology
namespace MO470136
noncomputable section

private theorem tie_volume :
    volume {p : ℝ × ℝ | p.2 = p.1 ∨ p.2 = (π-p.1)/2} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 = p.1 ∨ p.2 = (π-p.1)/2} :=
    (isClosed_eq continuous_snd continuous_fst).measurableSet.union
    ((isClosed_eq continuous_snd (by fun_prop)).measurableSet)
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have hf (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = p.1 ∨ p.2 = (π-p.1)/2} =
      {x} ∪ {(π-x)/2} := by rfl
  have hn (x : ℝ) : volume ({x} ∪ {(π-x)/2} : Set ℝ) = 0 := by
    exact le_antisymm ((measure_union_le _ _).trans (by simp)) zero_le
  simp only [hf, hn, lintegral_zero]

theorem ordered_volume_eq_cut {a : ℝ} (ha : 0<a) (b : ℝ) :
    volume (orderedEvent ((a:ℂ)+(b:ℂ)*Complex.I)) = volume (cutAngles a b) := by
  apply le_antisymm
  · calc
      _ ≤ volume (cutAngles a b ∪ {p : ℝ × ℝ | p.2 = p.1 ∨ p.2 = (π-p.1)/2}) := by
        apply measure_mono
        intro p hp
        obtain ⟨hs, hh⟩ := hp
        have hsin := sorted_sines hs
        obtain ⟨⟨hp,hq,hsum⟩,hab,hbc⟩ := hs
        rcases hsin.1.lt_or_eq with hs₁|he₁
        · rcases hsin.2.lt_or_eq with hs₂|he₂
          · exact Or.inl ((cutAngles_iff ha p).mpr ⟨⟨hp,hq,hsum⟩,hs₁,hs₂,hh⟩)
          · apply Or.inr
            right
            have hc : 0 < π-(p.1+p.2) := by linarith
            have hsin' : sin (π-(p.1+p.2)) ≤ sin p.2 := by rw [sin_pi_sub,he₂]
            have hle := (sin_le_triangle_iff hc hq (by linarith)).mp hsin'
            linarith
        · apply Or.inr
          left
          have hle := (sin_le_triangle_iff hq hp (by linarith)).mp he₁.ge
          exact le_antisymm hle hab
      _ ≤ _ := (measure_union_le _ _).trans (by rw [tie_volume,add_zero])
  · apply measure_mono
    intro p h
    exact ⟨h.1,((cutAngles_iff ha p).mp h).2.2.2⟩

theorem height_eq_kernel (a b s : ℝ) : height a b s = kernel (a*s) (b*s) / a := by
  rw [← kernel_neg]
  simp only [height,amp,kernel,Complex.ofReal_neg,sub_eq_add_neg,neg_mul]

theorem prob_integral {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    OMA.S_mo_470136.prob a b = (12 / (π^2*a^2)) *
      ∫ s in Ioi (0:ℝ), kernel s ((b/a)*s) := by
  have ha' : 0<a := by linarith
  rw [prob_eq_ordered_area, ordered_volume_eq_cut ha', cut_volume ha,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi (fun s _ => height_nonneg ha' b s))]
  let f (s : ℝ) := kernel s ((b/a)*s)
  have he (s : ℝ) : height a b s = a⁻¹ * f (a*s) := by
    rw [height_eq_kernel]
    dsimp [f]
    rw [show b/a*(a*s)=b*s by field_simp]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_comp_mul_left_Ioi f 0 ha',mul_zero,smul_eq_mul]
  dsimp [f]
  ring

theorem prob_high_frequency {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (OMA.S_mo_470136.prob a) atTop (𝓝 ((12/(π^2*a^2))*meanIntegral)) := by
  have ha' : 0<a := by linarith
  have hfreq : Tendsto (fun b : ℝ => b/a) atTop atTop := tendsto_id.atTop_div_const ha'
  rw [show OMA.S_mo_470136.prob a = (fun b : ℝ => (12 / (π^2*a^2)) * ∫ s in Ioi (0:ℝ), kernel s ((b/a)*s)) from funext (prob_integral ha)]
  simpa only [Function.comp_def] using
    (kernel_high_frequency.comp hfreq).const_mul (12/(π^2*a^2))

theorem prob_frequency_error {a b : ℝ} (ha : 1 ≤ a) (hb : 0<b) :
    |OMA.S_mo_470136.prob a b - (12/(π^2*a^2))*meanIntegral| ≤ 48/(π*a*b) := by
  have ha' : 0<a := by linarith
  rw [prob_integral ha, ←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 12/(π^2*a^2))]
  calc
    _ ≤ (12/(π^2*a^2))*(4*π/(b/a)) :=
      mul_le_mul_of_nonneg_left (oscillation_error (div_pos hb ha')) (by positivity)
    _ = _ := by field_simp; ring

end
end MO470136
end

section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology

namespace MO470136

noncomputable section

theorem circle_prob_le_one (a b : ℝ) : OMA.S_mo_470136.prob a b ≤ 1 := by
  let box : Set (Fin 3 → ℝ) := Set.pi univ (fun _ => Ico (0:ℝ) (2*π))
  have pos : 0 < 2*π := by positivity
  have hvol : (volume box).toReal = (2*π)^3 := by
    rw [Real.volume_pi_Ico_toReal (a := fun _ : Fin 3 => 0) (b := fun _ => 2*π) (fun _ => pos.le)]
    simp
  have fin : volume box ≠ ⊤ := by
    intro h
    rw [h,ENNReal.toReal_top] at hvol
    exact (pow_pos pos 3).ne' hvol.symm
  unfold OMA.S_mo_470136.prob
  apply (div_le_one (pow_pos pos _)).mpr
  rw [← hvol]
  apply ENNReal.toReal_mono fin (measure_mono ?_)
  intro p hp i _
  exact hp.1 i

private theorem wave_at_zero (s : ℝ) : wave s 0 = Real.log (1+Real.exp (-s)) := by
  have h₁ : ‖(1:ℂ)+(Real.exp (-s) : ℂ)‖ = 1+Real.exp (-s) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simp only [wave,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,h₁,
    max_eq_right (show 1 ≤ 1+Real.exp (-s) by linarith [Real.exp_pos (-s)])]

private theorem wave_at_pi {s : ℝ} (hs : 0 ≤ s) : wave s π = 0 := by
  have e := Real.exp_le_one_iff.mpr (show -s≤0 by linarith)
  have h₁ : ‖(1:ℂ)-(Real.exp (-s) : ℂ)‖ = 1-Real.exp (-s) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  simp only [wave,Complex.exp_pi_mul_I,mul_neg_one,← sub_eq_add_neg,h₁]
  rw [max_eq_left (by linarith [Real.exp_pos (-s)]),Real.log_one]

private theorem wave_le_unphased (s θ : ℝ) : wave s θ ≤ wave s 0 := by
  rw [wave_at_zero]
  unfold wave
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  apply max_le (by linarith [Real.exp_pos (-s)])
  exact (norm_add_le _ _).trans_eq (by simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Complex.norm_exp_ofReal_mul_I, mul_one])

theorem kernel_integral_lt_zero_phase {t : ℝ} (ht : 0<t) :
    (∫ s in Ioi (0:ℝ), kernel s (t*s)) < ∫ s in Ioi (0:ℝ), kernel s 0 := by
  simp_rw [kernel_eq_wave]
  let g := fun s : ℝ => wave s 0 - wave s (t*s)
  have cg : Continuous g := (wave_continuous.comp (by fun_prop : Continuous fun s : ℝ => (s,(0:ℝ)))).sub
    (wave_continuous.comp (by fun_prop : Continuous fun s : ℝ => (s,t*s)))
  have ig := (wave_int (fun _ => 0) continuous_const 0).sub (wave_int (fun s => t*s) (by fun_prop) 0)
  have hn : ∀ s, 0 ≤ g s := fun s => sub_nonneg.mpr (wave_le_unphased s (t*s))
  have hs : 0 < π/t := div_pos Real.pi_pos ht
  have hpt : 0 < g (π/t) := by
    dsimp [g]
    rw [mul_div_cancel₀ π ht.ne',wave_at_pi hs.le,sub_zero,wave_at_zero]
    exact Real.log_pos (by linarith [Real.exp_pos (-(π/t))])
  have ho : IsOpen (Function.support g ∩ Ioi 0) := cg.isOpen_support.inter isOpen_Ioi
  have hp := (setIntegral_pos_iff_support_of_nonneg_ae (f := g) (ae_of_all _ hn) ig).2
    (ho.measure_pos volume ⟨π/t,hpt.ne',hs⟩)
  rwa [show (∫ s in Ioi 0, g s) = _ from integral_sub (wave_int (fun _ => 0) continuous_const 0)
    (wave_int (fun s => t*s) (by fun_prop) 0),sub_pos] at hp

theorem prob_strict
    {a b : ℝ} (ha : 1≤a) (hb : 0<b) : OMA.S_mo_470136.prob a b < 1/a^2 := by
  have hap : 0<a := by linarith
  have norm := circle_prob_le_one 1 0
  rw [prob_integral (le_refl 1) 0] at norm
  simp only [one_pow,mul_one,zero_div,zero_mul] at norm
  have hh := kernel_integral_lt_zero_phase (div_pos hb hap)
  rw [prob_integral ha b]
  calc
    _ < (12/(π^2*a^2))*(∫ s in Ioi (0:ℝ), kernel s 0) := mul_lt_mul_of_pos_left hh (by positivity)
    _ = ((12/π^2)*(∫ s in Ioi (0:ℝ), kernel s 0))/a^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right norm (sq_nonneg a)

end
end MO470136

theorem OMA.solution : type_of% @OMA.S_mo_470136.main := by
  intro a b ha hb
  exact MO470136.prob_strict ha hb
end

section
open Real Set Filter MeasureTheory
open scoped Topology

namespace MO470136

noncomputable def chord (θ : ℝ) : ℝ := ‖circleMap 0 1 θ - 1‖

private theorem scaled_posLog {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    Real.log r + Real.posLog (r⁻¹*x) = Real.log (max r x) := by
  rw [Real.posLog_eq_log_max_one (mul_nonneg (inv_nonneg.mpr hr.le) hx),
    ← Real.log_mul hr.ne' (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))),
    mul_max_of_nonneg _ _ hr.le, mul_one, ←mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem kernel_angular_jensen (s : ℝ) :
    (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, kernel s θ) =
    (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, Real.log (max (Real.exp (-s)) (chord θ))) := by
  let r := Real.exp (-s)
  have h : Meromorphic (fun z : ℂ => 1+z) := by intro z; fun_prop
  have h₁ := congrFun (ValueDistribution.circleAverage_circleAverage_eq_proximity_top h) r
  rw [ValueDistribution.proximity_top] at h₁
  have hh (a : ℂ) : (fun z : ℂ => Real.log ‖1+z-a‖) = (fun z => Real.log ‖z-(a-1)‖) := by
    ext z
    congr 2
    ring
  have hinner (a : ℂ) : Real.circleAverage (fun z : ℂ => Real.log ‖1+z-a‖) 0 r =
      Real.log (max r ‖a-1‖) := by
    rw [hh, circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (R:=r) (Real.exp_pos (-s)).ne']
    simpa only [zero_sub,norm_neg] using scaled_posLog (Real.exp_pos (-s)) (norm_nonneg (a-1))
  change Real.circleAverage (fun a : ℂ => Real.circleAverage (fun z : ℂ => Real.log ‖1+z-a‖) 0 r) 0 1 =
    Real.circleAverage (fun z : ℂ => Real.posLog ‖1+z‖) 0 r at h₁
  simp_rw [hinner] at h₁
  simpa only [Real.circleAverage_def, smul_eq_mul, chord, circleMap_zero, r,
    Real.posLog_eq_log_max_one (norm_nonneg _), kernel_eq_wave, wave, Complex.ofReal_one,
    one_mul] using h₁.symm

theorem chord_eq_sin (θ : ℝ) : chord θ = 2*|Real.sin (θ/2)| := by
  unfold chord
  simp only [circleMap_zero, Complex.ofReal_one, one_mul]
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]

private theorem tent (a : ℝ) :
    (∫ s in Ioi (0:ℝ), max 0 (a-s)) = (max 0 a)^2/2 := by
  set b := max 0 a
  have hb : 0 ≤ b := le_max_left _ _
  calc
    _ = ∫ s in Ioi (0:ℝ), (Ioc 0 b).indicator (fun x => b-x) s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change 0 < s at hs
      by_cases h : s ≤ b
      · rw [indicator_of_mem (show s ∈ Ioc 0 b from ⟨hs,h⟩)]
        have ha : 0 < a := by by_contra! hh; simp [b,max_eq_left hh] at h; linarith
        simp [b,max_eq_right ha.le, max_eq_right (by simpa [b,max_eq_right ha.le] using sub_nonneg.mpr h : 0 ≤ a-s)]
      · rw [indicator_of_notMem (show s ∉ Ioc 0 b from fun h' => h h'.2)]
        exact max_eq_left (by linarith [le_max_right 0 a])
    _ = ∫ s in Ioc 0 b, b-s := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (fun _ h => h.1)]
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_sub
        (f := fun _ : ℝ => b) (g := fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      simp [smul_eq_mul]
      ring

private theorem chord_log_int :
    IntegrableOn (fun φ => Real.log (chord φ)) (Ioc 0 (2*Real.pi)) := by
  exact (circleIntegrable_log_norm_sub_const (c:=0) (a:=(1:ℂ)) 1).1

private theorem chord_log_zero :
    (∫ φ in Ioc 0 (2*Real.pi), Real.log (chord φ)) = 0 := by
  have hh := circleAverage_log_norm_sub_const_eq_posLog (a:=(1:ℂ))
  simp only [Real.circleAverage_def, norm_one, Real.posLog_one, smul_eq_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le] at hh
  exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero Real.two_pi_pos.ne')

private theorem chord_pos_ae :
    ∀ᵐ φ ∂volume.restrict (Ioc 0 (2*Real.pi)), 0 < chord φ := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) (2*Real.pi)] with φ hφ h
  have hp : 0 < Real.sin (φ/2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [h.1]) (by linarith [lt_of_le_of_ne h.2 hφ])
  rw [chord_eq_sin,abs_of_pos hp]
  positivity

private noncomputable def excess (s θ : ℝ) : ℝ := max 0 (-Real.log (chord θ)-s)

private theorem excess_eq (s : ℝ) {θ : ℝ} (hc : 0 < chord θ) :
    excess s θ = Real.log (max (Real.exp (-s)) (chord θ))-Real.log (chord θ) := by
  unfold excess
  rcases le_total (Real.exp (-s)) (chord θ) with h|h
  · rw [max_eq_right h,sub_self,max_eq_left]
    linarith [Real.log_le_log (Real.exp_pos _) h,Real.log_exp (-s)]
  · rw [max_eq_left h,Real.log_exp,max_eq_right]
    · ring
    · linarith [Real.log_le_log hc h,Real.log_exp (-s)]

private theorem excess_int (s : ℝ) :
    IntegrableOn (excess s) (Ioc 0 (2*Real.pi)) := by
  exact (integrable_const 0).sup (chord_log_int.neg.sub (integrable_const s))

private theorem excess_angle (s : ℝ) :
    (∫ θ in Ioc 0 (2*Real.pi), excess s θ) = ∫ θ in Ioc 0 (2*Real.pi), kernel s θ := by
  let F := fun θ => Real.log (max (Real.exp (-s)) (chord θ))
  have hF : Continuous F := by
    apply Continuous.log
    · unfold chord
      fun_prop
    · intro x
      exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _))
  calc
    _ = ∫ θ in Ioc 0 (2*Real.pi), (F θ-Real.log (chord θ)) := by
      apply integral_congr_ae
      filter_upwards [chord_pos_ae] with θ hθ
      exact excess_eq s hθ
    _ = ∫ θ in Ioc 0 (2*Real.pi), F θ := by
      rw [integral_sub (hF.intervalIntegrable 0 (2*Real.pi)).1 chord_log_int, chord_log_zero, sub_zero]
    _ = _ := by
      have hh := kernel_angular_jensen s
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_of_le Real.two_pi_pos.le] at hh
      exact (mul_left_cancel₀ (inv_ne_zero Real.two_pi_pos.ne') hh).symm

private theorem sine_pair :
    IntegrableOn (fun θ : ℝ => (max 0 (-Real.log (2*|Real.sin (θ/2)|)))^2/2) (Ioc 0 (2*Real.pi)) ∧
    meanIntegral = (2*Real.pi)⁻¹ *
      ∫ θ in (0:ℝ)..2*Real.pi, (max 0 (-Real.log (2*|Real.sin (θ/2)|)))^2/2 := by
  set T := 2*Real.pi
  have hT : 0 < T := Real.two_pi_pos
  let U : Measure ℝ := volume.restrict (Ioc 0 T)
  let S : Measure ℝ := volume.restrict (Ioi 0)
  let : IsFiniteMeasure U := ⟨by simp [U]⟩
  let f : ℝ × ℝ → ℝ := fun p => excess p.1 p.2
  have hm : Measurable f := by unfold f excess chord; fun_prop
  have hp : Integrable f (S.prod U) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact .of_forall (fun s => excess_int s)
    · apply ((integrableOn_exp_neg_Ioi 0).const_mul T).mono'
      · exact hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      · filter_upwards with s
        have hn (θ : ℝ) : ‖f (s,θ)‖ = excess s θ := abs_of_nonneg (le_max_left _ _)
        simp_rw [hn]
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun θ => le_max_left _ _))]
        change (∫ θ in Ioc 0 (2*Real.pi), excess s θ) ≤ _
        rw [excess_angle]
        calc
          _ ≤ ∫ _ : ℝ in Ioc 0 T, Real.exp (-s) := by
            apply setIntegral_mono_on _ (integrable_const _) measurableSet_Ioc
            · intro θ _
              rw [kernel_eq_wave]
              exact wave_le _ _
            · apply Continuous.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
              unfold kernel
              apply Continuous.log
              · fun_prop
              · intro x
                exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
          _ = _ := by simp [Real.volume_real_Ioc_of_le hT.le,smul_eq_mul]
  constructor
  · apply hp.integral_prod_right.congr
    filter_upwards with θ
    simpa only [f,excess,chord_eq_sin,S] using tent (-Real.log (chord θ))
  ·
    calc
      meanIntegral = T⁻¹ * ∫ s, ∫ θ, f (s,θ) ∂U ∂S := by
        unfold meanIntegral
        rw [integral_const_mul]
        congr 1
        exact integral_congr_ae (.of_forall (fun s => by
          change (∫ θ in (0:ℝ)..2*Real.pi, kernel s θ) = _
          rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
          exact (excess_angle s).symm))
      _ = T⁻¹ * ∫ θ, ∫ s, f (s,θ) ∂S ∂U := by rw [integral_integral_swap (f:=fun s θ => f (s,θ)) hp]
      _ = _ := by
        rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
        congr 1
        apply integral_congr_ae
        filter_upwards with θ
        simpa only [f,excess,chord_eq_sin,S] using tent (-Real.log (chord θ))
theorem clipped_log_sine_sq_integrable :
    IntegrableOn (fun θ : ℝ => (max 0 (-Real.log (2*|Real.sin (θ/2)|)))^2/2) (Ioc 0 (2*Real.pi)) :=
  sine_pair.1

theorem meanIntegral_eq_log_sine :
    meanIntegral = (2*Real.pi)⁻¹ *
      ∫ θ in (0:ℝ)..2*Real.pi, (max 0 (-Real.log (2*|Real.sin (θ/2)|)))^2/2 :=
  sine_pair.2

theorem meanIntegral_eq_short_log_sine :
    meanIntegral = Real.pi⁻¹ * ∫ x in (0:ℝ)..(Real.pi/6), (Real.log (2*Real.sin x))^2 := by
  let G := fun θ : ℝ => (max 0 (-Real.log (2*|Real.sin (θ/2)|)))^2/2
  let H := fun x : ℝ => (Real.log (2*Real.sin x))^2
  have pp := Real.pi_pos
  have ig {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*Real.pi) :
      IntervalIntegrable G volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    exact sine_pair.1.mono_set (fun _ h => ⟨lt_of_le_of_lt ha h.1, h.2.trans hb⟩)
  have hr (θ : ℝ) : G (2*Real.pi-θ) = G θ := by
    dsimp [G]
    rw [show (2*Real.pi-θ)/2 = Real.pi - θ/2 by ring,Real.sin_pi_sub]
  have half : (∫ θ in Real.pi..2*Real.pi, G θ) = ∫ θ in (0:ℝ)..Real.pi, G θ := by
    have he := intervalIntegral.integral_comp_sub_left (a:=Real.pi) (b:=2*Real.pi) G (2*Real.pi)
    simpa only [hr,sub_self,show 2*Real.pi-Real.pi=Real.pi by ring] using he
  have mid : (∫ θ in (Real.pi/3)..Real.pi, G θ) = 0 := by
    calc
      _ = (∫ _ : ℝ in (Real.pi/3)..Real.pi, (0:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro θ h
        rw [uIcc_of_le (by linarith : Real.pi/3 ≤ Real.pi)] at h
        have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (x:=Real.pi/6) (y:=θ/2)
          (by linarith) (by linarith [h.2]) (by linarith [h.1])
        rw [Real.sin_pi_div_six] at hs
        have hlog := Real.log_nonneg (by linarith [le_abs_self (Real.sin (θ/2))] : 1 ≤ 2*|Real.sin (θ/2)|)
        simp [G,max_eq_left (neg_nonpos.mpr hlog)]
      _ = _ := by simp
  have start : (∫ θ in (0:ℝ)..(Real.pi/3), G θ) = ∫ x in (0:ℝ)..(Real.pi/6), H x := by
    calc
      _ = ∫ θ in (0:ℝ)..(Real.pi/3), H (θ/2) / 2 := by
        apply intervalIntegral.integral_congr
        intro θ h
        rw [uIcc_of_le (by positivity : (0:ℝ) ≤ Real.pi/3)] at h
        have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (x:=θ/2) (y:=Real.pi/6)
          (by linarith [h.1]) (by linarith) (by linarith [h.2])
        rw [Real.sin_pi_div_six] at hs
        have hn := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [h.1] : 0 ≤ θ/2) (by linarith [h.2])
        have hlog := Real.log_nonpos (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hn)
          (by linarith : 2*Real.sin (θ/2) ≤ 1)
        simp [G,H,abs_of_nonneg hn,max_eq_right (neg_nonneg.mpr hlog)]
      _ = _ := by
        rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_div H (by norm_num : (2:ℝ) ≠ 0)]
        rw [zero_div,show Real.pi/3/2 = Real.pi/6 by ring,smul_eq_mul]
        ring
  change meanIntegral = Real.pi⁻¹ * ∫ x in (0:ℝ)..(Real.pi/6), H x
  rw [meanIntegral_eq_log_sine]
  change (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, G θ) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ig (a:=0) (b:=Real.pi) (by norm_num) pp.le (by linarith))
    (ig (a:=Real.pi) (b:=2*Real.pi) pp.le (by linarith) le_rfl), half]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ig (a:=0) (b:=Real.pi/3) (by norm_num) (by positivity) (by linarith))
    (ig (a:=Real.pi/3) (b:=Real.pi) (by positivity) (by linarith) (by linarith)), mid, add_zero, start]
  ring

end MO470136
end

section
open Real Set Filter MeasureTheory
open scoped Topology
namespace MO470136

private theorem log_sine_scale (a x : ℝ) :
    (12 / (Real.pi^2 * a^2))*(Real.pi⁻¹*x) = (12 / (Real.pi^3 * a^2))*x := by ring

/-- The limiting probability for the original three independent points on a circle. -/
theorem probability_log_sine_limit {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (OMA.S_mo_470136.prob a) atTop
      (𝓝 ((12 / (Real.pi^3 * a^2)) *
        ∫ x in (0:ℝ)..(Real.pi/6), (Real.log (2 * Real.sin x))^2)) := by
  have h := prob_high_frequency ha
  rwa [meanIntegral_eq_short_log_sine, log_sine_scale] at h

/-- Quantitative finite-frequency error for the same integral. -/
theorem probability_log_sine_error {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    |OMA.S_mo_470136.prob a b - (12 / (Real.pi^3 * a^2)) *
      (∫ x in (0:ℝ)..(Real.pi/6), (Real.log (2 * Real.sin x))^2)| ≤
      48 / (Real.pi * a * b) := by
  have h := prob_frequency_error ha hb
  rwa [meanIntegral_eq_short_log_sine, log_sine_scale] at h

/-- Consequence of the classical Borwein--Straub log-sine evaluation. -/
theorem probability_classical_limit
    (hvalue : (∫ x in (0:ℝ)..(Real.pi/6), (Real.log (2 * Real.sin x))^2) =
      7 * Real.pi^3 / 216) {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (OMA.S_mo_470136.prob a) atTop (𝓝 (7 / (18*a^2))) := by
  have h := probability_log_sine_limit ha
  rw [hvalue] at h
  have he : 12 / (Real.pi^3 * a^2) * (7 * Real.pi^3 / 216) = 7 / (18*a^2) := by
    field_simp [Real.pi_ne_zero]
    ring
  rwa [he] at h

end MO470136
end

section
open Set Filter Real
open scoped Topology
namespace MO470136.LogValue
noncomputable section

private theorem axis_ball {x : ℝ} (hx : 0<x) (h1 : x≤1) :
    (x:ℂ) ∈ Metric.ball (2:ℂ) 2 := by
  rw [Metric.mem_ball, dist_eq_norm, show (x:ℂ)-2 = ((x-2:ℝ):ℂ) by push_cast; ring,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
  linarith

private theorem axis_im (F : ℂ → ℂ)
    (hF : ∀ z ∈ Metric.ball (2:ℂ) 2, HasDerivAt F ((Complex.log z)^2/(1-z)) z)
    {x : ℝ} (hx : 0<x) (h1 : x≤1) : (F (x:ℂ)).im = (F 1).im := by
  let g (v : ℝ) := (F (v:ℂ)).im
  have dg (v : ℝ) (hv : v∈Icc x 1) : HasDerivAt g 0 v := by
    have hp : 0<v := hx.trans_le hv.1
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt v
      ((hF (v:ℂ) (axis_ball hp hv.2)).comp_ofReal)
    have he : Complex.imCLM ((Complex.log (v:ℂ))^2/(1-(v:ℂ))) = 0 := by
      rw [← Complex.ofReal_log hp.le]
      rw [show 1-(v:ℂ) = ((1-v:ℝ):ℂ) by push_cast; ring,
        ← Complex.ofReal_pow, ← Complex.ofReal_div]
      rfl
    rw [he] at h
    exact h
  have h := (convex_Icc x 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C:=0) (fun v hv => (dg v hv).hasDerivWithinAt) (fun v hv => by simp)
    (left_mem_Icc.mpr h1) (right_mem_Icc.mpr h1)
  simpa [g,Real.norm_eq_abs,abs_nonpos_iff,sub_eq_zero,eq_comm] using h

private theorem vertical (F : ℂ → ℂ)
    (hF : ∀ z ∈ Metric.ball (2:ℂ) 2, HasDerivAt F ((Complex.log z)^2/(1-z)) z)
    {z : ℂ} (hz : z∈Metric.ball (2:ℂ) 2) (hx : 0<z.re) (hr : ‖z‖ ≤ 1/2) :
    |(F z).im-(F 1).im| ≤ 2*(-Real.log z.re+π)^2*‖z‖ := by
  let x := z.re
  let S := segment ℝ (x:ℂ) z
  have hxnorm : x ≤ ‖z‖ := Complex.re_le_norm _
  have hx1 : x≤1 := by linarith
  have hbS : S ⊆ Metric.ball (2:ℂ) 2 :=
    (convex_ball (2:ℂ) 2).segment_subset (axis_ball hx hx1) hz
  have hmS : S ⊆ Metric.closedBall (0:ℂ) ‖z‖ := by
    apply (convex_closedBall (0:ℂ) ‖z‖).segment_subset
    · simpa [Metric.mem_closedBall,abs_of_pos hx,x] using hxnorm
    · simp [Metric.mem_closedBall]
  have hre (w : ℂ) (hw : w∈S) : w.re = x := by
    obtain ⟨c,d,hc,hd,hcd,rfl⟩ := hw
    simp [Complex.add_re, Complex.real_smul, x, ←add_mul, hcd]
  have hder (w : ℂ) (hw : w∈S) : ‖(Complex.log w)^2/(1-w)‖ ≤ 2*(-Real.log x+π)^2 := by
    have hle : ‖w‖≤‖z‖ := by simpa [Metric.mem_closedBall] using hmS hw
    have hlo : x≤‖w‖ := (hre w hw) ▸ Complex.re_le_norm w
    have hlog : |Real.log ‖w‖| ≤ -Real.log x := by
      rw [abs_of_nonpos (Real.log_nonpos (norm_nonneg _) (by linarith))]
      exact neg_le_neg (Real.log_le_log hx hlo)
    have hn : ‖Complex.log w‖ ≤ -Real.log x + π := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      simpa [Complex.log_re, Complex.log_im] using add_le_add hlog (Complex.abs_arg_le_pi w)
    have hden : 1/2 ≤ ‖1-w‖ := by
      have h := norm_sub_norm_le (1:ℂ) w
      rw [norm_one] at h
      linarith
    rw [norm_div, norm_pow,div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (-Real.log x+π), mul_nonneg (sq_nonneg (-Real.log x+π))
      (sub_nonneg.mpr hden),sq_le_sq' (by linarith [norm_nonneg (Complex.log w)]) hn]
  have h := (convex_segment (x:ℂ) z).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hF w (hbS hw)).hasDerivWithinAt) hder
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hd : ‖z-(x:ℂ)‖ ≤ ‖z‖ := by
    rw [show z-(x:ℂ) = (z.im:ℂ)*Complex.I by apply Complex.ext <;> simp [x], norm_mul]
    simpa using Complex.abs_im_le_norm z
  rw [← axis_im F hF hx hx1]
  exact (Complex.abs_im_le_norm (F z - F (x:ℂ))).trans
    (h.trans (mul_le_mul_of_nonneg_left hd (by positivity)))

private theorem small_log :
    Tendsto (fun r : ℝ => 2*(-2*(Real.log r * Real.sqrt r) +
      (Real.log 2 + π)*Real.sqrt r)^2) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun r : ℝ => Real.log r * Real.sqrt r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (tendsto_log_mul_rpow_nhdsGT_zero (r:= (1:ℝ)/2) (by norm_num))
  have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt : ContinuousAt Real.sqrt 0).tendsto.mono_left
      (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ)) ≤ 𝓝 0)
  simpa using ((((hlog.const_mul (-2)).add (hs.const_mul (Real.log 2+π))).pow 2).const_mul 2)

theorem endpoint_im (F : ℂ → ℂ)
    (hF : ∀ z ∈ Metric.ball (2:ℂ) 2, HasDerivAt F ((Complex.log z)^2/(1-z)) z) :
    Tendsto (fun t : ℝ => (F (1-Complex.exp ((t:ℂ)*Complex.I))).im)
      (𝓝[>] 0) (𝓝 (F 1).im) := by
  let z (t : ℝ) : ℂ := 1-Complex.exp ((t:ℂ)*Complex.I)
  have eRe (t : ℝ) : (z t).re = 1-Real.cos t := by
    simp [z, Complex.exp_mul_I, ←Complex.ofReal_cos]
  have en (t : ℝ) : ‖z t‖^2 = 2*(z t).re := by
    have h := Complex.sq_norm_sub_sq_re (Complex.exp ((t:ℂ)*Complex.I))
    rw [Complex.norm_exp] at h
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,
      Complex.I_im,zero_mul,sub_self,Real.exp_zero] at h
    have hh := Complex.sq_norm_sub_sq_re (z t)
    simp only [z,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im] at hh ⊢
    nlinarith
  have hpositive : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < (z t).re := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ)<π from pi_pos)).filter_mono nhdsWithin_le_nhds] with t ht htπ
    rw [eRe]
    have hcos := Real.strictAntiOn_cos (show 0∈Icc (0:ℝ) π from ⟨le_rfl,pi_pos.le⟩)
      (show t∈Icc (0:ℝ) π from ⟨ht.le,htπ.le⟩) ht
    simpa using sub_pos.mpr hcos
  have hz0 : Tendsto (fun t => ‖z t‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t => ‖z t‖) := by unfold z; fun_prop
    simpa [z] using ((hc.continuousAt : ContinuousAt (fun t => ‖z t‖) 0).tendsto.mono_left
      (nhdsWithin_le_nhds : (𝓝[>] (0:ℝ)) ≤ 𝓝 0))
  have hzGT : Tendsto (fun t => ‖z t‖) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz0,?_⟩
    filter_upwards [hpositive] with t ht
    exact lt_of_lt_of_le ht (Complex.re_le_norm _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp (small_log.comp hzGT) ε hε),
    hpositive, hz0.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with t ht hx hr
  have hnorm : 0 < ‖z t‖ := hx.trans_le (Complex.re_le_norm _)
  have hball : z t ∈ Metric.ball (2:ℂ) 2 := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h := Complex.sq_norm_sub_sq_re ((z t)-2)
    have h' := Complex.sq_norm_sub_sq_re (z t)
    norm_num [Complex.sub_re, Complex.sub_im] at h
    nlinarith [en t, norm_nonneg ((z t)-2)]
  have he : (z t).re = ‖z t‖^2 / 2 := by linarith [en t]
  have hlog : Real.log (z t).re = 2 * Real.log ‖z t‖ - Real.log 2 := by
    rw [he,Real.log_div (pow_ne_zero _ hnorm.ne') (by norm_num),Real.log_pow]
    norm_num
  have hb := vertical F hF hball hx hr.le
  rw [hlog] at hb
  have heq : 2 * (-(2 * Real.log ‖z t‖ - Real.log 2) + π)^2 * ‖z t‖ =
      2 * (-2 * (Real.log ‖z t‖ * Real.sqrt ‖z t‖) +
      (Real.log 2+π)*Real.sqrt ‖z t‖)^2 := by
    nlinarith only [show (-(2*Real.log ‖z t‖-Real.log 2)+π)^2 * (Real.sqrt ‖z t‖)^2 =
      (-(2*Real.log ‖z t‖-Real.log 2)+π)^2 * ‖z t‖ by rw [Real.sq_sqrt hnorm.le]]
  change dist (F (z t)).im (F 1).im < ε
  rw [Real.dist_eq]
  have hh := hb.trans_eq heq
  simp only [Function.comp_apply,Real.dist_eq,sub_zero] at ht
  exact lt_of_le_of_lt (hh.trans (le_abs_self _)) (by simpa using ht)

end
end MO470136.LogValue
end

section
open Set Filter Real MeasureTheory
open scoped Topology
namespace MO470136.LogValue

theorem log_sine_sq_integrable :
    IntervalIntegrable (fun t : ℝ => (Real.log (2*Real.sin (t/2)))^2) volume 0 (π/3) := by
  have pp := Real.pi_pos
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0:ℝ)≤π/3)).mpr
  have h := MO470136.clipped_log_sine_sq_integrable.mono_set
    (show Ioc (0:ℝ) (π/3) ⊆ Ioc 0 (2*π) from fun t ht => ⟨ht.1,by linarith [ht.2]⟩)
  apply (h.const_mul 2).congr
  filter_upwards [ae_restrict_mem (μ:= (volume : Measure ℝ)) measurableSet_Ioc] with t ht
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (x:=t/2) (y:=π/6)
    (by linarith [ht.1]) (by linarith) (by linarith [ht.2])
  rw [Real.sin_pi_div_six] at hs
  have hn := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [ht.1] : 0 ≤ t/2) (by linarith [ht.2])
  have hlog := Real.log_nonpos (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hn)
    (by linarith : 2*Real.sin (t/2) ≤ 1)
  simp [abs_of_nonneg hn, max_eq_right (neg_nonneg.mpr hlog)]
  ring

end MO470136.LogValue
end

section
open Real Set Filter MeasureTheory
open scoped Topology
namespace MO470136.LogValue

noncomputable def zA (t : ℝ) : ℂ := 1-Complex.exp ((t:ℂ)*Complex.I)
noncomputable def zB (t : ℝ) : ℂ := Complex.exp (-((t:ℂ)*Complex.I))

theorem primitive_exists : ∃ F : ℂ → ℂ, ∀ z ∈ Metric.ball (2:ℂ) 2,
    HasDerivAt F ((Complex.log z)^2/(1-z)) z := by
  have hd : DifferentiableOn ℂ Complex.log (Metric.ball (2:ℂ) 2) := by
    intro z hz
    apply (Complex.hasDerivAt_log _).differentiableAt.differentiableWithinAt
    apply Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
    have hr := Complex.re_le_norm (2-z)
    norm_num [Complex.sub_re] at hr
    linarith
  have h1 : (1:ℂ) ∈ Metric.ball 2 2 := by
    rw [Metric.mem_ball, dist_eq_norm]
    norm_num
  have hs := (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds h1)).mpr hd
  have he : (fun z : ℂ => Complex.log z ^ 2 / (1-z)) = fun z => -(Complex.log z) * dslope Complex.log 1 z := by
    ext z
    by_cases hz : z = 1
    · simp [hz]
    · rw [dslope_of_ne _ hz, slope_def_module]
      simp only [Complex.log_one,sub_zero,smul_eq_mul]
      field_simp [sub_ne_zero.mpr hz,sub_ne_zero.mpr (Ne.symm hz)]
      ring
  change Complex.IsExactOn (fun z : ℂ => Complex.log z ^ 2 / (1-z)) _
  rw [he]
  exact (hd.neg.mul hs).isExactOn_ball

private theorem zA_re (t : ℝ) : (zA t).re = 1 - Real.cos t := by
  simp [zA,Complex.exp_re]
private theorem zA_im (t : ℝ) : (zA t).im = -Real.sin t := by
  simp [zA,Complex.exp_im]
private theorem zB_re (t : ℝ) : (zB t).re = Real.cos t := by
  simp [zB,Complex.exp_re]
private theorem zB_im (t : ℝ) : (zB t).im = -Real.sin t := by
  simp [zB,Complex.exp_im]

theorem zA_mem {t : ℝ} (ht : 0<t) (hp : t ≤ Real.pi/3) : zA t ∈ Metric.ball (2:ℂ) 2 := by
  rw [Metric.mem_ball,dist_eq_norm]
  have hc : Real.cos t < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x:=0) (by norm_num) (by linarith [Real.pi_pos]) ht
  have hsq := Complex.sq_norm (zA t - 2)
  norm_num only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,zA_re,zA_im,Complex.re_ofNat,Complex.im_ofNat] at hsq
  nlinarith [Real.sin_sq_add_cos_sq t, norm_nonneg (zA t - 2)]

theorem zB_mem {t : ℝ} (ht : 0 ≤ t) (hp : t ≤ Real.pi/3) : zB t ∈ Metric.ball (2:ℂ) 2 := by
  rw [Metric.mem_ball,dist_eq_norm]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos]) hp
  rw [Real.cos_pi_div_three] at hc
  have hsq := Complex.sq_norm (zB t - 2)
  norm_num only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,zB_re,zB_im,Complex.re_ofNat,Complex.im_ofNat] at hsq
  nlinarith [Real.sin_sq_add_cos_sq t,norm_nonneg (zB t - 2)]

theorem meet : zA (Real.pi/3) = zB (Real.pi/3) := by
  apply Complex.ext
  · rw [zA_re,zB_re,Real.cos_pi_div_three]; norm_num
  · rw [zA_im,zB_im]

theorem log_zA {t : ℝ} (ht : 0<t) (hp : t ≤ Real.pi/3) :
    Complex.log (zA t) = (Real.log (2*Real.sin (t/2)) : ℂ) + ((t/2-Real.pi/2 : ℝ) : ℂ)*Complex.I := by
  have hsin : 0 < Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  let w : ℂ := (Real.log (2*Real.sin (t/2)) : ℂ) + ((t/2-Real.pi/2 : ℝ) : ℂ)*Complex.I
  have hwr : w.re = Real.log (2*Real.sin (t/2)) := by simp [w]
  have hwi : w.im = t/2-Real.pi/2 := by simp [w]
  have hE : Complex.exp w = zA t := by
    apply Complex.ext
    · rw [Complex.exp_re,hwr,hwi,Real.exp_log (by positivity),Real.cos_sub,zA_re]
      simp only [Real.cos_pi_div_two,mul_zero,Real.sin_pi_div_two,mul_one,zero_add]
      have he := Real.cos_two_mul (t/2)
      rw [show 2*(t/2)=t by ring] at he
      nlinarith [Real.sin_sq_add_cos_sq (t/2)]
    · rw [Complex.exp_im,hwr,hwi,Real.exp_log (by positivity),Real.sin_sub,zA_im]
      simp only [Real.cos_pi_div_two,mul_zero,Real.sin_pi_div_two,mul_one,zero_sub]
      have he := Real.sin_two_mul (t/2)
      rw [show 2*(t/2)=t by ring] at he
      linarith
  rw [← hE]
  apply Complex.log_exp
  · simp [w]; linarith [Real.pi_pos]
  · simp [w]; linarith [Real.pi_pos]

private theorem im_along {e : ℂ → ℂ} {a : ℂ} {x : ℝ} (h : HasDerivAt e a (x:ℂ)) :
    HasDerivAt (fun t : ℝ => (e t).im) a.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h.comp_ofReal

theorem deriv_A (F : ℂ → ℂ) (hF : ∀ z ∈ Metric.ball (2:ℂ) 2, HasDerivAt F ((Complex.log z)^2/(1-z)) z)
    {t : ℝ} (ht : 0<t) (hp : t ≤ Real.pi/3) :
    HasDerivAt (fun x => (F (zA x)).im)
      ((t/2-Real.pi/2)^2 - (Real.log (2*Real.sin (t/2)))^2) t := by
  let E := Complex.exp ((t:ℂ)*Complex.I)
  have hpath : HasDerivAt (fun z : ℂ => 1-Complex.exp (z*Complex.I)) (-(E*Complex.I)) (t:ℂ) := by
    simpa [E] using (((hasDerivAt_id (t:ℂ)).mul_const Complex.I).cexp.const_sub (1:ℂ))
  have hd := im_along ((hF _ (zA_mem ht hp)).comp (t:ℂ) hpath)
  have hh : ((Complex.log (zA t))^2/(1-zA t))*(-(E*Complex.I)) =
      -((Complex.log (zA t))^2)*Complex.I := by
    have hE : E ≠ 0 := Complex.exp_ne_zero _
    change (Complex.log (zA t))^2/(1-(1-E))*(-(E*Complex.I)) = _
    rw [sub_sub_cancel]
    field_simp
  convert hd using 1 <;> try rfl
  rw [hh,log_zA ht hp]
  simp [pow_two,Complex.mul_re,Complex.mul_im]

theorem deriv_B (F : ℂ → ℂ) (hF : ∀ z ∈ Metric.ball (2:ℂ) 2, HasDerivAt F ((Complex.log z)^2/(1-z)) z)
    {t : ℝ} (ht : 0<t) (hp : t ≤ Real.pi/3) :
    HasDerivAt (fun x => (F (zB x)).im) (-t^2/2) t := by
  let z := zB t
  have hpath : HasDerivAt (fun w : ℂ => Complex.exp (-(w*Complex.I))) (z*(-Complex.I)) (t:ℂ) := by
    simpa [z,zB] using (((hasDerivAt_id (t:ℂ)).mul_const Complex.I).neg.cexp)
  have hd := im_along ((hF _ (zB_mem ht.le hp)).comp (t:ℂ) hpath)
  have hlog : Complex.log z = -((t:ℂ)*Complex.I) := by
    apply Complex.log_exp <;> simp <;> linarith [Real.pi_pos]
  have hzre : (z/(1-z)).re = -(1/2:ℝ) := by
    have hc : Real.cos t < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x:=0) (by norm_num) (by linarith [Real.pi_pos]) ht
    have hnorm : Complex.normSq (1-z) = 2-2*Real.cos t := by
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,z,zB_re,zB_im]
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [Complex.div_re,hnorm]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,z,zB_re,zB_im]
    have hn : 2-2*Real.cos t ≠ 0 := by linarith
    rw [← add_div, div_eq_iff hn]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hh : ((Complex.log z)^2/(1-z))*(z*(-Complex.I)) = (t:ℂ)^2*(z/(1-z))*Complex.I := by
    rw [hlog]
    simp only [neg_sq,mul_pow,Complex.I_sq]
    ring
  convert hd using 1 <;> try rfl
  change _ = (((Complex.log z)^2/(1-z))*(z*(-Complex.I))).im
  rw [hh,Complex.mul_I_im,Complex.mul_re,hzre]
  simp [← Complex.ofReal_pow]
  ring

end MO470136.LogValue
end

section
open Real Set Filter MeasureTheory
open scoped Topology
namespace MO470136.LogValue

/-- The classical cubic log-sine value, from a holomorphic primitive on the disk B(2,2). -/
theorem log_sine_special_value :
    (∫ x in (0:ℝ)..(Real.pi/6), (Real.log (2*Real.sin x))^2) = 7*Real.pi^3/216 := by
  obtain ⟨F,hF⟩ := primitive_exists
  let v := Real.pi/3
  have hv : 0<v := by dsimp [v]; positivity
  let P := fun x : ℝ => (x/2-Real.pi/2)^2
  let A := fun x : ℝ => (F (zA x)).im
  let B := fun x : ℝ => (F (zB x)).im
  have hP : Continuous P := by unfold P; fun_prop
  have cA : Continuous zA := by unfold zA; fun_prop
  have cB : Continuous zB := by unfold zB; fun_prop
  have aend : Tendsto A (𝓝[<] v) (𝓝 (A v)) :=
    (Complex.continuous_im.continuousAt.comp ((hF _ (zA_mem hv le_rfl)).continuousAt.comp
      cA.continuousAt)).continuousWithinAt
  have bend {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ v) : ContinuousAt B x :=
    Complex.continuous_im.continuousAt.comp ((hF _ (zB_mem hl hr)).continuousAt.comp cB.continuousAt)
  have ha : (∫ x in (0:ℝ)..v, P x-(Real.log (2*Real.sin (x/2)))^2) = A v-(F 1).im := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hv
    · intro t ht
      exact deriv_A F hF ht.1 ht.2.le
    · exact (hP.intervalIntegrable _ _).sub log_sine_sq_integrable
    · exact endpoint_im F hF
    · exact aend
  have hb : (∫ x in (0:ℝ)..v, -x^2/2) = B v-B 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.le
    · exact fun x hx => (bend hx.1 hx.2).continuousWithinAt
    · intro t ht
      exact deriv_B F hF ht.1 ht.2.le
    · exact (by fun_prop : Continuous (fun x : ℝ => -x^2/2)).intervalIntegrable _ _
  have hpoly : (∫ x in (0:ℝ)..v, P x) = (v-Real.pi)^3/12-(-Real.pi)^3/12 := by
    have hqd (x : ℝ) : HasDerivAt (fun u : ℝ => (u-Real.pi)^3/12) (P x) x := by
      convert ((((hasDerivAt_id x).sub_const Real.pi).pow 3).div_const 12) using 1 <;>
        first | rfl | (change (x/2-Real.pi/2)^2 = (3:ℝ)*(x-Real.pi)^2*1/12; ring)
    simpa only [zero_sub] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hqd x) (hP.intervalIntegrable 0 v))
  have hpB : (∫ x in (0:ℝ)..v, -x^2/2) = -v^3/6 := by
    have hqd (x : ℝ) : HasDerivAt (fun u : ℝ => -u^3/6) (-x^2/2) x := by
      convert ((((hasDerivAt_id x).pow 3).neg).div_const 6) using 1 <;>
        first | rfl | (change -x^2/2 = -((3:ℝ)*x^2*1)/6; ring)
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hqd x) ((by fun_prop : Continuous (fun x : ℝ => -x^2/2)).intervalIntegrable 0 v))
  have hmeet : A v = B v := congrArg (fun z => (F z).im) meet
  have hzero : B 0 = (F 1).im := by simp [B,zB]
  rw [intervalIntegral.integral_sub (hP.intervalIntegrable _ _) log_sine_sq_integrable,hpoly] at ha
  rw [hpB,hzero] at hb
  rw [hmeet] at ha
  let f := fun x : ℝ => (Real.log (2*Real.sin x))^2
  have hsub := intervalIntegral.integral_comp_div (a:=0) (b:=v) f (by norm_num : (2:ℝ) ≠ 0)
  rw [zero_div,show v/2=Real.pi/6 by dsimp [v];ring,smul_eq_mul] at hsub
  change (∫ x in (0:ℝ)..v, (Real.log (2*Real.sin (x/2)))^2) = 2*(∫ x in (0:ℝ)..(Real.pi/6), f x) at hsub
  rw [hsub] at ha
  change (∫ x in (0:ℝ)..(Real.pi/6), f x) = _
  dsimp [v] at ha hb
  linarith only [ha,hb]

end MO470136.LogValue

namespace MO470136

theorem probability_exact_limit {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (OMA.S_mo_470136.prob a) atTop (𝓝 (7 / (18*a^2))) :=
  probability_classical_limit LogValue.log_sine_special_value ha

theorem probability_exact_error {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    |OMA.S_mo_470136.prob a b - 7/(18*a^2)| ≤ 48/(Real.pi*a*b) := by
  have h := probability_log_sine_error ha hb
  rw [LogValue.log_sine_special_value] at h
  have he : 12 / (Real.pi^3 * a^2) * (7 * Real.pi^3 / 216) = 7 / (18*a^2) := by
    field_simp [Real.pi_ne_zero]
    ring
  rwa [he] at h

end MO470136
end

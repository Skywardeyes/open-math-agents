import OMAStatements.S_mo_491049
import Mathlib

/-!
# Optimizing a one-sided boundary for the standard Brownian bridge

Source: WRayn, MathOverflow question 491049.
https://mathoverflow.net/questions/491049
Original formalization and adaptations: @Skywardeyes with OpenAI Codex.
The finite Gaussian log-concavity argument and time reversal were previously recorded
by David N. Breslauer in Left to Solve notes 867094 and 867273.
-/

/- Third-party source and modifications.
The Basic and PrekopaLeindler modules are by Jonathan Ho, from
https://github.com/hojonathanho/isoperimetric (revision 29768f8).
They are adapted here to the project's pinned mathlib version and flattened
into a standalone submission. The source repository distributes these files
under the following license.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

-- Source module: Isoperimetric.Basic
section
lemma biSup_add_biSup
    {ι κ : Sort*}
    {p : ι → Prop} {q : κ → Prop} (hp : ∃ i, p i) (hq : ∃ j, q j)
    {f : ι → ENNReal} {g : κ → ENNReal} :
    (⨆ i, ⨆ _ : p i, f i) + (⨆ j, ⨆ _ : q j, g j) =
    (⨆ i, ⨆ j, ⨆ _ : p i, ⨆ _ : q j, f i + g j) := by
  apply le_antisymm
  · calc
      (⨆ x, ⨆ _ : p x, f x) + (⨆ y, ⨆ _ : q y, g y)
          = ⨆ x, ⨆ _ : p x, (f x + (⨆ y, ⨆ _ : q y, g y)) := by apply ENNReal.biSup_add' hp
      _ ≤ (⨆ x, ⨆ y, ⨆ _ : p x, ⨆ _ : q y, f x + g y) := by
        apply iSup₂_le
        intro x hx
        calc
          f x + (⨆ y, ⨆ _ : q y, g y) = ⨆ y, ⨆ _ : q y, (f x + g y) := by
            apply ENNReal.add_biSup' hq
          _ ≤ ⨆ x, ⨆ _ : p x, (⨆ y, ⨆ _ : q y, (f x + g y)) := by
            apply le_iSup₂ x hx
          _ = ⨆ x, ⨆ y, ⨆ _ : p x, ⨆ _ : q y, (f x + g y) := by
            apply iSup_congr; intro; exact iSup_comm
  simp only [iSup_le_iff]
  intro i j hi hj
  calc
    f i + g j ≤ (⨆ i, ⨆ (_ : p i), f i) + g j := by gcongr; apply le_iSup₂ i hi
    _ ≤ (⨆ i, ⨆ (_ : p i), f i) + ⨆ j, ⨆ (_ : q j), g j := by gcongr; apply le_iSup₂ j hj

lemma iSup_nonzero_of_nonzero {f : ℝ → ENNReal} (hf_nonzero : f ≠ 0) : iSup f ≠ 0 := by
  intro h
  apply hf_nonzero
  ext x
  simpa using le_iSup f x |>.trans_eq h

lemma iSup_min_nat (a : ENNReal) : ⨆ (n : ℕ), min a n = a := by
  apply iSup_eq_of_forall_le_of_forall_lt_exists_gt (by simp)
  intro w hw
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hw.trans_le le_top).ne
  exact ⟨n, by simp_all⟩

lemma iSup_min_nat_ne_top {ι : Sort*} (n : ℕ) (f : ι → ENNReal) :
    iSup (fun x ↦ min (f x) n) ≠ ⊤ := by
  apply ne_of_lt
  rw [iSup_lt_iff]
  use n
  exact ⟨ENNReal.natCast_lt_top n, fun x ↦ min_le_right (f x) ↑n⟩

lemma iSup_rpow_of_pos {ι : Sort*} {r : ℝ} (hr : r > 0) (f : ι → ENNReal) :
    (⨆ (i : ι), f i) ^ r = ⨆ (i : ι), f i ^ r :=
  (ENNReal.orderIsoRpow r hr).map_iSup f
end

-- Source module: Isoperimetric.PrekopaLeindler
section
open MeasureTheory Set
open scoped Pointwise

lemma brunn_minkowski_1d_compact
    {A B C : Set ℝ}
    (h : A + B ⊆ C)
    (hA_nonempty : A.Nonempty) (hA_compact : IsCompact A)
    (hB_nonempty : B.Nonempty) (hB_compact : IsCompact B)
    : volume A + volume B ≤ volume C := by
  -- Translate A, B to A', B' so that their intersection is {0}
  let A' := A + {-sSup A}
  let B' := B + {-sInf B}
  have h_inter_zero : A' ∩ B' = {0} := by
    ext x
    simp only [add_singleton, image_add_right, neg_neg, mem_inter_iff, mem_preimage,
      mem_singleton_iff, A', B']
    constructor
    · intro ⟨ha, hb⟩
      exact le_antisymm
        (nonpos_of_add_le_left (le_csSup hA_compact.bddAbove ha))
        (nonneg_of_le_add_left (csInf_le hB_compact.bddBelow hb))
    · intro hx
      simp only [hx, zero_add]
      exact ⟨hA_compact.sSup_mem hA_nonempty, hB_compact.sInf_mem hB_nonempty⟩
  calc
    volume C ≥ volume (A + B) := measure_mono h
    -- Replacing A+B with A'+B' preserves volume
    _ = volume (A + B + {-sSup A} + {-sInf B}) := by simp
    _ = volume (A' + B') := by
      congr 1; nth_rw 2 [add_assoc]; nth_rw 3 [add_comm]; rw [← add_assoc]; rw [add_assoc]
    -- The volume of A'+B' is at least that of A'∪B', since both A' and B' contain 0.
    _ ≥ volume (A' ∪ B') := by
      apply measure_mono
      rw [union_subset_iff]
      have h_zero_in_inter : 0 ∈ A' ∩ B' := by simp [h_inter_zero]
      exact ⟨subset_add_left A' h_zero_in_inter.2, subset_add_right B' h_zero_in_inter.1⟩
    -- Finish the proof using the fact that A' and B' have intersection {0}
    -- and using translation invariance of volume.
    _ = volume (A' ∪ B') + volume (A' ∩ B') := by simp [h_inter_zero]
    _ = volume A' + volume B' := by
      rw [measure_union_add_inter]
      exact (hB_compact.add isCompact_singleton).measurableSet
    _ = volume A + volume B := by simp [A', B']

lemma brunn_minkowski_1d_infinite
    {A B C : Set ℝ} (ha : volume A = ⊤) (hb : B.Nonempty) (hc : A + B ⊆ C) :
    volume A + volume B ≤ volume C := calc
  volume A + volume B = volume (A + {hb.some}) := by simp [ha]  -- since both sides = ⊤
  _ ≤ volume (A + B) := measure_mono (add_subset_add_left (singleton_subset_iff.mpr hb.some_mem))
  _ ≤ volume C := measure_mono hc

lemma brunn_minkowski_1d
    {A B C : Set ℝ}
    (h : A + B ⊆ C)
    (hA_nonempty : A.Nonempty) (hA_measurable : MeasurableSet A)
    (hB_nonempty : B.Nonempty) (hB_measurable : MeasurableSet B)
    : volume A + volume B ≤ volume C := by

  -- Deal with the cases when A or B have infinite volume.
  by_cases hvolAfinite : volume A = ⊤
  · exact brunn_minkowski_1d_infinite hvolAfinite hB_nonempty h
  by_cases hvolBfinite : volume B = ⊤
  · rw [add_comm] at ⊢ h
    exact brunn_minkowski_1d_infinite hvolBfinite hA_nonempty h

  -- Use inner regularity of Lebesgue measure to reduce to the case of compact A, B
  rw [hA_measurable.measure_eq_iSup_isCompact_of_ne_top hvolAfinite,
    hB_measurable.measure_eq_iSup_isCompact_of_ne_top hvolBfinite]

  -- Want to prove:
  --   (⨆ K, ⨆ (_ : K ⊆ A), ⨆ (_ : IsCompact K), volume K)
  --   + (⨆ K, ⨆ (_ : K ⊆ B), ⨆ (_ : IsCompact K), volume K)
  --   ≤ volume C
  -- We'll proceed by rewriting the LHS.
  have combine_sup_conditions {A : Set ℝ} :
      (⨆ K, ⨆ (_ : K ⊆ A), ⨆ (_ : IsCompact K), volume K) =
      (⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K), volume K) := by
    simp only [iSup_and]
  simp only [combine_sup_conditions]

  -- First, add in a nonempty condition:
  -- e.g. sup_{K ⊆ A} vol(K) = sup_{K ⊆ A, K nonempty} vol(K).
  have sup_vol_eq_sup_nonempty_vol {A : Set ℝ} :
      ⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K), volume K =
      ⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K ∧ K.Nonempty), volume K := by
    apply le_antisymm
    · apply iSup_le; intro K
      apply iSup_le; intro hK
      by_cases h : K.Nonempty
      · apply le_iSup₂_of_le K (by simp [hK, h])
        exact le_refl (volume K)
      rw [not_nonempty_iff_eq_empty] at h
      simp [h]
    apply iSup_le; intro K
    apply iSup_le; intro hK
    apply le_iSup₂_of_le K
    · exact le_refl (volume K)
    simp [hK]
  simp only [sup_vol_eq_sup_nonempty_vol]

  -- Next, write the sum of sups as a sup of sums.
  -- sup_{K ⊆ A, K nonempty} vol(K) + sup_{L ⊆ B, L nonempty} vol(L)
  -- == sup_{K, L ⊆ A, K and L nonempty} vol(K) + vol(L).
  have combine_sups :
      (⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K ∧ K.Nonempty), volume K)
      + (⨆ L, ⨆ (_ : L ⊆ B ∧ IsCompact L ∧ L.Nonempty), volume L)
      = ⨆ K, ⨆ L,
        ⨆ (_ : K ⊆ A ∧ IsCompact K ∧ K.Nonempty),
        ⨆ (_ : L ⊆ B ∧ IsCompact L ∧ L.Nonempty),
        volume K + volume L :=
    biSup_add_biSup
      (by use {hA_nonempty.some}; simp [hA_nonempty.some_mem])
      (by use {hB_nonempty.some}; simp [hB_nonempty.some_mem])
  rw [combine_sups]

  -- Finish using brunn_minkowski_1d_compact.
  apply iSup_le; intro K; apply iSup_le; intro L
  apply iSup_le; intro ⟨hKsubA, hKcompact, hKnonempty⟩
  apply iSup_le; intro ⟨hLsubA, hLcompact, hLnonempty⟩
  have hKplusLsubC : K + L ⊆ C := calc
    K + L ⊆ A + L := add_subset_add_right hKsubA
    _ ⊆ A + B := add_subset_add_left hLsubA
    _ ⊆ C := h
  exact brunn_minkowski_1d_compact hKplusLsubC hKnonempty hKcompact hLnonempty hLcompact

-- Utilities
lemma vol_superlevelset_measurable (f : ℝ → ENNReal)
    : Measurable (fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ f x}) := by
  apply Antitone.measurable
  intro a b hab
  apply measure_mono
  simp only [setOf_subset_setOf]
  intro z hz
  calc
    ENNReal.ofReal a ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal hab
    _ ≤ f z := hz

-- This is the layer cake formula.
-- The version of this theorem in mathlib (MeasureTheory.lintegral_eq_lintegral_meas_lt)
-- is for a ℝ-valued function instead of ENNReal-valued function.
lemma layercake {f : ℝ → ENNReal} (hf_measurable : Measurable f) :
    ∫⁻ (x : ℝ), f x = ∫⁻ (t : ℝ) in Ioi 0, volume {x : ℝ | ENNReal.ofReal t ≤ f x} := by
  let ind (x t : ℝ) : ENNReal := if ENNReal.ofReal t ≤ f x then 1 else 0
  calc
    ∫⁻ (x : ℝ), f x = ∫⁻ (x : ℝ), ∫⁻ (t : ℝ) in Ioi 0, ind x t := by
      congr; ext x; symm
      calc
        ∫⁻ (t : ℝ) in Ioi 0, ind x t
            = ∫⁻ (t : ℝ) in Ioi 0, {t : ℝ | ENNReal.ofReal t ≤ f x}.indicator 1 t := by
          simp [ind, indicator]
        _ = ∫⁻ (t : ℝ) in {t : ℝ | ENNReal.ofReal t ≤ f x} ∩ (Ioi 0), 1 := by
          apply setLIntegral_indicator
          exact measurableSet_le ENNReal.measurable_ofReal measurable_const
        _ = volume {t : ℝ | ENNReal.ofReal t ≤ f x ∧ 0 < t} := by apply setLIntegral_one
        _ = f x := by
          by_cases hinf : f x = ⊤
          · simp only [hinf, le_top, true_and]; exact Real.volume_Ioi
          calc
            volume {t | ENNReal.ofReal t ≤ f x ∧ 0 < t}
                = volume {t | t ≤ (f x).toReal ∧ 0 < t} := by
              congr; ext t; simp only [and_congr_left_iff]; intro
              exact ENNReal.ofReal_le_iff_le_toReal hinf
            _ = volume (Ioc 0 (f x).toReal) := by congr; aesop
            _ = ENNReal.ofReal (f x).toReal := by simp
            _ = f x := ENNReal.ofReal_toReal_eq_iff.mpr hinf
    _ = ∫⁻ (t : ℝ) in Ioi 0, ∫⁻ (x : ℝ), ind x t := by
      apply lintegral_lintegral_swap
      exact Measurable.aemeasurable <|
        Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
    _ = ∫⁻ (t : ℝ) in Ioi 0, volume {x : ℝ | ENNReal.ofReal t ≤ f x} := by
      congr; ext t
      calc
        ∫⁻ (x : ℝ), ind x t = ∫⁻ (x : ℝ), {x : ℝ | ENNReal.ofReal t ≤ f x}.indicator 1 x := by
          simp [ind, indicator]
        _ = ∫⁻ (x : ℝ) in {x : ℝ | ENNReal.ofReal t ≤ f x}, 1 := by
          apply lintegral_indicator
          exact measurableSet_le measurable_const hf_measurable
        _ = volume {x | ENNReal.ofReal t ≤ f x} := by apply setLIntegral_one

lemma lintegral_eq_vol_superlevelset_lintegral_01
    {f : ℝ → ENNReal} (hf_bound : f ≤ 1) (hf_measurable : Measurable f)
    : ∫⁻ x, f x = ∫⁻ t in Ioo 0 1, (fun t ↦ volume {x | ENNReal.ofReal t ≤ f x}) t := by
  let vf := fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ f x}
  calc
    ∫⁻ x, f x = ∫⁻ t in Ioi 0, vf t := layercake hf_measurable
    _ = ∫⁻ t in (Ioo 0 1 ∪ Ici 1), vf t := by simp
    _ = (∫⁻ t in Ioo 0 1, vf t) + (∫⁻ t in Ici 1, vf t) :=
      lintegral_union measurableSet_Ici (by simp [disjoint_left])
    _ = ∫⁻ t in Ioo 0 1, vf t := by
      suffices ∫⁻ t in Ici 1, vf t = 0 by simp [this]
      rw [setLIntegral_eq_zero_iff measurableSet_Ici (vol_superlevelset_measurable f)]
      suffices ∀ x : ℝ, x ∈ Ioi 1 → volume {x_1 | ENNReal.ofReal x ≤ f x_1} = 0 by
        apply ae_of_mem_of_ae_of_mem_inter_Ioo; intros; filter_upwards; intro c _
        simp_all only [mem_Ioi, mem_Ici, mem_inter_iff, mem_Ioo]
        exact this c (by linarith)
      intro a ha
      suffices {x | ENNReal.ofReal a ≤ f x} = ∅ by rw [this]; exact measure_empty
      apply eq_empty_of_forall_notMem
      intro x hx
      have : 1 < f x := calc
        1 < ENNReal.ofReal a := ENNReal.one_lt_ofReal.mpr ha
        _ ≤ f x := hx
      exact absurd this (not_lt.mpr (hf_bound x))

-- A form of the weighted AM-GM inequality
lemma weighted_amgm {θ a b : ℝ} (hθ : 0 < θ ∧ θ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    : ((1-θ)^(1-θ) * θ^θ)⁻¹ * a^(1-θ) * b^θ ≤ a + b := calc
  ((1-θ)^(1-θ) * θ^θ)⁻¹ * a^(1-θ) * b^θ = ((1-θ)^(1-θ))⁻¹ * a^(1-θ) * (θ^θ)⁻¹ * b^θ := by grind
  _ = ((1-θ)⁻¹)^(1-θ) * a^(1-θ) * (θ⁻¹)^θ * b^θ := by
    rw [Real.inv_rpow (by linarith), Real.inv_rpow (by linarith)]
  _ = ((1-θ)⁻¹*a)^(1-θ) * (θ⁻¹*b)^θ := by
    rw [Real.mul_rpow (by simp only [inv_nonneg, sub_nonneg]; linarith) ha,
      Real.mul_rpow (by simp only [inv_nonneg]; linarith) hb]
    ring
  _ ≤ (1-θ)*((1-θ)⁻¹*a) + θ*(θ⁻¹*b) :=
    Real.geom_mean_le_arith_mean2_weighted
      (by linarith) (by linarith) (by simp [hθ.2, ha]) (by simp [hθ.1, hb]) (by ring)
  _ = a + b := by grind

-- Prekopa-Leindler in 1 dimension assuming sup norm 1.
lemma prekopa_leindler_1d_normalized
    {θ : ℝ} {f g h : ℝ → ENNReal}
    (hθ : 0 < θ ∧ θ < 1)
    (hf_measurable : Measurable f) (hf_sup1 : iSup f = 1)
    (hg_measurable : Measurable g) (hg_sup1 : iSup g = 1)
    (hh_measurable : Measurable h)
    (hfgh : ∀ x y, (f x) ^ (1 - θ) * (g y) ^ θ ≤ h (x + y))
    : ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ (∫⁻ x, h x) := by

  -- {f>t} + {g>t} ⊆ {h>t}
  have h_superlevelset_incl : ∀ t : ℝ, 0 < t →
      {x | ENNReal.ofReal t ≤ f x} + {x | ENNReal.ofReal t ≤ g x}
      ⊆ {x | ENNReal.ofReal t ≤ h x} := by
    intro t ht
    rw [add_subset_iff]
    intro x hx y hy
    simp only [mem_setOf_eq] at hx hy ⊢
    calc
      ENNReal.ofReal t = (ENNReal.ofReal t) ^ (1 - θ) * (ENNReal.ofReal t) ^ θ := by
        rw [← ENNReal.rpow_add (1-θ) θ (ne_of_gt (ENNReal.ofReal_pos.mpr ht)) ENNReal.ofReal_ne_top]
        simp
      _ ≤ f x ^ (1 - θ) * g y ^ θ := by
        gcongr
        · linarith
        linarith
      _ ≤ h (x + y) := hfgh x y

  -- vol({f>t}) + vol({g>t}) ≤ vol({h>t})
  let vf : ℝ → ENNReal := fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ f x}
  let vg : ℝ → ENNReal := fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ g x}
  let vh : ℝ → ENNReal := fun t : ℝ ↦ volume {x | ENNReal.ofReal t ≤ h x}

  have h_vol_ineq : ∀ t : ℝ, 0 < t ∧ t < 1 → vf t + vg t ≤ vh t := by
    intro t ht
    have superlevelset_nonempty {f : ℝ → ENNReal} (hf_sup1 : iSup f = 1)
        : {x | ENNReal.ofReal t ≤ f x}.Nonempty := by
      apply nonempty_def.mpr
      suffices ∃ x, x ∈ {x | ENNReal.ofReal t < f x} by
        simp only [mem_setOf_eq] at this ⊢
        rcases this with ⟨x, hx⟩
        use x
        exact le_of_lt hx
      simp only [mem_setOf_eq]
      apply exists_lt_of_lt_ciSup
      simp only [hf_sup1, ENNReal.ofReal_lt_one, ht.2]
    exact brunn_minkowski_1d
      (h_superlevelset_incl t ht.1)
      (superlevelset_nonempty hf_sup1) (measurableSet_le measurable_const hf_measurable)
      (superlevelset_nonempty hg_sup1) (measurableSet_le measurable_const hg_measurable)

  -- integrate the volume inequality
  -- ∫_0^1 vol({f>t}) + vol({g>t}) dt ≤ ∫_0^1 vol({h>t}) dt ≤ ∫_0^∞ vol({h>t}) dt
  have h_vol_ineq_integral :
      (∫⁻ t in Ioo 0 1, vf t) + (∫⁻ t in Ioo 0 1, vg t) ≤ ∫⁻ t in Ioi 0, vh t := calc
    (∫⁻ t in Ioo 0 1, vf t) + (∫⁻ t in Ioo 0 1, vg t)
        = ∫⁻ t in Ioo 0 1, (vf t + vg t) := by
      rw [lintegral_add_left (vol_superlevelset_measurable f)]
    _ ≤ ∫⁻ t in Ioo 0 1, vh t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with t ht
      exact h_vol_ineq t ht
    _ ≤ ∫⁻ t in Ioi 0, vh t := by apply lintegral_mono_set; grind

  -- "layer cake" formulas
  -- ∫ h = ∫_0^∞ vol({h>t}) dt, ∫ f = ∫_0^1 vol({f>t}) dt, ∫ g = ∫_0^1 vol({g>t}) dt
  let fint : ENNReal := ∫⁻ x, f x
  let gint : ENNReal := ∫⁻ x, g x
  let hint : ENNReal := ∫⁻ x, h x
  have hfint : fint = ∫⁻ t in Ioo 0 1, vf t :=
    have hf_bound : f ≤ 1 := by
      intro x; simp only [Pi.one_apply]; rw [← hf_sup1]; exact le_iSup_iff.mpr fun _ a ↦ a x
    lintegral_eq_vol_superlevelset_lintegral_01 hf_bound hf_measurable
  have hgint : gint = ∫⁻ t in Ioo 0 1, vg t :=
    have hg_bound : g ≤ 1 := by
      intro x; simp only [Pi.one_apply]; rw [← hg_sup1]; exact le_iSup_iff.mpr fun _ a ↦ a x
    lintegral_eq_vol_superlevelset_lintegral_01 hg_bound hg_measurable
  have hhint : hint = ∫⁻ t in Ioi 0, vh t := layercake hh_measurable

  -- implies ∫ f + ∫ g ≤ ∫ h
  have h_ineq_integral : fint + gint ≤ hint := by
    rw [← hhint, ← hfint, ← hgint] at h_vol_ineq_integral
    exact h_vol_ineq_integral

  -- quickly prove the result in the case of fint = ⊤ or gint = ⊤
  by_cases h_fint_eq_top : fint = ⊤
  · simp only [h_fint_eq_top, top_add, top_le_iff] at h_ineq_integral
    unfold fint at h_fint_eq_top; unfold hint at h_ineq_integral
    simp [h_fint_eq_top, h_ineq_integral]
  by_cases h_gint_eq_top : gint = ⊤
  · simp only [h_gint_eq_top, add_top, top_le_iff] at h_ineq_integral
    unfold gint at h_gint_eq_top; unfold hint at h_ineq_integral
    simp [h_gint_eq_top, h_ineq_integral]

  -- now fint and gint are both finite
  have weighted_amgm_factor_nonneg : 0 ≤ ((1-θ)^(1-θ) * θ^θ)⁻¹ := by
    rw [inv_nonneg]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) (1 - θ)) (Real.rpow_nonneg (by linarith) θ)

  calc
    ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * fint^(1-θ) * gint^θ =
        ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * ENNReal.ofReal ((fint^(1-θ)).toReal) * gint^θ := by
      congr; rw [ENNReal.ofReal_toReal]
      exact ENNReal.rpow_ne_top_of_nonneg (by linarith) h_fint_eq_top
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * ENNReal.ofReal (fint.toReal^(1-θ)) * gint^θ := by
      rw [← ENNReal.toReal_rpow]
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹ * fint.toReal^(1-θ)) * gint^θ := by
      rw [← ENNReal.ofReal_mul]; exact weighted_amgm_factor_nonneg
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹ * fint.toReal^(1-θ))
        * ENNReal.ofReal ((gint^θ).toReal) := by
      congr; rw [ENNReal.ofReal_toReal]
      exact ENNReal.rpow_ne_top_of_nonneg (by linarith) h_gint_eq_top
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹ * fint.toReal^(1-θ))
        * ENNReal.ofReal (gint.toReal^θ) := by
      rw [← ENNReal.toReal_rpow]
    _ = ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹ * fint.toReal^(1-θ) * gint.toReal^θ) := by
      rw [← ENNReal.ofReal_mul]
      exact mul_nonneg weighted_amgm_factor_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg (1-θ))
    _ ≤ ENNReal.ofReal (fint.toReal + gint.toReal) :=
      ENNReal.ofReal_le_ofReal (weighted_amgm hθ ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = ENNReal.ofReal (fint.toReal) + ENNReal.ofReal (gint.toReal) :=
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = fint + gint := by simp [h_fint_eq_top, h_gint_eq_top]
    _ ≤ hint := by exact h_ineq_integral


-- Prekopa-Leindler in 1 dimension assuming boundedness.
-- This removes the sup norm 1 assumption of prekopa_leindler_1d_normalized by scaling.
lemma prekopa_leindler_1d_bounded {θ : ℝ} {f g h : ℝ → ENNReal}
    (hθ : 0 < θ ∧ θ < 1)
    (hf_measurable : Measurable f) (hf_bounded : iSup f ≠ ⊤)
    (hg_measurable : Measurable g) (hg_bounded : iSup g ≠ ⊤)
    (hh_measurable : Measurable h)
    (hfgh : ∀ x y, (f x) ^ (1 - θ) * (g y) ^ θ ≤ h (x + y))
    : ENNReal.ofReal (((1-θ)^(1-θ) * θ^θ)⁻¹) * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by

  -- If f = 0 or g = 0, the conclusion follows easily.
  by_cases hf_zero : f = 0
  · aesop
  by_cases hg_zero : g = 0
  · aesop

  -- From here on, we have f ≠ 0 and g ≠ 0.
  let f' := fun x ↦ (f x) * (iSup f)⁻¹
  let g' := fun x ↦ (g x) * (iSup g)⁻¹
  let h' := fun x ↦ (h x) * ((iSup f)⁻¹)^(1-θ) * ((iSup g)⁻¹)^θ
  let fint := ∫⁻ x, f x
  let gint := ∫⁻ x, g x
  let hint := ∫⁻ x, h x
  let f'int := ∫⁻ x, f' x
  let g'int := ∫⁻ x, g' x
  let h'int := ∫⁻ x, h' x
  let factor : ENNReal := ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹

  have iSupf_ne_zero : iSup f ≠ 0 := iSup_nonzero_of_nonzero hf_zero
  have iSupg_ne_zero : iSup g ≠ 0 := iSup_nonzero_of_nonzero hg_zero
  have iSupf_pos : 0 < iSup f := pos_of_ne_zero iSupf_ne_zero
  have iSupg_pos : 0 < iSup g := pos_of_ne_zero iSupg_ne_zero
  have iSupf_pow_ne_zero : (iSup f)^(1-θ) ≠ 0 :=
    (ne_of_lt (ENNReal.rpow_pos_of_nonneg iSupf_pos (by linarith))).symm
  have iSupg_pow_ne_zero : (iSup g)^θ ≠ 0 :=
    (ne_of_lt (ENNReal.rpow_pos_of_nonneg iSupg_pos (by linarith))).symm
  have iSupf_pow_ne_top : (iSup f)^(1-θ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg' iSupf_pos hf_bounded
  have iSupg_pow_ne_top : (iSup g)^θ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg' iSupg_pos hg_bounded

  -- This is the result for the normalized functions f', g', h'.
  have normalized_result : factor * f'int^(1-θ) * g'int^θ ≤ h'int :=
    have f'_isup1 : iSup f' = 1 := by
      rw [← ENNReal.iSup_mul, ENNReal.mul_inv_cancel iSupf_ne_zero hf_bounded]
    have g'_isup1 : iSup g' = 1 := by
      rw [← ENNReal.iSup_mul, ENNReal.mul_inv_cancel iSupg_ne_zero hg_bounded]
    have hf'g'h' : ∀ x y, (f' x)^(1-θ) * (g' y)^θ ≤ h' (x + y) := by
      unfold f' g' h'
      intro x y
      calc
        (f x * (iSup f)⁻¹) ^ (1 - θ) * (g y * (iSup g)⁻¹) ^ θ
            = (f x)^(1 - θ) * ((iSup f)⁻¹) ^ (1 - θ) * (g y) ^ θ * ((iSup g)⁻¹)^θ := by
          rw [ENNReal.mul_rpow_of_nonneg, ENNReal.mul_rpow_of_nonneg]
          · ring
          · linarith
          linarith
        _ = (f x)^(1 - θ) * (g y) ^ θ * ((iSup f)⁻¹) ^ (1 - θ) * ((iSup g)⁻¹)^θ := by ring
        _ ≤ h' (x + y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hfgh x y) (by apply zero_le)) (by apply zero_le)
    prekopa_leindler_1d_normalized
      hθ
      (by fun_prop) f'_isup1
      (by fun_prop) g'_isup1
      (by fun_prop)
      hf'g'h'

  -- Manipulate the constant factors in normalized_result to obtain the final result for f, g, h.
  have f'int_to_fint : f'int = fint * (iSup f)⁻¹ := lintegral_mul_const (iSup f)⁻¹ hf_measurable
  have g'int_to_gint : g'int = gint * (iSup g)⁻¹ := lintegral_mul_const (iSup g)⁻¹ hg_measurable
  have h'int_to_hint : h'int = hint * (iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ := calc
    h'int = ∫⁻ x, ((h x) * (iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ) := by rfl
    _ = ∫⁻ x, ((h x) * ((iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ)) := by congr; ext x; ring
    _ = hint * ((iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ) := by rw [lintegral_mul_const]; exact hh_measurable
    _ = hint * (iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ := by ring

  change factor * fint^(1-θ) * gint^θ ≤ hint
  calc
    factor * fint^(1-θ) * gint^θ = factor * (f'int * iSup f)^(1-θ) * (g'int * iSup g)^θ := by
      rw [f'int_to_fint, g'int_to_gint]
      congr
      · exact (ENNReal.inv_mul_cancel_right iSupf_ne_zero hf_bounded).symm
      exact (ENNReal.inv_mul_cancel_right iSupg_ne_zero hg_bounded).symm
    _ = (factor * f'int^(1-θ) * g'int^θ) * ((iSup f)^(1-θ) * (iSup g)^θ) := by
      rw [ENNReal.mul_rpow_of_nonneg, ENNReal.mul_rpow_of_nonneg]
      · ring
      · linarith
      linarith
    _ ≤ h'int * ((iSup f)^(1-θ) * (iSup g)^θ) := by
      rw [ENNReal.mul_le_mul_iff_left]
      · exact normalized_result
      · rw [← pos_iff_ne_zero]; exact ENNReal.mul_pos iSupf_pow_ne_zero iSupg_pow_ne_zero
      · exact ENNReal.mul_ne_top iSupf_pow_ne_top iSupg_pow_ne_top
    _ = (hint * (iSup f)⁻¹^(1-θ) * (iSup g)⁻¹^θ) * ((iSup f)^(1-θ) * (iSup g)^θ) := by
      rw [h'int_to_hint]
    _ = hint * ((iSup f)⁻¹^(1-θ) * (iSup f)^(1-θ)) * ((iSup g)⁻¹^θ * (iSup g)^θ) := by ring
    _ = hint * (((iSup f)^(1-θ))⁻¹ * (iSup f)^(1-θ)) * (((iSup g)^θ)⁻¹ * (iSup g)^θ) := by
      congr
      · rw [ENNReal.inv_rpow]
      rw [ENNReal.inv_rpow]
    _ = hint * 1 * 1 := by
      congr
      · exact ENNReal.inv_mul_cancel iSupf_pow_ne_zero iSupf_pow_ne_top
      exact ENNReal.inv_mul_cancel iSupg_pow_ne_zero iSupg_pow_ne_top
    _ = hint := by ring

-- Prekopa-Leindler in 1 dimension. This removes the boundedness assumption of
-- prekopa_leindler_1d_bounded using an approximation argument.
lemma prekopa_leindler_1d {θ : ℝ} {f g h : ℝ → ENNReal}
    (hθ : 0 < θ ∧ θ < 1)
    (hf_measurable : Measurable f)
    (hg_measurable : Measurable g)
    (hh_measurable : Measurable h)
    (hfgh : ∀ x y, (f x) ^ (1 - θ) * (g y) ^ θ ≤ h (x + y))
    : ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹ * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by
  let c : ENNReal := ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹
  let f_bounded (n : ℕ) : ℝ → ENNReal := fun x ↦ min (f x) n
  let g_bounded (n : ℕ) : ℝ → ENNReal := fun x ↦ min (g x) n

  have f_bounded_mono : Monotone f_bounded := by
    intro _ _ hab; rw [Pi.le_def]; intro x; exact min_le_min_left (f x) (by simp [hab])
  have g_bounded_mono : Monotone g_bounded := by
    intro _ _ hab; rw [Pi.le_def]; intro x; exact min_le_min_left (g x) (by simp [hab])

  have f_as_sup : ∫⁻ x, f x = ⨆ n, ∫⁻ x, f_bounded n x := calc
    _ = ∫⁻ x, ⨆ n, f_bounded n x := by congr; ext; symm; apply iSup_min_nat
    _ = _ := lintegral_iSup (by fun_prop) f_bounded_mono
  have g_as_sup : ∫⁻ x, g x = ⨆ n, ∫⁻ x, g_bounded n x := calc
    _ = ∫⁻ x, ⨆ n, g_bounded n x := by congr; ext; symm; apply iSup_min_nat
    _ = _ := lintegral_iSup (by fun_prop) g_bounded_mono

  have result_for_bounded : ∀ n m,
      c * (∫⁻ x, f_bounded n x)^(1-θ) * (∫⁻ x, g_bounded m x)^θ ≤ ∫⁻ x, h x := by
    intro n m
    apply prekopa_leindler_1d_bounded hθ (by fun_prop) (iSup_min_nat_ne_top n _)
      (by fun_prop) (iSup_min_nat_ne_top m _) hh_measurable
    intro x y
    calc
      (f_bounded n x)^(1-θ) * (g_bounded m y)^θ ≤ (f x)^(1-θ) * (g y)^θ := by
        gcongr
        · linarith
        · aesop
        · linarith
        aesop
      _ ≤ h (x + y) := hfgh x y

  calc
    c * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ
        = c * (⨆ n, ∫⁻ x, f_bounded n x)^(1-θ) * (⨆ m, ∫⁻ x, g_bounded m x)^θ := by
      rw [f_as_sup, g_as_sup]
    _ = ⨆ n, c * (∫⁻ x, f_bounded n x)^(1-θ) * (⨆ m, ∫⁻ x, g_bounded m x)^θ := by
      rw [← ENNReal.iSup_mul, ← ENNReal.mul_iSup, iSup_rpow_of_pos (by linarith)]
    _ = ⨆ n, ⨆ m, c * (∫⁻ x, f_bounded n x)^(1-θ) * (∫⁻ x, g_bounded m x)^θ := by
      congr; ext; rw [← ENNReal.mul_iSup, iSup_rpow_of_pos hθ.1]
    _ ≤ ∫⁻ x, h x := by apply iSup₂_le; exact result_for_bounded

lemma lintegral_fin1 (F : (Fin 1 → ℝ) → ENNReal) :
    ∫⁻ v : (Fin 1 → ℝ), F v = ∫⁻ x : ℝ, F (fun _ ↦ x) := by
  exact MeasurePreserving.lintegral_map_equiv F (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

-- Append to the end of a vector
def append {d : ℕ} (x : Fin d → ℝ) (t : Fin 1 → ℝ) : Fin (d + 1) → ℝ :=
  fun i ↦ if h : i.val < d then x ⟨i.val, h⟩ else t default


lemma append_measurable {d : ℕ} (x : Fin d → ℝ) : Measurable (append x) := by
  unfold append
  apply measurable_pi_lambda
  intro
  split
  · fun_prop
  fun_prop


lemma append_measurable' {d : ℕ} (t : Fin 1 → ℝ) : Measurable (fun x : Fin d → ℝ ↦ append x t) := by
  unfold append
  apply measurable_pi_lambda
  intro
  split
  · fun_prop
  fun_prop

lemma append_linear {d : ℕ} (x1 y1 : Fin (d + 1) → ℝ) (x y : Fin 1 → ℝ)
    : append x1 x + append y1 y = append (x1 + y1) (x + y) := by
  unfold append
  aesop

-- Turn a function F : R^(d+1) → R into a function R^1 → R by fixing the first d components to x.
def fix {d : ℕ} (F : (Fin (d + 1) → ℝ) → ENNReal) (x : Fin d → ℝ) : (Fin 1 → ℝ) → ENNReal :=
  F ∘ (append x)


lemma fix_measurable {d : ℕ} {F : (Fin (d + 1) → ℝ) → ENNReal} (hF : Measurable F) (x : Fin d → ℝ)
    : Measurable (fix F x) := by
  exact hF.comp (append_measurable x)

lemma fix_apply {d : ℕ} (F : (Fin (d + 1) → ℝ) → ENNReal) (x : Fin d → ℝ) (y : Fin 1 → ℝ)
    : fix F x y = F (append x y) := by
  rfl

lemma lintegral_fix_eq_lmarginal {d : ℕ}
    (F : (Fin (d + 2) → ℝ) → ENNReal) (x1 : Fin (d + 1) → ℝ)
    : ∫⁻ y : Fin 1 → ℝ, (fix F x1) y = (∫⋯∫⁻_{⟨d+1, by simp⟩}, F) (append x1 default) := by
  have h_lmarginal_singleton := lmarginal_singleton F ⟨d+1, by simp⟩ (μ := fun _ ↦ volume)
  suffices ∫⁻ (y : ℝ), F (Function.update (append x1 default) ⟨d + 1, by simp⟩ y)
      = ∫⁻ (y : Fin 1 → ℝ), fix F x1 y by
    rw [congrFun h_lmarginal_singleton (append x1 default), this]
  rw [lintegral_fin1]
  unfold fix append Function.update
  simp_all only [Pi.default_def, eq_rec_constant, Fin.default_eq_zero, Fin.isValue, dite_eq_ite,
    Function.comp_apply]
  congr; ext; congr; ext i; split
  case e_f.isTrue => simp_all
  case e_f.isFalse h => simp [Fin.val_lt_last h]

lemma lintegral_fix_lintegral_eq_lintegral
    {d : ℕ} {f : (Fin (d + 2) → ℝ) → ENNReal} (hf_measurable : Measurable f) :
    ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ (t : Fin 1 → ℝ), (fix f x) t
    = ∫⁻ (x : Fin (d + 2) → ℝ), f x := by
  -- This proof works by rewriting the LHS until we can use the volume preserving
  -- measurable equivalence for piFinSuccAbove in mathlib.

  -- Rewrite the integral over Fin 1 → ℝ as an integral over ℝ
  have : ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ (t : Fin 1 → ℝ), (fix f x) t
      = ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ (t : ℝ), f (append x (fun _ ↦ t)) := by
    congr; ext; rw [lintegral_fin1]; rfl
  rw [this]

  -- Rewrite the iterated integral ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ (t : ℝ) ...
  -- as a single integral over ℝ × (Fin (d + 1) → ℝ). The order is swapped for compatibility with
  -- MeasurableEquiv.piFinSuccAbove.
  let equiv : (Fin (d + 2) → ℝ) ≃ᵐ ℝ × (Fin (d + 1) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) ↦ ℝ) (Fin.last (d + 1))
  let g : ℝ × (Fin (d + 1) → ℝ) → (Fin (d + 2) → ℝ) := fun tx ↦ (append tx.2 fun _ ↦ tx.1)
  have hg_eq_equiv_invFun : g = equiv.invFun := by aesop
  have hg_measurable : Measurable g := by rw [hg_eq_equiv_invFun]; exact equiv.measurable_invFun
  let f' : (ℝ × (Fin (d + 1) → ℝ)) → ENNReal := fun tx ↦ f (append tx.2 fun x ↦ tx.1)
  have hf'_measurable : Measurable f' := by
    apply Measurable.comp hf_measurable; unfold g at hg_measurable; exact hg_measurable
  rw [← MeasureTheory.lintegral_prod_symm' f' hf'_measurable]

  -- Clean up ∂volume.prod volume from lintegral_prod_symm'
  have : ∫⁻ (z : ℝ × (Fin (d + 1) → ℝ)), f' z ∂volume.prod volume
    = ∫⁻ (z : ℝ × (Fin (d + 1) → ℝ)), f' z := by rfl
  rw [this]

  -- Rewrite the integral over ℝ × (Fin (d + 1) → ℝ as an integral over Fin (d + 2) → ℝ
  rw [← MeasureTheory.lintegral_map hf_measurable hg_measurable]
  -- Use the fact that the equivalence is volume preserving
  congr
  rw [hg_eq_equiv_invFun]
  exact (MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (d + 2) ↦ ℝ) (Fin.last (d + 1))).symm.map_eq

def PLConditions (n : ℕ) (θ : ℝ) (f g h : (Fin n → ℝ) → ENNReal) : Prop :=
  0 < θ ∧ θ < 1 ∧
  Measurable f ∧ Measurable g ∧ Measurable h ∧
  (∀ x y, (f x)^(1-θ) * (g y)^θ ≤ h (x + y))

-- This is a small wrapper around prekopa_leindler_1d.
lemma prekopa_leindler_1d_fin1
    {θ : ℝ} {f g h : (Fin 1 → ℝ) → ENNReal} (hθfgh : PLConditions 1 θ f g h)
    : ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹ * (∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ ≤ ∫⁻ x, h x := by
  let ⟨hθ0, hθ1, hf_measurable, hg_measurable, hh_measurable, hfgh⟩ := hθfgh
  rw [lintegral_fin1 f, lintegral_fin1 g, lintegral_fin1 h]
  exact prekopa_leindler_1d
    ⟨hθ0, hθ1⟩
    (by fun_prop)
    (by fun_prop)
    (by fun_prop)
    (fun x y ↦ hfgh (fun _ ↦ x) (fun _ ↦ y))

-- The Prekopa-Leindler inequality in arbitrary dimension, proved using induction over dimension.
theorem prekopa_leindler
    {d : ℕ} {θ : ℝ} {f g h : (Fin (d + 1) → ℝ) → ENNReal} (hθfgh : PLConditions (d + 1) θ f g h)
    : ENNReal.ofReal ((1 - θ) ^ ((d + 1) * (1 - θ)) * θ ^ ((d + 1) * θ))⁻¹
      * (∫⁻ x, f x) ^ (1 - θ) * (∫⁻ x, g x) ^ θ ≤ ∫⁻ x, h x := by

  induction d using Nat.case_strong_induction_on with
  | hz => simpa using (prekopa_leindler_1d_fin1 hθfgh)
  | hi d hd =>

  -- The goal is to prove the result for Fin (d + 2) → ℝ.
  let ⟨hθ0, hθ1, hf_measurable, hg_measurable, hh_measurable, hfgh⟩ := hθfgh

  -- The inductive hypotheses for Fin 1 → ℝ and Fin (d + 1) → ℝ
  have hyp_0 : ∀ {f g h : (Fin 1 → ℝ) → ENNReal}, PLConditions 1 θ f g h →
      ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)⁻¹
      * (∫⁻ (x : Fin 1 → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin 1 → ℝ), g x)^θ
      ≤ ∫⁻ (x : Fin 1 → ℝ), h x := by
    have := hd 0
    simp_all
  have hyp_d : ∀ {f g h : (Fin (d + 1) → ℝ) → ENNReal}, PLConditions (d + 1) θ f g h →
      ENNReal.ofReal ((1-θ)^((d+1)*(1-θ)) * θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 1) → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin (d + 1) → ℝ), g x)^θ
      ≤ ∫⁻ (x : Fin (d + 1) → ℝ), h x := by
    have := hd d
    simp_all

  -- F, G, H are f, g, h with the last coordinate marginalized out
  let F : (Fin (d + 1) → ℝ) → ENNReal := fun x1 ↦ ∫⁻ x, (fix f x1) x
  let G : (Fin (d + 1) → ℝ) → ENNReal := fun x1 ↦ ∫⁻ x, (fix g x1) x
  let H : (Fin (d + 1) → ℝ) → ENNReal :=
    fun x1 ↦ ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ) * ∫⁻ x, (fix h x1) x
  -- F', G', H' are F, G, H written using lmarginal, to use theorems written for lmarginal
  let F' : (Fin (d + 1) → ℝ) → ENNReal :=
    fun x1 ↦ (∫⋯∫⁻_{⟨d + 1, by simp⟩}, f ∂fun _ ↦ volume) (append x1 default)
  let G' : (Fin (d + 1) → ℝ) → ENNReal :=
    fun x1 ↦ (∫⋯∫⁻_{⟨d + 1, by simp⟩}, g ∂fun _ ↦ volume) (append x1 default)
  let H' : (Fin (d + 1) → ℝ) → ENNReal :=
    fun x1 ↦ ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)
      * (∫⋯∫⁻_{⟨d + 1, by simp⟩}, h ∂fun _ ↦ volume) (append x1 default)
  have h_F_eq_F' : F = F' := by unfold F F'; ext; rw [lintegral_fix_eq_lmarginal]
  have h_G_eq_G' : G = G' := by unfold G G'; ext; rw [lintegral_fix_eq_lmarginal]
  have h_H_eq_H' : H = H' := by unfold H H'; ext; rw [lintegral_fix_eq_lmarginal]
  -- Apply the inductive hypothesis to F, G, H
  have hF_measurable : Measurable F := by
    rw [h_F_eq_F']; unfold F'
    apply Measurable.comp'
    · apply Measurable.lmarginal; exact hf_measurable
    exact append_measurable' _
  have hG_measurable : Measurable G := by
    rw [h_G_eq_G']; unfold G'
    apply Measurable.comp'
    · apply Measurable.lmarginal; exact hg_measurable
    exact append_measurable' _
  have hH_measurable : Measurable H := by
    rw [h_H_eq_H']; unfold H'
    apply Measurable.comp'
    · fun_prop
    apply Measurable.comp'
    · apply Measurable.lmarginal; exact hh_measurable
    exact append_measurable' _
  have factor_pos : 0 < (1-θ)^(1-θ)*θ^θ :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) (1-θ)) (Real.rpow_pos_of_pos (by linarith) θ)
  have fix_plconditions : ∀ x1 y1 : Fin (d + 1) → ℝ,
      PLConditions 1 θ (fix f x1) (fix g y1) (fix h (x1 + y1)) := by
    intro x1 y1
    exact ⟨
      hθ0, hθ1, fix_measurable hf_measurable x1, fix_measurable hg_measurable y1, fix_measurable hh_measurable (x1+y1), by
        intro x y
        rw [fix_apply, fix_apply, fix_apply]
        have h_result : f (append x1 x)^(1-θ) * g (append y1 y)^θ ≤ h (append x1 x + append y1 y) :=
          hfgh (append x1 x) (append y1 y)
        rw [append_linear x1 y1 x y] at h_result
        exact h_result
    ⟩
  have marginal_pl_condition : ∀ x1 y1 : Fin (d + 1) → ℝ,
      (F x1)^(1-θ) * (G y1)^θ ≤ H (x1 + y1) := by
    intro x1 y1
    calc
      (F x1)^(1-θ) * (G y1)^θ = 1 * (F x1)^(1-θ) * (G y1)^θ := by ring
      _ = (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ) * (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹)
          * (F x1)^(1-θ) * (G y1)^θ := by
        congr
        symm
        exact ENNReal.mul_inv_cancel
          (ENNReal.ofReal_ne_zero_iff.mpr factor_pos) (Ne.symm ENNReal.top_ne_ofReal)
      _ = (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ) * ENNReal.ofReal ((1 - θ)^(1-θ)*θ^θ)⁻¹)
          * (F x1)^(1-θ) * (G y1)^θ := by
        congr
        rw [ENNReal.ofReal_inv_of_pos (by linarith)]
      _ = ENNReal.ofReal ((1-θ)^(1-θ) * θ^θ)
          * (ENNReal.ofReal ((1 - θ)^(1-θ)*θ^θ)⁻¹ * (F x1)^(1-θ) * (G y1)^θ) := by
        ring
      _ ≤ H (x1 + y1) := by
        rw [ENNReal.mul_le_mul_iff_right
          (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
          (by simp only [ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true])]
        exact hyp_0 (fix_plconditions x1 y1)
  have result_d : ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 1) → ℝ), F x)^(1-θ)
      * (∫⁻ (x : Fin (d + 1) → ℝ), G x)^θ
      ≤ ∫⁻ (x : Fin (d + 1) → ℝ), H x :=
    hyp_d ⟨hθ0, hθ1, hF_measurable, hG_measurable, hH_measurable, marginal_pl_condition⟩

  -- Now perform manipulations and use Fubini-Tonelli to conclude the theorem for f, g, h.
  have result_d_2 : (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹ *
      (ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 2) → ℝ), f x)^(1-θ) *
      (∫⁻ (x : Fin (d + 2) → ℝ), g x)^θ) ≤ ∫⁻ (x : Fin (d + 2) → ℝ), h x := by
    unfold F G H at result_d
    have extract_constant :
        ∫⁻ (x : Fin (d + 1) → ℝ), ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ) * ∫⁻ t, (fix h x) t
        = ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ) * ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ t, (fix h x) t := by
      rw [lintegral_const_mul']
      exact Ne.symm ENNReal.top_ne_ofReal
    rw [lintegral_fix_lintegral_eq_lintegral hf_measurable,
      lintegral_fix_lintegral_eq_lintegral hg_measurable,
      extract_constant,
      lintegral_fix_lintegral_eq_lintegral hh_measurable,
      ← ENNReal.inv_mul_le_iff
        (ENNReal.ofReal_ne_zero_iff.mpr factor_pos) (Ne.symm ENNReal.top_ne_ofReal)] at result_d
    exact result_d
  have rewrite_lhs_of_result_d_2 :
      (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹ * (ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 2) → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin (d + 2) → ℝ), g x)^θ)
      = (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹ * ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 2) → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin (d + 2) → ℝ), g x)^θ := by ring
  have combine_consts_of_result_d_2 : (ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ))⁻¹
      * ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹ =
      ENNReal.ofReal ((1-θ)^((d+2)*(1-θ))*θ^((d+2)*θ))⁻¹ := calc
    _ = ENNReal.ofReal ((1-θ)^(1-θ)*θ^θ)⁻¹
        * ENNReal.ofReal ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹ := by
      congr; exact Eq.symm (ENNReal.ofReal_inv_of_pos factor_pos)
    _ = ENNReal.ofReal (((1-θ)^(1-θ)*θ^θ)⁻¹ * ((1-θ)^((d+1)*(1-θ))*θ^((d+1)*θ))⁻¹) :=
      Eq.symm (ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt factor_pos)))
    _ = ENNReal.ofReal (((1-θ)^(1-θ)*(1-θ)^((d+1)*(1-θ))) * (θ^θ * θ^((d+1)*θ)))⁻¹ := by grind
    _ = ENNReal.ofReal ((1-θ)^((d+2)*(1-θ))*θ^((d+2)*θ))⁻¹ := by
      congr
      · exact Eq.symm <| Real.rpow_of_add_eq
          (by linarith) (ne_of_gt <| mul_pos (by linarith) (by linarith)) (by grind)
      exact Eq.symm <| Real.rpow_of_add_eq
        (by linarith) (ne_of_gt <| mul_pos (by linarith) (by linarith)) (by grind)
  have result_d_3 : ENNReal.ofReal ((1-θ)^((d+2)*(1-θ))*θ^((d+2)*θ))⁻¹
      * (∫⁻ (x : Fin (d + 2) → ℝ), f x) ^ (1 - θ) * (∫⁻ (x : Fin (d + 2) → ℝ), g x) ^ θ ≤
      ∫⁻ (x : Fin (d + 2) → ℝ), h x := by
    rw [rewrite_lhs_of_result_d_2, combine_consts_of_result_d_2] at result_d_2
    exact result_d_2
  have rewrite_const_of_result_d_3 :
      ENNReal.ofReal ((1-θ)^((d+2)*(1-θ))*θ^((d+2)*θ))⁻¹ =
      ENNReal.ofReal ((1-θ)^((↑(d+1)+1)*(1-θ))*θ^((↑(d+1)+1)*θ))⁻¹ := by
    congr 5
    · simp only [Nat.cast_add, Nat.cast_one]
      ring
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  change ENNReal.ofReal ((1-θ)^((↑(d+1)+1)*(1-θ))*θ^((↑(d+1)+1)*θ))⁻¹
    * (∫⁻ (x : Fin (d + 2) → ℝ), f x)^(1-θ) * (∫⁻ (x : Fin (d + 2) → ℝ), g x)^θ
    ≤ ∫⁻ (x : Fin (d + 2) → ℝ), h x
  rw [rewrite_const_of_result_d_3] at result_d_3
  exact result_d_3
end

-- Source module: WeightedPL
section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace MO491049.Gaussian

theorem dilate_integral {n : ℕ} {r : ℝ} (hr : 0 < r)
    {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (r⁻¹ • x)) = ENNReal.ofReal (r ^ n) * ∫⁻ x, f x := by
  rw [← lintegral_map hf (measurable_const_smul r⁻¹), Measure.map_addHaar_smul volume (inv_ne_zero hr.ne')]
  simp [Module.finrank_pi, abs_of_pos (pow_pos hr n), lintegral_smul_measure]

theorem weighted {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    {f g h : (Fin (d+1) → ℝ) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hpoint : ∀ x y, (f x)^(1-θ) * (g y)^θ ≤ h ((1-θ) • x + θ • y)) :
    (∫⁻ x, f x) ^ (1-θ) * (∫⁻ x, g x) ^ θ ≤ ∫⁻ x, h x := by
  have hs : 0 < 1-θ := sub_pos.mpr hθ'
  let F (x : Fin (d+1) → ℝ) := f ((1-θ)⁻¹ • x)
  let G (x : Fin (d+1) → ℝ) := g (θ⁻¹ • x)
  have hcond : PLConditions (d+1) θ F G h := by
    refine ⟨hθ,hθ',hf.comp (measurable_const_smul _),hg.comp (measurable_const_smul _),hh,?_⟩
    intro x y
    simpa only [F,G,smul_smul,mul_inv_cancel₀ hs.ne',mul_inv_cancel₀ hθ.ne',one_smul]
      using hpoint ((1-θ)⁻¹ • x) (θ⁻¹ • y)
  have hpl := prekopa_leindler hcond
  dsimp only [F,G] at hpl
  rw [dilate_integral hs hf, dilate_integral hθ hg, ENNReal.mul_rpow_of_nonneg _ _ hs.le,
    ENNReal.mul_rpow_of_nonneg _ _ hθ.le] at hpl
  let c := (1-θ)^(((d:ℝ)+1)*(1-θ)) * θ^(((d:ℝ)+1)*θ)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hθ _)
  have hcform : ENNReal.ofReal ((1-θ)^(d+1)) ^ (1-θ) * ENNReal.ofReal (θ^(d+1)) ^ θ
      = ENNReal.ofReal c := by
    rw [ENNReal.ofReal_rpow_of_pos (pow_pos hs _), ENNReal.ofReal_rpow_of_pos (pow_pos hθ _),
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (pow_pos hs _) _).le]
    congr 1
    dsimp [c]
    rw [← Real.rpow_natCast_mul hs.le, ← Real.rpow_natCast_mul hθ.le]
    simp
  change ENNReal.ofReal c⁻¹ * _ * _ ≤ _ at hpl
  calc
    _ = (ENNReal.ofReal c⁻¹ * ENNReal.ofReal c) *
        ((∫⁻ x, f x)^(1-θ) * (∫⁻ x, g x)^θ) := by
      rw [← ENNReal.ofReal_mul (inv_pos.mpr hc).le, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one,one_mul]
    _ ≤ _ := by
      rw [← hcform]
      convert hpl using 1 <;> ac_rfl

end MO491049.Gaussian
end
end

-- Source module: GaussianPL
section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace MO491049.Gaussian

/-- The normalization constant can be included in the constant term of the log density. -/
def gaussianWeight {n : ℕ} (C : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (C - (∑ i, x i ^ 2)/2))

theorem gaussianWeight_measurable {n : ℕ} (C : ℝ) : Measurable (@gaussianWeight n C) := by
  unfold gaussianWeight
  fun_prop

theorem gaussianWeight_logConcave {n : ℕ} (C : ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (x y : Fin n → ℝ) :
    (gaussianWeight C x)^(1-θ) * (gaussianWeight C y)^θ ≤
      gaussianWeight C ((1-θ) • x + θ • y) := by
  unfold gaussianWeight
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← Real.exp_mul, ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hpt (i : Fin n) : (((1-θ) • x + θ • y) i)^2 ≤ (1-θ)*(x i)^2 + θ*(y i)^2 := by
    change ((1-θ)*x i + θ*y i)^2 ≤ _
    nlinarith only [mul_nonneg (mul_nonneg hθ.le (sub_nonneg.mpr hθ'.le)) (sq_nonneg (x i-y i))]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hpt i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  nlinarith only [hsum]

/-- Prékopa's inequality for centered standard Gaussian density and measurable sets. -/
theorem weighted_sets {d : ℕ} (C : ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    {S T U : Set (Fin (d+1) → ℝ)} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hu : MeasurableSet U) (hmix : ∀ x ∈ S, ∀ y ∈ T, (1-θ) • x + θ • y ∈ U) :
    (∫⁻ x in S, gaussianWeight C x)^(1-θ) * (∫⁻ x in T, gaussianWeight C x)^θ ≤
      ∫⁻ x in U, gaussianWeight C x := by
  classical
  rw [← lintegral_indicator hs, ← lintegral_indicator ht, ← lintegral_indicator hu]
  apply weighted hθ hθ' ((gaussianWeight_measurable C).indicator hs)
    ((gaussianWeight_measurable C).indicator ht) ((gaussianWeight_measurable C).indicator hu)
  intro x y
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ T
    · simpa only [Set.indicator_of_mem hx,Set.indicator_of_mem hy,
        Set.indicator_of_mem (hmix x hx y hy)] using gaussianWeight_logConcave C hθ hθ' x y
    · simp [Set.indicator_of_notMem hy,ENNReal.zero_rpow_of_pos hθ]
  · simp [Set.indicator_of_notMem hx,ENNReal.zero_rpow_of_pos (sub_pos.mpr hθ')]

end MO491049.Gaussian
end
end

-- Source module: Orthant
section
open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace MO491049.Finite

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

def lowerSet (Y : ι → Ω → ℝ) (a : ι → ℝ) : Set Ω := {ω | ∀ i, Y i ω ≤ a i}

theorem lowerSet_measurable {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (a : ι → ℝ) :
    MeasurableSet (lowerSet Y a) := by
  simp only [lowerSet,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_le (hY i) measurable_const)

omit [MeasurableSpace Ω] [Fintype ι] in
theorem lowerSet_mono (Y : ι → Ω → ℝ) {a b : ι → ℝ} (h : a ≤ b) :
    lowerSet Y a ⊆ lowerSet Y b := fun _ hw i => (hw i).trans (h i)

/-- Even if there are atoms, superlevel sets of the joint lower-orthant probability
are closed. This gives attainment of finite box-constrained budget problems. -/
theorem closed_threshold (P : Measure Ω) [IsFiniteMeasure P]
    {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (r : ℝ) :
    IsClosed {a : ι → ℝ | r ≤ P.real (lowerSet Y a)} := by
  apply IsSeqClosed.isClosed
  intro a b hr ht
  let δ (m : ℕ) := (1:ℝ)/((m:ℝ)+1)
  let S (m : ℕ) := lowerSet Y (fun i => b i + δ m)
  have dpos (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have anti : Antitone S := by
    intro i j hij
    apply lowerSet_mono
    intro k
    dsimp [δ]
    gcongr
  have exactSet : (⋂ m, S m) = lowerSet Y b := by
    ext ω
    constructor
    · intro h i
      have lim := (tendsto_const_nhds (x:=b i) (f:=(atTop : Filter ℕ))).add hδ
      simp only [add_zero] at lim
      exact ge_of_tendsto' lim (fun m => (Set.mem_iInter.mp h m : ω ∈ S m) i)
    · intro h
      exact Set.mem_iInter.mpr fun m i => (h i).trans (le_add_of_nonneg_right (dpos m).le)
  have lim := tendsto_measure_iInter_atTop
    (μ:=P) (fun m => (lowerSet_measurable hY (fun i => b i + δ m)).nullMeasurableSet)
    anti ⟨0,measure_ne_top _ _⟩
  rw [exactSet] at lim
  have r_le (m : ℕ) : r ≤ P.real (S m) := by
    have hev : ∀ᶠ n in atTop, ∀ i, a n i < b i+δ m := by
      rw [Filter.eventually_all]
      intro i
      exact ((tendsto_pi_nhds.mp ht) i).eventually_lt_const (lt_add_of_pos_right _ (dpos m))
    obtain ⟨n,hn⟩ := hev.exists
    exact (hr n).trans (measureReal_mono (lowerSet_mono Y (fun i => (hn i).le)))
  exact ge_of_tendsto' (ENNReal.tendsto_toReal (measure_ne_top _ _) |>.comp lim) r_le

/-- The finite problem with a height cap and a total budget has an optimizer. -/
theorem box_attains (P : Measure Ω) [IsFiniteMeasure P]
    {Y : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A) :
    let F := (Set.Icc (fun _ : ι => (0 : ℝ)) (fun _ => H)) ∩
      {a | (∑ i, a i) ≤ A}
    ∃ a ∈ F, IsMaxOn (fun b => P.real (lowerSet Y b)) F a := by
  intro F
  have hsum : Continuous (fun a : ι → ℝ => ∑ i, a i) := by fun_prop
  have compact : IsCompact F := isCompact_Icc.inter_right (isClosed_le hsum continuous_const)
  have inhabited : F.Nonempty := by
    refine ⟨0, ⟨le_rfl, fun _ => hH⟩, ?_⟩
    simpa using hA
  apply UpperSemicontinuousOn.exists_isMaxOn inhabited compact
  exact (upperSemicontinuous_iff_isClosed_preimage.mpr (closed_threshold P hY)).upperSemicontinuousOn F

end MO491049.Finite
end
end

-- Source module: FiniteGaussian
section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace MO491049.Gaussian

/-- Orthant probabilities are log-concave under every linear image of Gaussian
Lebesgue density. Rank deficiency in the observed linear functionals is allowed. -/
theorem orthant_linear_image {d : ℕ} {ι : Type*} [Fintype ι] {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (C : ℝ)
    (L : (Fin (d+1) → ℝ) →L[ℝ] (ι → ℝ)) (a b : ι → ℝ) :
    let U (z : ι → ℝ) := {x | L x ≤ z}
    let Q (z : ι → ℝ) := ∫⁻ x in U z, gaussianWeight C x
    (Q a)^(1-θ) * (Q b)^θ ≤ Q ((1-θ) • a + θ • b) := by
  intro U Q
  have hm (z : ι → ℝ) : MeasurableSet (U z) := by
    exact MO491049.Finite.lowerSet_measurable
      (Y:=fun i x => L x i) (fun i => (measurable_pi_apply i).comp L.continuous.measurable) z
  apply weighted_sets C hθ hθ' (hm a) (hm b) (hm _)
  intro x hx y hy
  change L ((1-θ) • x + θ • y) ≤ _
  rw [map_add,map_smul,map_smul]
  intro i
  change (1-θ)*L x i + θ*L y i ≤ (1-θ)*a i + θ*b i
  exact add_le_add (mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr hθ'.le))
    (mul_le_mul_of_nonneg_left (hy i) hθ.le)

end MO491049.Gaussian
end
end

-- Source module: FiniteRep
section
open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped MatrixOrder
namespace MO491049.Dyadic
noncomputable section

theorem centered_euclidean_rep {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsGaussian μ]
    (hm : ∫ x, x ∂μ = 0) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      (stdGaussian _).map L = μ := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let S := LinearMap.toMatrix₂ b b (covarianceBilin μ).toBilinForm
  have hS : S.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      simpa only [S,LinearMap.toMatrix₂_apply,star_trivial,
        ContinuousLinearMap.toBilinForm_apply] using (covarianceBilin_comm (μ:=μ) (b j) (b i))
    · intro v
      rw [show star v = v by simp]
      change 0 ≤ v ⬝ᵥ LinearMap.BilinForm.toMatrix b (covarianceBilin μ).toBilinForm *ᵥ v
      rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
      exact covarianceBilin_self_nonneg _
  have heq : μ = multivariateGaussian 0 S := by
    apply IsGaussian.ext
    · simpa only [id_eq, integral_id_multivariateGaussian] using hm
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis b fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_multivariateGaussian hS]
    simp [b, S]
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S), ?_⟩
  rw [heq, multivariateGaussian]
  simp

theorem centered_gaussian_linear_image {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsGaussian μ]
    (hm : ∫ x, x ∂μ = 0) :
    ∃ L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).map L = μ := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ _).toContinuousLinearEquiv
  let T := e.symm.toContinuousLinearMap
  let ν := μ.map T
  have : IsGaussian ν := inferInstanceAs (IsGaussian (μ.map T))
  have hν : ∫ x, x ∂ν = 0 := by
    change ∫ x, x ∂(μ.map T) = 0
    rw [ContinuousLinearMap.integral_id_map, hm, map_zero]
    exact IsGaussian.integrable_id
  obtain ⟨D,hD⟩ := centered_euclidean_rep ν hν
  refine ⟨e.toContinuousLinearMap.comp (D.comp T), ?_⟩
  have hT : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map T = stdGaussian _ :=
    map_pi_eq_stdGaussian
  change (Measure.pi _).map (e ∘ D ∘ T) = μ
  rw [← Measure.map_map (by fun_prop : Measurable (e : _ → _)) (by fun_prop),
    ← Measure.map_map D.continuous.measurable T.continuous.measurable, hT,hD]
  change (μ.map T).map e = μ
  rw [Measure.map_map e.continuous.measurable T.continuous.measurable]
  simp [T,Function.comp_def]

end
end MO491049.Dyadic
end

-- Source module: StdDensity
section
open MeasureTheory ProbabilityTheory
namespace MO491049.Dyadic
noncomputable section

def stdLogConstant (n : ℕ) : ℝ := n * Real.log (Real.sqrt (2*Real.pi))⁻¹

theorem std_density_value {n : ℕ} (x : Fin n → ℝ) :
    (∏ i, gaussianPDFReal 0 1 (x i)) =
    Real.exp (stdLogConstant n - ∑ i, (x i)^2/2) := by
  have hr : 0 < (Real.sqrt (2*Real.pi))⁻¹ := by positivity
  have hval (u : ℝ) : gaussianPDFReal 0 1 u =
      Real.exp (Real.log (Real.sqrt (2*Real.pi))⁻¹ - u^2/2) := by
    rw [Real.exp_sub, Real.exp_log hr, gaussianPDFReal]
    simp [Real.exp_neg, div_eq_mul_inv]
  simp_rw [hval]
  rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [stdLogConstant]

theorem std_gaussian_pi_density (n : ℕ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
    (volume : Measure (Fin n → ℝ)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (stdLogConstant n - ∑ i, (x i)^2/2))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [← std_density_value]
  rw [volume_pi, Measure.restrict_pi_pi]
  have hi (i : Fin n) : Integrable (gaussianPDFReal 0 1) (volume.restrict (s i)) :=
    (integrable_gaussianPDFReal 0 1).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (.fintype_prod hi)
    (ae_of_all _ (fun x => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ (x i)))),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  apply Finset.prod_congr rfl
  intro i hi'
  rw [gaussianReal_of_var_ne_zero _ (by norm_num),withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (gaussianPDFReal_nonneg _ _))

end
end MO491049.Dyadic
end

-- Source module: AllTimes
section
open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace MO491049.Finite

/-- The full intersection of arbitrary closed evaluation tests on a separable path
space is determined by a sequence of observation times, even for discontinuous barriers. -/
theorem countable_observations {X ι : Type*} [Nonempty ι] [TopologicalSpace X]
    [SecondCountableTopology X] (E : ι → Set X) (hc : ∀ i, IsClosed (E i)) :
    ∃ t : ℕ → ι, (⋂ i, E i) = ⋂ n, E (t n) := by
  classical
  obtain ⟨T,hT,heq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i => (E i)ᶜ) (fun i => (hc i).isOpen_compl)
  let j := Classical.arbitrary ι
  obtain ⟨t,ht⟩ := (hT.insert j).exists_eq_range (Set.insert_nonempty j T)
  refine ⟨t,Set.Subset.antisymm (fun _ hx => Set.mem_iInter.mpr fun n => Set.mem_iInter.mp hx _) ?_⟩
  intro x hx
  apply Set.mem_iInter.mpr
  intro i
  by_contra hb
  have xm : x ∈ ⋃ i, (E i)ᶜ := Set.mem_iUnion.mpr ⟨i,hb⟩
  rw [← heq] at xm
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp xm
  obtain ⟨hkT,hbad⟩ := Set.mem_iUnion.mp hk
  have hkr : k ∈ range t := ht ▸ Set.mem_insert_of_mem j hkT
  obtain ⟨n,rfl⟩ := hkr
  exact hbad (Set.mem_iInter.mp hx n)

/-- Extend finite-dimensional multiplicative probability bounds to all observation
times. Only the target family must be closed in the common path space. -/
theorem lift_finite_bounds {X ι : Type*} [Nonempty ι] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] (E : ι → Set X) (hc : ∀ i, IsClosed (E i))
    (v : ℝ≥0∞) (hfin : ∀ (n : ℕ) (t : Fin (n+1) → ι), v ≤ P (⋂ j, E (t j))) :
    v ≤ P (⋂ i, E i) := by
  classical
  obtain ⟨t,ht⟩ := countable_observations E hc
  let D (n : ℕ) := ⋂ j : Fin (n+1), E (t j.val)
  have ha : Antitone D := by
    intro n m hnm x hx
    exact Set.mem_iInter.mpr fun j => Set.mem_iInter.mp hx ⟨j.val,by omega⟩
  have hi : (⋂ n, D n) = ⋂ n, E (t n) := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iInter.mpr fun n => Set.mem_iInter.mp (Set.mem_iInter.mp hx n) ⟨n,by omega⟩
    · intro hx
      exact Set.mem_iInter.mpr fun _ => Set.mem_iInter.mpr fun j => Set.mem_iInter.mp hx _
  have lim := tendsto_measure_iInter_atTop (μ:=P)
    (fun n => (MeasurableSet.iInter (fun j : Fin (n+1) => (hc (t j.val)).measurableSet)).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [ht,← hi]
  exact ge_of_tendsto' lim (fun n => hfin n (fun j => t j.val))

end MO491049.Finite
end
end

-- Source module: ActualGaussian
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MO491049.Gaussian

/-- Every finite centered Gaussian law, including singular ones, has a log-concave joint CDF. -/
theorem centered_orthant {d : ℕ} (μ : Measure (Fin (d+1) → ℝ)) [IsGaussian μ]
    (hm : ∫ x, x ∂μ = 0) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (a b : Fin (d+1) → ℝ) :
    (μ (Iic a))^(1-θ) * (μ (Iic b))^θ ≤ μ (Iic ((1-θ) • a + θ • b)) := by
  obtain ⟨L,hL⟩ := MO491049.Dyadic.centered_gaussian_linear_image μ hm
  let C := MO491049.Dyadic.stdLogConstant (d+1)
  have prob (z : Fin (d+1) → ℝ) :
      μ (Iic z) = ∫⁻ x in {x | L x ≤ z}, gaussianWeight C x := by
    rw [← hL,Measure.map_apply L.continuous.measurable measurableSet_Iic,
      MO491049.Dyadic.std_gaussian_pi_density,withDensity_apply _ (L.continuous.measurable measurableSet_Iic)]
    simp only [gaussianWeight,C,Finset.sum_div]
    rfl
  rw [prob,prob,prob]
  exact orthant_linear_image hθ hθ' C L a b

/-- The all-times event for an arbitrary deterministic barrier on a second-countable
path space inherits log-concavity from centered joint Gaussian evaluation laws. -/
theorem path_orthant {X ι : Type*} [Nonempty ι] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] (Y : ι → X → ℝ) (hY : ∀ i, Continuous (Y i))
    (hg : ∀ {d : ℕ} (t : Fin (d+1) → ι), IsGaussian (P.map (fun x j => Y (t j) x)))
    (hm : ∀ {d : ℕ} (t : Fin (d+1) → ι), ∫ v, v ∂(P.map (fun x j => Y (t j) x)) = 0)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (f g : ι → ℝ) :
    (P {x | ∀ i, Y i x ≤ f i})^(1-θ) * (P {x | ∀ i, Y i x ≤ g i})^θ ≤
      P {x | ∀ i, Y i x ≤ (1-θ)*f i + θ*g i} := by
  let E (i : ι) : Set X := {x | Y i x ≤ (1-θ)*f i+θ*g i}
  have hEq : {x | ∀ i, Y i x ≤ (1-θ)*f i+θ*g i} = ⋂ i, E i := by
    ext; simp [E]
  rw [hEq]
  apply MO491049.Finite.lift_finite_bounds P E (fun i => isClosed_le (hY i) continuous_const)
  intro d t
  let Z (x : X) (j : Fin (d+1)) := Y (t j) x
  have hZ : Measurable Z := measurable_pi_lambda _ (fun j => (hY (t j)).measurable)
  letI := hg t
  have h := centered_orthant (P.map Z) (hm t) hθ hθ' (f ∘ t) (g ∘ t)
  simp only [Measure.map_apply hZ measurableSet_Iic] at h
  have sub (a : ι → ℝ) : {x | ∀ i, Y i x ≤ a i} ⊆ Z ⁻¹' Iic (a ∘ t) :=
    fun _ hx j => hx (t j)
  have he : Z ⁻¹' Iic ((1-θ) • (f ∘ t) + θ • (g ∘ t)) = ⋂ j, E (t j) := by
    ext x
    exact ⟨fun hx => Set.mem_iInter.mpr hx,fun hx j => Set.mem_iInter.mp hx j⟩
  rw [← he]
  exact (mul_le_mul (ENNReal.rpow_le_rpow (measure_mono (sub f)) (sub_nonneg.mpr hθ'.le))
    (ENNReal.rpow_le_rpow (measure_mono (sub g)) hθ.le) zero_le zero_le).trans h

end MO491049.Gaussian
end
end

-- Source module: GaussianLimit
section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace MO491049.Dyadic
noncomputable section

private theorem center_norm_char (v : ℝ≥0) (t : ℝ) :
    ‖charFun (gaussianReal 0 v) t‖ = Real.exp (-(v:ℝ)*t^2/2) := by
  rw [charFun_gaussianReal, Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re]
  ring

/-- Almost sure limits of centered real Gaussian variables are centered Gaussian.
The variance may collapse to zero. -/
theorem centered_gaussian_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (v : ℕ → ℝ≥0) (hX : ∀ n, HasLaw (X n) (gaussianReal 0 (v n)) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    ∃ w : ℝ≥0, HasLaw Y (gaussianReal 0 w) P := by
  have hM n := (hX n).aemeasurable
  have hD := (tendstoInMeasure_of_tendsto_ae (fun n => (hM n).aestronglyMeasurable) hlim).tendstoInDistribution hM
  let μ := P.map Y
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hD.aemeasurable_limit
  have F (t : ℝ) : Tendsto (fun n => charFun (gaussianReal 0 (v n)) t)
      atTop (𝓝 (charFun μ t)) := by
    have H := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hD.tendsto t
    change Tendsto (fun n => charFun (P.map (X n)) t) atTop (𝓝 (charFun μ t)) at H
    simpa only [(hX _).map_eq] using H
  obtain ⟨t,ht,ht'⟩ : ∃ t : ℝ, 0 < t ∧ 0 < ‖charFun μ t‖ := by
    have h0 : 0 < ‖charFun μ 0‖ := by simp
    have H : ∀ᶠ t in 𝓝 (0:ℝ), 0 < ‖charFun μ t‖ :=
      (continuous_charFun.norm.continuousAt.tendsto).eventually (lt_mem_nhds h0)
    have H' : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
    exact (H'.and (H.filter_mono nhdsWithin_le_nhds)).exists
  let w := -2*Real.log ‖charFun μ t‖ / t^2
  have V : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 w) := by
    have h := (((Real.continuousAt_log (ne_of_gt ht')).tendsto.comp (F t).norm).const_mul (-2)).div_const (t^2)
    convert h using 1
    funext n
    dsimp only [Function.comp_apply]
    rw [center_norm_char, Real.log_exp]
    field_simp [ne_of_gt ht]
  have hw : 0 ≤ w := le_of_tendsto_of_tendsto' tendsto_const_nhds V (fun n => (v n).property)
  let w' : ℝ≥0 := ⟨w, hw⟩
  refine ⟨w',⟨hD.aemeasurable_limit, ?_⟩⟩
  apply Measure.ext_of_charFun
  funext u
  apply tendsto_nhds_unique (F u)
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (((Complex.continuous_ofReal.continuousAt.tendsto.comp V).mul_const ((u:ℂ)^2)).div_const 2).neg

end
end MO491049.Dyadic
end

-- Source module: BridgeLaw
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
namespace MO491049.Dyadic
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

def bridge (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  W t ω - (t:ℝ)*W 1 ω

theorem bridge_gaussian (hW : IsPreBrownianReal W P) :
    IsGaussianProcess (bridge W) P := by
  classical
  apply hW.isGaussianProcess.of_isGaussianProcess
  intro t
  let I : Finset ℝ≥0 := {t,1}
  let a : I := ⟨t, by simp [I]⟩
  let b : I := ⟨1, by simp [I]⟩
  let L : (I → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj a - (t:ℝ) • ContinuousLinearMap.proj b
  exact ⟨I,L,fun _ => rfl⟩

theorem bridge_continuous (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, Continuous (fun t => bridge W t ω) := by
  filter_upwards [hW.cont] with ω h
  exact h.sub (NNReal.continuous_coe.mul continuous_const)

theorem bridge_covariance (hW : IsPreBrownianReal W P) {s t : ℝ≥0}
    (hs : s ≤ 1) (ht : t ≤ 1) :
    covariance (bridge W s) (bridge W t) P = min (s:ℝ) (t:ℝ) - (s:ℝ)*(t:ℝ) := by
  have h2 (u : ℝ≥0) : MemLp (W u) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  unfold bridge
  rw [covariance_fun_sub_fun_sub (h2 s) ((h2 1).const_mul _) (h2 t) ((h2 1).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_eval,
    min_eq_left hs, min_eq_right ht, min_self, NNReal.coe_one, NNReal.coe_min]
  ring

theorem bridge_centered (hW : IsPreBrownianReal W P) (t : ℝ≥0) :
    (∫ ω, bridge W t ω ∂P) = 0 := by
  unfold bridge
  rw [integral_sub (hW.integrable_eval t) ((hW.integrable_eval 1).const_mul _),
      integral_const_mul, hW.integral_eval, hW.integral_eval]
  ring

end
end MO491049.Dyadic
end

-- Source module: GaussianPath
section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal unitInterval
namespace MO491049.Dyadic
noncomputable section

scoped instance pathMeasurable : MeasurableSpace C(I,ℝ) := borel _
scoped instance pathBorel : BorelSpace C(I,ℝ) := ⟨rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def polySample (X : I → Ω → ℝ) (n : ℕ) (ω : Ω) : C(I,ℝ) :=
  ∑ k : Fin (n+1), X (bernstein.z k) ω • bernstein n k

theorem poly_tendsto {X : I → Ω → ℝ} {F : Ω → C(I,ℝ)}
    (hrep : ∀ᵐ ω ∂P, ∀ t, F ω t = X t ω) :
    ∀ᵐ ω ∂P, Tendsto (fun n => polySample X n ω) atTop (𝓝 (F ω)) := by
  filter_upwards [hrep] with ω hw
  have H (n) : polySample X n ω = bernsteinApproximation n (F ω) := by
    ext t
    simp only [polySample, bernsteinApproximation.apply, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, hw, mul_comm]
  simpa only [H] using bernsteinApproximation_uniform (F ω)

theorem gaussian_continuous_functional {X : I → Ω → ℝ} (hX : IsGaussianProcess X P)
    (h0 : ∀ t, (∫ ω, X t ω ∂P) = 0) {F : Ω → C(I,ℝ)}
    (hrep : ∀ᵐ ω ∂P, ∀ t, F ω t = X t ω) (L : C(I,ℝ) →L[ℝ] ℝ) :
    ∃ w : ℝ≥0, HasLaw (fun ω => L (F ω)) (gaussianReal 0 w) P := by
  let : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z (n : ℕ) (ω : Ω) := L (polySample X n ω)
  have heq n ω : Z n ω = ∑ k : Fin (n+1), L (bernstein n k) * X (bernstein.z k) ω := by
    simp [Z, polySample, map_sum, mul_comm]
  have hG (n : ℕ) : HasGaussianLaw (Z n) P := by
    simp_rw [funext (heq n)]
    have H := (hX.comp_right (@bernstein.z n)).smul
      (fun k : Fin (n+1) => L (bernstein n k))
    simpa [Function.comp_def, smul_eq_mul] using H.hasGaussianLaw_fun_sum («I» := Finset.univ)
  have hz (n : ℕ) : (∫ ω, Z n ω ∂P) = 0 := by
    simp_rw [heq]
    rw [integral_finsetSum]
    · simp [integral_const_mul, h0]
    · exact fun k _ => (hX.hasGaussianLaw_eval (bernstein.z k)).integrable.const_mul _
  refine centered_gaussian_limit (X:=Z) (fun n => (variance (Z n) P).toNNReal)
    (fun n => ⟨(hG n).aemeasurable, by simpa only [hz n] using (hG n).map_eq_gaussianReal⟩) ?_
  filter_upwards [poly_tendsto hrep] with ω hω
  exact L.continuous.continuousAt.tendsto.comp hω

theorem gaussian_continuous_path {X : I → Ω → ℝ} (hX : IsGaussianProcess X P)
    (h0 : ∀ t, (∫ ω, X t ω ∂P) = 0) {F : Ω → C(I,ℝ)}
    (hrep : ∀ᵐ ω ∂P, ∀ t, F ω t = X t ω) : HasGaussianLaw F P := by
  have hM : AEMeasurable F P := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop _ (poly_tendsto hrep)
    intro n
    unfold polySample
    exact Finset.aemeasurable_fun_sum _ (fun k _ =>
      (hX.aemeasurable (bernstein.z k)).smul aemeasurable_const)
  constructor
  apply isGaussian_of_map_eq_gaussianReal
  intro L
  obtain ⟨w,hw⟩ := gaussian_continuous_functional hX h0 hrep L
  refine ⟨0,w,?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hM]
  exact hw.map_eq

def bridgeTime (t : I) : ℝ≥0 := ⟨t.val,t.property.1⟩

def bridgePaths (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : C(I,ℝ) :=
  by
    classical
    exact if h : Continuous (fun t : I => bridge W (bridgeTime t) ω) then ⟨_, h⟩ else 0

theorem bridge_rep {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ t, bridgePaths W ω t = bridge W (bridgeTime t) ω := by
  filter_upwards [bridge_continuous hW] with ω hω
  have ht : Continuous bridgeTime := Continuous.subtype_mk (by fun_prop) _
  intro t
  simp [bridgePaths, show Continuous (fun t : I => bridge W (bridgeTime t) ω) from hω.comp ht]

theorem bridge_paths_gaussian {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    HasGaussianLaw (bridgePaths W) P :=
  gaussian_continuous_path ((bridge_gaussian hW.toIsPreBrownianReal).comp_right bridgeTime)
    (fun t => bridge_centered hW.toIsPreBrownianReal (bridgeTime t)) (bridge_rep hW)

end
end MO491049.Dyadic
end

-- Source module: DyadicCov
section
open MeasureTheory intervalIntegral
namespace MO491049.Dyadic

noncomputable section

def kernel (s t : ℝ) : ℝ := min s t - s*t

def mid (a h : ℝ) : ℝ := a+h/2

def raw (a b h : ℝ) : ℝ :=
  ∫ s in a..a+h, ∫ t in b..b+h, kernel s t

private lemma affine_int (c d a b : ℝ) :
    (∫ t in a..b, c + d*t) = (c*b+d*b^2/2)-(c*a+d*a^2/2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    convert ((hasDerivAt_id t).const_mul c).add (((hasDerivAt_pow 2 t).const_mul d).div_const 2) using 1 <;> simp [Pi.add_def]
    all_goals ring
  · exact (by fun_prop : Continuous (fun t : ℝ => c + d*t)).intervalIntegrable _ _

private lemma quad_int (c d e a b : ℝ) :
    (∫ t in a..b, c + d*t + e*t^2) =
      (c*b+d*b^2/2+e*b^3/3)-(c*a+d*a^2/2+e*a^3/3) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    convert (((hasDerivAt_id t).const_mul c).add (((hasDerivAt_pow 2 t).const_mul d).div_const 2)).add
      (((hasDerivAt_pow 3 t).const_mul e).div_const 3) using 1 <;> simp [Pi.add_def]
    all_goals ring
  · exact (by fun_prop : Continuous (fun t : ℝ => c + d*t + e*t^2)).intervalIntegrable _ _

theorem raw_separated {a b h : ℝ} (hh : 0 ≤ h) (hab : a+h ≤ b) :
    raw a b h = h^2 * (mid a h * (1 - mid b h)) := by
  unfold raw mid
  calc
    _ = ∫ s in a..a+h, (0+(h*(1-(b+h/2)))*s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by linarith : a ≤ a+h)] at hs
      calc
        _ = ∫ t in b..b+h, s + (-s)*t := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by linarith : b ≤ b+h)] at ht
          rw [kernel, min_eq_left (hs.2.trans (hab.trans ht.1))]
          ring
        _ = _ := by rw [affine_int]; ring
    _ = _ := by rw [affine_int]; ring

theorem raw_diagonal {a h : ℝ} (hh : 0 ≤ h) :
    raw a a h = h^2 * (mid a h * (1 - mid a h) - h/6) := by
  unfold raw mid
  calc
    _ = ∫ s in a..a+h, (-a^2/2) + ((a+h) - (a*h+h^2/2))*s + (-1/2)*s^2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by linarith : a ≤ a+h)] at hs
      dsimp only
      have hc : Continuous (kernel s) := by unfold kernel; fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ:=volume) a s) (hc.intervalIntegrable (μ:=volume) s (a+h))]
      calc
        _ = (∫ t in a..s, 0 + (1-s)*t) + (∫ t in s..a+h, s+(-s)*t) := by
          congr 1
          · apply intervalIntegral.integral_congr
            intro t ht
            rw [Set.uIcc_of_le hs.1] at ht
            rw [kernel, min_eq_right ht.2]
            ring
          · apply intervalIntegral.integral_congr
            intro t ht
            rw [Set.uIcc_of_le hs.2] at ht
            rw [kernel, min_eq_left ht.1]
            ring
        _ = _ := by rw [affine_int, affine_int]; ring
    _ = _ := by rw [quad_int]; ring

end
end MO491049.Dyadic
end

-- Source module: CellGaussian
section
open MeasureTheory ProbabilityTheory Set
open scoped unitInterval NNReal
namespace MO491049.Dyadic
noncomputable section

def clip (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t

theorem clip_cont : Continuous clip := continuous_projIcc (h:=zero_le_one)

def cellL (a b : ℝ) : C(I,ℝ) →L[ℝ] ℝ :=
  let L : C(I,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ t in a..b, f (clip t)
      map_add' := fun f g => intervalIntegral.integral_add
        ((f.continuous.comp clip_cont).intervalIntegrable _ _)
        ((g.continuous.comp clip_cont).intervalIntegrable _ _)
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
        exact intervalIntegral.integral_const_mul _ _ }
  L.mkContinuous |b-a| (fun f => by
    change ‖∫ t in a..b, f (clip t)‖ ≤ _
    simpa only [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (fun t _ => f.norm_coe_le_norm (clip t)))

def cellAvgL (a h : ℝ) : C(I,ℝ) →L[ℝ] ℝ := h⁻¹ • cellL a (a+h)

theorem cellL_apply (a b : ℝ) (f : C(I,ℝ)) :
    cellL a b f = ∫ t in a..b, f (clip t) := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem cell_vector_gaussian {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {m : ℕ} (a h : Fin m → ℝ) :
    HasGaussianLaw (fun ω (i : Fin m) => cellAvgL (a i) (h i) (bridgePaths W ω)) P :=
  (bridge_paths_gaussian hW).map (ContinuousLinearMap.pi fun i => cellAvgL (a i) (h i))

private def cross (F : Ω → C(I,ℝ)) (P : Measure Ω) (L : C(I,ℝ) →L[ℝ] ℝ) : C(I,ℝ) :=
  ∫ ω, L (F ω) • F ω ∂P

private theorem cross_apply {F : Ω → C(I,ℝ)} (hF : HasGaussianLaw F P)
    (L M : C(I,ℝ) →L[ℝ] ℝ) :
    M (cross F P L) = ∫ ω, L (F ω) * M (F ω) ∂P := by
  have hm : Integrable (fun ω => L (F ω) • F ω) P :=
    memLp_one_iff_integrable.mp (hF.memLp_two.smul (hF.map L).memLp_two)
  rw [cross, ← M.integral_comp_comm hm]
  simp

private def ev (t : I) : C(I,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t

private theorem cross_comm {F : Ω → C(I,ℝ)} (hF : HasGaussianLaw F P)
    (L M : C(I,ℝ) →L[ℝ] ℝ) : M (cross F P L) = L (cross F P M) := by
  rw [cross_apply hF, cross_apply hF]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => mul_comm _ _

theorem integral_product_cells {F : Ω → C(I,ℝ)} (hF : HasGaussianLaw F P)
    (a b c d : ℝ) :
    (∫ ω, cellL a b (F ω) * cellL c d (F ω) ∂P) =
    ∫ s in a..b, ∫ t in c..d, ∫ ω, F ω (clip s) * F ω (clip t) ∂P := by
  rw [← cross_apply hF, cross_comm hF, cellL_apply]
  apply intervalIntegral.integral_congr
  intro s _
  change ev (clip s) (cross F P (cellL c d)) = _
  rw [cross_comm hF, cellL_apply]
  apply intervalIntegral.integral_congr
  intro t _
  exact cross_apply hF (ev (clip s)) (ev (clip t))

private theorem path_eval_center {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (t : I) :
    (∫ ω, bridgePaths W ω t ∂P) = 0 := by
  rw [integral_congr_ae ((bridge_rep hW).mono fun _ hw => hw t)]
  exact bridge_centered hW.toIsPreBrownianReal _

theorem path_center {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    (∫ ω, bridgePaths W ω ∂P) = 0 := by
  ext t
  change ev t (∫ ω, bridgePaths W ω ∂P) = 0
  rw [← (ev t).integral_comp_comm (bridge_paths_gaussian hW).integrable]
  exact path_eval_center hW t

private theorem eval_product {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (s t : I) :
    (∫ ω, bridgePaths W ω s * bridgePaths W ω t ∂P) = kernel s t := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  have e := bridge_covariance hW.toIsPreBrownianReal (s:=bridgeTime s) (t:=bridgeTime t)
    s.property.2 t.property.2
  have h (u : I) := ((bridge_gaussian hW.toIsPreBrownianReal).hasGaussianLaw_eval (bridgeTime u)).memLp_two
  rw [covariance_eq_sub (h s) (h t), bridge_centered hW.toIsPreBrownianReal,
    bridge_centered hW.toIsPreBrownianReal, zero_mul, sub_zero] at e
  calc
    _ = ∫ ω, bridge W (bridgeTime s) ω * bridge W (bridgeTime t) ω ∂P :=
      integral_congr_ae ((bridge_rep hW).mono fun _ hw => by rw [hw, hw])
    _ = _ := e

theorem cell_covariance_raw {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) (ha1 : a+h ≤ 1) (hb1 : b+h ≤ 1) :
    covariance (fun ω => cellL a (a+h) (bridgePaths W ω))
      (fun ω => cellL b (b+h) (bridgePaths W ω)) P = raw a b h := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  have hF := bridge_paths_gaussian hW
  have cent (L : C(I,ℝ) →L[ℝ] ℝ) : (∫ ω, L (bridgePaths W ω) ∂P) = 0 := by
    rw [L.integral_comp_comm hF.integrable, path_center hW, map_zero]
  have hm (L : C(I,ℝ) →L[ℝ] ℝ) : MemLp (fun ω => L (bridgePaths W ω)) 2 P := (hF.map L).memLp_two
  rw [covariance_eq_sub (hm _) (hm _), cent, zero_mul, sub_zero]
  simp only [Pi.mul_apply]
  rw [integral_product_cells hF]
  unfold raw
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le (by linarith : a≤a+h)] at hs
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by linarith : b≤b+h)] at ht
  dsimp only
  rw [eval_product hW]
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨ha.trans hs.1,hs.2.trans ha1⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hb.trans ht.1,ht.2.trans hb1⟩
  simp [clip,Set.projIcc_of_mem zero_le_one hs', Set.projIcc_of_mem zero_le_one ht']

end
end MO491049.Dyadic
end

-- Source module: AverageLaw
section
open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal
namespace MO491049.Dyadic
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

def average (W : ℝ≥0 → Ω → ℝ) (a h : ℝ) (ω : Ω) : ℝ :=
  cellAvgL a h (bridgePaths W ω)

theorem average_pathwise (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ a h : ℝ, 0 ≤ a → 0 ≤ h → a+h ≤ 1 →
    average W a h ω = h⁻¹ * ∫ t in a..a+h, bridge W t.toNNReal ω := by
  filter_upwards [bridge_rep hW] with ω hω
  intro a h ha hh ha1
  change h⁻¹ * (∫ t in a..a+h, bridgePaths W ω (clip t)) = _
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by linarith : a ≤ a+h)] at ht
  dsimp only
  rw [hω]
  congr 2
  ext
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans ha1⟩
  simp [bridgeTime,clip,Set.projIcc_of_mem zero_le_one ht',Real.toNNReal_of_nonneg ht'.1]
  rfl

theorem normalized_covariance (hW : IsBrownianReal W P) {a b h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) (ha1 : a+h ≤ 1) (hb1 : b+h ≤ 1) :
    covariance (average W a h) (average W b h) P = h⁻¹ * (h⁻¹ * raw a b h) := by
  change covariance (fun ω => h⁻¹ * cellL a (a+h) (bridgePaths W ω))
      (fun ω => h⁻¹ * cellL b (b+h) (bridgePaths W ω)) P = _
  rw [covariance_const_mul_left,covariance_const_mul_right,cell_covariance_raw hW ha hb hh.le ha1 hb1]

theorem average_diag_cov (hW : IsBrownianReal W P) {a h : ℝ}
    (ha : 0 ≤ a) (hh : 0 < h) (ha1 : a+h ≤ 1) :
    covariance (average W a h) (average W a h) P = mid a h * (1-mid a h)-h/6 := by
  rw [normalized_covariance hW ha ha hh ha1 ha1, raw_diagonal hh.le]
  field_simp

theorem average_ordered_cov (hW : IsBrownianReal W P) {a b h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) (hsep : a+h ≤ b) (hb1 : b+h ≤ 1) :
    covariance (average W a h) (average W b h) P = mid a h * (1-mid b h) := by
  rw [normalized_covariance hW ha hb hh (by linarith) hb1, raw_separated hh.le hsep]
  field_simp

end
end MO491049.Dyadic
end

-- Source module: Marginal
section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace MO491049.Dyadic
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem average_law (hW : IsBrownianReal W P) {a h : ℝ}
    (ha : 0 ≤ a) (hh : 0 < h) (ha1 : a+h ≤ 1) :
    HasLaw (average W a h) (gaussianReal 0 (mid a h*(1-mid a h)-h/6).toNNReal) P := by
  have hF := bridge_paths_gaussian hW
  have hG : HasGaussianLaw (average W a h) P := hF.map (cellAvgL a h)
  have hV := average_diag_cov hW ha hh ha1
  rw [covariance_self hG.aemeasurable] at hV
  have hz : (∫ ω, average W a h ω ∂P) = 0 := by
    change (∫ ω, cellAvgL a h (bridgePaths W ω) ∂P) = _
    rw [(cellAvgL a h).integral_comp_comm hF.integrable, path_center hW, map_zero]
  exact ⟨hG.aemeasurable,by rw [hG.map_eq_gaussianReal, hV, hz]⟩

theorem average_variance_lower {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (ha1 : a+h ≤ 1) :
    h/12 ≤ mid a h*(1-mid a h)-h/6 := by
  unfold mid
  nlinarith [mul_nonneg ha (show 0≤1-h-a by linarith),
    mul_nonneg hh.le (show 0≤1-h by linarith)]

theorem average_no_atoms (hW : IsBrownianReal W P) {a h : ℝ}
    (ha : 0 ≤ a) (hh : 0 < h) (ha1 : a+h ≤ 1) :
    NullSingletonClass (P.map (average W a h)) := by
  rw [(average_law hW ha hh ha1).map_eq]
  apply nullSingletonClass_gaussianReal
  apply ne_of_gt
  rw [Real.toNNReal_pos]
  linarith [average_variance_lower ha hh ha1]

theorem total_bridge_area_law (hW : IsBrownianReal W P) :
    HasLaw (average W 0 1) (gaussianReal 0 (1/12 : ℝ≥0)) P := by
  convert average_law hW (a:=0) (h:=1) (by norm_num) (by norm_num) (by norm_num) using 3
  norm_num [mid]
  ext; norm_num

end
end MO491049.Dyadic
end

-- Source module: SmallBall
section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal unitInterval
namespace MO491049.Dyadic
noncomputable section

/-- A centered Gaussian measure on a separable Banach space gives every ball at zero
positive mass. Rotating two independent copies sends the diagonal to the horizontal axis. -/
theorem centered_small_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hm : (∫ x, id x ∂μ) = 0) {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.ball (0:E) r) := by
  obtain ⟨c,hc⟩ := μ.nonempty_support (by exact NeZero.ne μ)
  let rot : E × E →L[ℝ] E × E := ContinuousLinearMap.rotation (Real.pi/4)
  let F (v : E × E) := (rot v).2
  have hF : Continuous F := continuous_snd.comp rot.continuous
  have hzero : F (c,c) = 0 := by
    simp [F,rot,ContinuousLinearMap.rotation_apply,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have hpre : F ⁻¹' Metric.ball (0:E) r ∈ 𝓝 (c,c) :=
    hF.continuousAt.tendsto (by rw [hzero]; exact Metric.ball_mem_nhds _ hr)
  rw [nhds_prod_eq] at hpre
  obtain ⟨U,hU,V,hV,hsub⟩ := Filter.mem_prod_iff.mp hpre
  have hP : 0 < (μ.prod μ) (F ⁻¹' Metric.ball (0:E) r) := by
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ((Measure.mem_support_iff_forall c).mp hc U hU).ne'
      ((Measure.mem_support_iff_forall c).mp hc V hV).ne'
  have hmap : (μ.prod μ).map F = μ := by
    change (μ.prod μ).map (Prod.snd ∘ rot) = μ
    rw [← Measure.map_map measurable_snd rot.continuous.measurable,
      show (μ.prod μ).map rot = μ.prod μ from IsGaussian.map_rotation_eq_self hm _, Measure.map_snd_prod]
    simp
  rwa [← Measure.map_apply hF.measurable Metric.isOpen_ball.measurableSet, hmap] at hP

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- All-time event for a constant interior barrier and a bridge pinned at both ends. -/
def belowConstant (W : ℝ≥0 → Ω → ℝ) (A : ℝ) : Set Ω :=
  {ω | ∀ t : I, bridge W (bridgeTime t) ω ≤ A}

theorem bridge_constant_pos (hW : IsBrownianReal W P) {A : ℝ} (hA : 0 < A) :
    0 < P (belowConstant W A) := by
  have hg := bridge_paths_gaussian hW
  let μ := P.map (bridgePaths W)
  let : IsGaussian μ := hg.isGaussian_map
  have hμ : (∫ x, id x ∂μ) = 0 := by
    rw [show μ = P.map (bridgePaths W) from rfl,integral_map hg.aemeasurable (by fun_prop)]
    exact path_center hW
  have hs := centered_small_ball μ hμ hA
  have heq : μ (Metric.ball (0:C(I,ℝ)) A) =
      P {ω | bridgePaths W ω ∈ Metric.ball (0:C(I,ℝ)) A} :=
    Measure.map_apply_of_aemeasurable hg.aemeasurable Metric.isOpen_ball.measurableSet
  rw [heq] at hs
  refine hs.trans_le (measure_mono_ae ?_)
  filter_upwards [bridge_rep hW] with ω hw hball t
  change bridgePaths W ω ∈ Metric.ball (0:C(I,ℝ)) A at hball
  rw [← hw t]
  refine (le_abs_self _).trans (((bridgePaths W ω).norm_coe_le_norm t).trans ?_)
  exact (show ‖bridgePaths W ω‖ < A by simpa [Metric.mem_ball] using hball).le

theorem bridge_constant_tendsto_one (hW : IsBrownianReal W P) :
    Tendsto (fun n : ℕ => P.real (belowConstant W n)) atTop (𝓝 1) := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  have hU : P (⋃ n : ℕ, belowConstant W n) = 1 := by
    apply le_antisymm prob_le_one
    rw [← measure_univ (μ:=P)]
    apply measure_mono_ae
    filter_upwards [bridge_rep hW] with ω hw _
    obtain ⟨n,hn⟩ := exists_nat_gt ‖bridgePaths W ω‖
    refine mem_iUnion.mpr ⟨n, fun t => ?_⟩
    rw [← hw t]
    exact (le_abs_self _).trans (((bridgePaths W ω).norm_coe_le_norm t).trans hn.le)
  have hmono : Monotone (fun n : ℕ => belowConstant W n) := by
    intro i j hij ω hi t
    exact (hi t).trans (by exact_mod_cast hij)
  have hlim := tendsto_measure_iUnion_atTop (μ:=P) hmono
  rw [hU] at hlim
  simpa only [measureReal_def, ENNReal.toReal_one, Function.comp_def] using
    (ENNReal.continuousAt_toReal (by simp : (1:ℝ≥0∞) ≠ ⊤)).tendsto.comp hlim

end
end MO491049.Dyadic
end

-- Source module: UniformBound
section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal unitInterval
namespace MO491049.Dyadic
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

def belowFunction (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) : Set Ω :=
  {ω | ∀ t ∈ Icc (0:ℝ) 1, bridge W t.toNNReal ω ≤ f t}

def pinnedConstant (A : ℝ) (t : ℝ) := if t=0 ∨ t=1 then 0 else A

theorem below_pinned_ae (hW : IsBrownianReal W P) {A : ℝ} (hA : 0≤A) :
    belowFunction W (pinnedConstant A) =ᵐ[P] belowConstant W A := by
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0
  apply propext
  constructor
  · intro h t
    have ht := h t t.property
    have e : (t:ℝ).toNNReal = bridgeTime t := by
      exact Real.toNNReal_of_nonneg t.property.1
    rw [e] at ht
    exact ht.trans (by unfold pinnedConstant; split <;> simp_all)
  · intro h t ht
    by_cases hfirst : t=0
    · subst t; simp [pinnedConstant,bridge,h0]
    by_cases hlast : t=1
    · subst t; simp [pinnedConstant,bridge]
    rw [pinnedConstant,if_neg (not_or.mpr ⟨hfirst,hlast⟩)]
    convert h (⟨t,ht⟩ : I) using 2
    exact Real.toNNReal_of_nonneg ht.1

theorem true_uniform_area_upper (hW : IsBrownianReal W P) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) {A : ℝ} (hA : (∫ t in 0..1,f t)=A) :
    P.real (belowFunction W f) ≤ (gaussianReal 0 (1/12:ℝ≥0)).real (Iic A) := by
  have hL := total_bridge_area_law hW
  have hsub : belowFunction W f ≤ᵐ[P] (average W 0 1) ⁻¹' Iic A := by
    filter_upwards [average_pathwise hW,bridge_continuous hW] with ω hw hcont hpath
    change average W 0 1 ω ≤ A
    rw [hw 0 1 (by norm_num) (by norm_num) (by norm_num)]
    simp only [inv_one,one_mul,zero_add, ← hA]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hcont.comp continuous_real_toNNReal).intervalIntegrable _ _) hf ?_
    exact hpath
  have h' := measure_mono_ae hsub
  rw [← Measure.map_apply_of_aemeasurable hL.aemeasurable measurableSet_Iic, hL.map_eq] at h'
  exact ENNReal.toReal_mono (measure_ne_top _ _) h'

theorem area_upper_strict (A : ℝ) :
    (gaussianReal 0 (1/12:ℝ≥0)).real (Iic A) < 1 := by
  let μ := gaussianReal 0 (1/12:ℝ≥0)
  have htail : μ (Ioi A) ≠ 0 := by
    intro h
    have hz := (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1/12:ℝ≥0) ≠ 0)) h
    simp at hz
  have hpos : 0 < μ.real (Ioi A) := ENNReal.toReal_pos htail (measure_ne_top _ _)
  have heq := probReal_add_probReal_compl (μ:=μ) (measurableSet_Iic (a:=A))
  rw [compl_Iic] at heq
  change μ.real (Iic A) < 1
  linarith

end
end MO491049.Dyadic
end

-- Source module: BridgeConcavity
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace MO491049.Gaussian
open MO491049.Dyadic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private def evaluation (t : I) : C(I,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t

def pinnedPathsBelow (f : ℝ → ℝ) : Set C(I,ℝ) := {p | ∀ t : I, p t ≤ f t}

theorem pinnedPathsBelow_closed (f : ℝ → ℝ) : IsClosed (pinnedPathsBelow f) := by
  rw [show pinnedPathsBelow f = ⋂ t : I, {p : C(I,ℝ) | p t ≤ f t} from by
    ext; simp [pinnedPathsBelow]]
  exact isClosed_iInter fun t => isClosed_le ((evaluation t).continuous) continuous_const

theorem below_law (hW : IsBrownianReal W P) (f : ℝ → ℝ) :
    (P.map (bridgePaths W)) (pinnedPathsBelow f) = P (belowFunction W f) := by
  rw [Measure.map_apply_of_aemeasurable (bridge_paths_gaussian hW).aemeasurable
    (pinnedPathsBelow_closed f).measurableSet]
  apply measure_congr
  filter_upwards [bridge_rep hW] with ω hw
  apply propext
  constructor
  · intro hp t ht
    have h := hp (⟨t,ht⟩:I)
    change bridgePaths W ω ⟨t,ht⟩ ≤ f t at h
    rw [hw] at h
    have he : t.toNNReal = bridgeTime ⟨t,ht⟩ := Real.toNNReal_of_nonneg ht.1
    rwa [he]
  · intro h t
    rw [hw]
    have he : (t:ℝ).toNNReal = bridgeTime t := Real.toNNReal_of_nonneg t.property.1
    rw [← he]
    exact h t t.property

/-- Under the actual standard bridge, joint all-times crossing probabilities are log-concave
for every pair of barriers, with no regularity hypothesis on the two functions. -/
theorem bridge_measures_logConcave (hW : IsBrownianReal W P)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (f g : ℝ → ℝ) :
    (P (belowFunction W f))^(1-θ) * (P (belowFunction W g))^θ ≤
    P (belowFunction W (fun t => (1-θ)*f t + θ*g t)) := by
  let ν := P.map (bridgePaths W)
  have hg := bridge_paths_gaussian hW
  let : IsGaussian ν := hg.isGaussian_map
  have hν : (∫ x, x ∂ν) = 0 := by
    change (∫ x, id x ∂(P.map (bridgePaths W))) = 0
    rw [integral_map hg.aemeasurable aestronglyMeasurable_id]
    exact path_center hW
  let Z {d : ℕ} (t : Fin (d+1) → I) : C(I,ℝ) →L[ℝ] (Fin (d+1) → ℝ) :=
    ContinuousLinearMap.pi fun j => evaluation (t j)
  have hfin {d : ℕ} (t : Fin (d+1) → I) : IsGaussian (ν.map (Z t)) := inferInstance
  have hmean {d : ℕ} (t : Fin (d+1) → I) : (∫ x, x ∂ν.map (Z t)) = 0 := by
    change (∫ x, id x ∂(ν.map (Z t))) = 0
    rw [integral_map (Z t).continuous.aemeasurable aestronglyMeasurable_id]
    change (∫ x, (Z t) x ∂ν) = 0
    rw [(Z t).integral_comp_id_comm IsGaussian.integrable_id, hν,map_zero]
  rw [← below_law hW,← below_law hW,← below_law hW]
  exact path_orthant ν (fun t : I => fun p : C(I,ℝ) => p t)
    (fun t => (evaluation t).continuous) hfin hmean hθ hθ'
    (fun t : I => f t) (fun t : I => g t)

end MO491049.Gaussian
end
end

-- Source module: PointTests
section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal unitInterval
noncomputable section
namespace MO491049.Gaussian
open MO491049.Dyadic

/-- All pointwise representatives, including changes on null sets, are tested by
finite Gaussian lower orthants against any specified target probability. -/
theorem bridge_threshold_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (f : ℝ → ℝ) (v : ℝ≥0∞) :
    v ≤ P (belowFunction W f) ↔
    ∀ n (t : Fin (n+1) → I),
      v ≤ P {ω | ∀ j, bridge W (bridgeTime (t j)) ω ≤ f (t j)} := by
  let ν := P.map (bridgePaths W)
  let hg := bridge_paths_gaussian hW
  let : IsGaussian ν := hg.isGaussian_map
  let E (t : I) : Set C(I,ℝ) := {p | p t ≤ f t}
  have hc (t : I) : IsClosed (E t) := isClosed_le (ContinuousMap.evalCLM ℝ t :
    C(I,ℝ) →L[ℝ] ℝ).continuous continuous_const
  have e (n : ℕ) (t : Fin (n+1) → I) :
      P {ω | ∀ j, bridge W (bridgeTime (t j)) ω ≤ f (t j)} =
        ν (⋂ j, E (t j)) := by
    have hm := (isClosed_iInter (fun j => hc (t j))).measurableSet
    rw [show ν = P.map (bridgePaths W) from rfl,
      Measure.map_apply_of_aemeasurable hg.aemeasurable hm]
    apply measure_congr
    filter_upwards [bridge_rep hW] with ω hw
    apply propext
    change (∀ j, bridge W (bridgeTime (t j)) ω ≤ f (t j)) ↔ bridgePaths W ω ∈ ⋂ j, E (t j)
    rw [Set.mem_iInter]
    change (∀ j, bridge W (bridgeTime (t j)) ω ≤ f (t j)) ↔ ∀ j, (bridgePaths W ω) (t j) ≤ f (t j)
    simp_rw [hw]
  have eall : P (belowFunction W f) = ν (⋂ i, E i) := by
    rw [← below_law hW]
    have h : pinnedPathsBelow f = ⋂ i, E i := by ext; simp [pinnedPathsBelow,E]
    rw [h]
  simp only [e,eall]
  constructor
  · intro h n t
    exact h.trans (measure_mono (fun _ hx => Set.mem_iInter.mpr (fun j => Set.mem_iInter.mp hx _)))
  · exact MO491049.Finite.lift_finite_bounds ν E hc v

end MO491049.Gaussian
end
end

-- Source module: SlabCover
section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace MO491049.Window

def scale (n : ℕ) : ℝ := (1/2 : ℝ)^n/4
def earlySlab (n : ℕ) : Set ℝ := Ioc (scale n) (2*scale n)

theorem scale_bounds (n : ℕ) : 0 < scale n ∧ scale n ≤ 1/4 := by
  refine ⟨by unfold scale; positivity, ?_⟩
  unfold scale
  gcongr
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem early_partition : (⋃ n, earlySlab n) = Ioc 0 (1/2) := by
  ext t
  constructor
  · intro ht
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ht
    obtain ⟨hlo,hhi⟩ := hn
    obtain ⟨hp,hq⟩ := scale_bounds n
    exact ⟨hp.trans hlo,by linarith⟩
  · intro ht
    obtain ⟨h0,h1⟩ := ht
    obtain ⟨n,hn1,hn2⟩ := exists_nat_pow_near_of_lt_one
      (show 0 < 2*t by linarith) (show 2*t ≤ 1 by linarith)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1)
    apply Set.mem_iUnion.mpr
    refine ⟨n,?_⟩
    change (1/2:ℝ)^n/4 < t ∧ t ≤ 2*((1/2:ℝ)^n/4)
    rw [pow_succ] at hn1
    constructor <;> linarith

theorem early_disjoint : Pairwise (fun n m => Disjoint (earlySlab n) (earlySlab m)) := by
  intro n m hnm
  wlog hn : n < m generalizing n m
  · exact (this hnm.symm (by omega)).symm
  apply Set.disjoint_left.mpr
  intro t ht hu
  have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) ≤ 1) (show n+1 ≤ m by omega)
  rw [pow_succ] at hh
  have a := ht.1
  have b := hu.2
  unfold scale at a b
  linarith

theorem early_sum_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω)
    (g : ℝ → ℝ≥0∞) (C : ℝ≥0∞)
    (h : ∀ n, P (A n) ≤ C * ∫⁻ t in earlySlab n, g t) :
    P (⋃ n, A n) ≤ C * ∫⁻ t in Ioc (0:ℝ) (1/2), g t := by
  calc
    _ ≤ ∑' n, P (A n) := measure_iUnion_le _
    _ ≤ ∑' n, C * ∫⁻ t in earlySlab n, g t := ENNReal.tsum_le_tsum h
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ← early_partition,
        lintegral_iUnion (s:=earlySlab) (μ:=volume) (fun _ => measurableSet_Ioc) early_disjoint]

end MO491049.Window
end
end

-- Source module: GaussWindow
section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace MO491049.Window

lemma gaussian_translate {v : ℝ≥0} (hv : v ≠ 0) (x y : ℝ) :
    gaussianPDFReal 0 v (x + v*y) =
      gaussianPDFReal 0 v x * Real.exp (-x*y - v*y^2/2) := by
  have hvr : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [gaussianPDFReal, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

lemma gaussian_unit_ratio (y : ℝ) :
    Real.exp (-y^2/2) = gaussianPDFReal 0 1 y / gaussianPDFReal 0 1 0 := by
  apply (eq_div_iff (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne').2
  simp [gaussianPDFReal]
  ring

lemma gaussian_partition {J : Type*} [Fintype J] (v : J → ℝ≥0) (w : ℝ≥0)
    (hv : ∀ i, v i ≠ 0) (hw : w ≠ 0) (ht : (∑ i, (v i:ℝ)) + w = 1)
    (x : J → ℝ) (y : ℝ) :
    (∏ i, gaussianPDFReal 0 (v i) (x i + v i*y)) *
      gaussianPDFReal 0 w (-(∑ i, x i) + w*y) =
    ((∏ i, gaussianPDFReal 0 (v i) (x i)) * gaussianPDFReal 0 w (-(∑ i, x i)) /
        gaussianPDFReal 0 1 0) * gaussianPDFReal 0 1 y := by
  simp_rw [gaussian_translate (hv _) _ _, gaussian_translate hw _ _]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hex : (∑ i, (-(x i)*y - (v i:ℝ)*y^2/2)) +
       (-(-(∑ i,x i))*y - w*y^2/2) = -y^2/2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      Finset.sum_neg_distrib, neg_neg]
    linear_combination -(y^2/2)*ht
  have h := congrArg Real.exp hex
  rw [Real.exp_add, gaussian_unit_ratio] at h
  calc
    _ = ((∏ i, gaussianPDFReal 0 (v i) (x i)) * gaussianPDFReal 0 w (-(∑ i, x i))) *
        (Real.exp (∑ i, (-(x i)*y - (v i:ℝ)*y^2/2)) *
        Real.exp (-(-(∑ i,x i))*y - w*y^2/2)) := by ring
    _ = _ := by rw [h]; ring

end MO491049.Window
end

-- Source module: WindowCenter
section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace MO491049.Window

abbrev Pair := ℝ × ℝ
abbrev Triple := Pair × ℝ

def total (z : Triple) : ℝ := z.1.1 + z.1.2 + z.2

def centered (u l : ℝ) (z : Triple) : Triple :=
  ((z.1.1 - u*total z, z.1.2 - l*total z), total z)

lemma measurable_centered (u l : ℝ) : Measurable (centered u l) := by
  unfold centered total
  fun_prop

theorem centered_preserves_volume (u l : ℝ) :
    MeasurePreserving (centered u l) volume volume := by
  let F : Triple → Triple := fun z => (z.1, z.1.1+z.1.2+z.2)
  let g : ℝ → Pair → Pair := fun y x => (-u*y,-l*y)+x
  have hF : MeasurePreserving F volume volume := by
    apply (MeasurePreserving.id (volume : Measure Pair)).skew_product
      (μc := (volume : Measure ℝ)) (μd := volume) (g := fun x y => x.1+x.2+y)
    · change Measurable (fun z : Triple => z.1.1+z.1.2+z.2)
      fun_prop
    · exact ae_of_all _ fun x => (measurePreserving_add_left volume (x.1+x.2)).map_eq
  have hg : MeasurePreserving (fun z : ℝ × Pair => (z.1, g z.1 z.2)) volume volume := by
    apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    · unfold g Function.uncurry
      fun_prop
    · exact ae_of_all _ fun t => (measurePreserving_add_left volume ((-u*t,-l*t) : Pair)).map_eq
  have hswap : MeasurePreserving (Prod.swap : Triple → ℝ × Pair) volume volume :=
    Measure.measurePreserving_swap
  have hswap' : MeasurePreserving (Prod.swap : ℝ × Pair → Triple) volume volume :=
    Measure.measurePreserving_swap
  have h := hswap'.comp (hg.comp (hswap.comp hF))
  convert h using 1
  ext z <;> simp [centered,total,F,g,sub_eq_add_neg,add_comm]

noncomputable def endpointDensity (u l w : ℝ≥0) (x : Pair) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianPDFReal 0 u x.1 * gaussianPDFReal 0 l x.2 *
    gaussianPDFReal 0 w (-(x.1+x.2)) / gaussianPDFReal 0 1 0)

lemma measurable_endpointDensity (u l w : ℝ≥0) :
    Measurable (endpointDensity u l w) := by unfold endpointDensity; fun_prop

private lemma density_center (u l w : ℝ≥0) (hu : u ≠ 0) (hl : l ≠ 0) (hw : w ≠ 0)
    (hs : (u:ℝ)+l+w=1) (z : Triple) :
    gaussianPDF 0 u z.1.1 * gaussianPDF 0 l z.1.2 * gaussianPDF 0 w z.2 =
      endpointDensity u l w (centered u l z).1 * gaussianPDF 0 1 (total z) := by
  let v : Fin 2 → ℝ≥0 := ![u,l]
  let x0 := (centered u l z).1.1
  let x1 := (centered u l z).1.2
  have hv : ∀ i, v i ≠ 0 := by intro i; fin_cases i <;> assumption
  have ht : (∑ i, (v i:ℝ))+w=1 := by simpa [v,Fin.sum_univ_two] using hs
  have he := gaussian_partition v w hv hw ht ![x0,x1] (total z)
  simp only [Fin.prod_univ_two,Fin.sum_univ_two,v,Matrix.cons_val_zero,
    Matrix.cons_val_one] at he
  have h0 : x0 + u*total z = z.1.1 := by dsimp [x0,centered]; ring
  have h1 : x1 + l*total z = z.1.2 := by dsimp [x1,centered]; ring
  have h2 : -(x0+x1) + w*total z = z.2 := by
    dsimp [x0,x1,centered,total]
    linear_combination (z.1.1+z.1.2+z.2)*hs
  rw [h0,h1,h2] at he
  have H := congrArg ENNReal.ofReal he
  unfold endpointDensity gaussianPDF
  have hnon : 0 ≤ gaussianPDFReal 0 u (centered u l z).1.1 *
      gaussianPDFReal 0 l (centered u l z).1.2 *
      gaussianPDFReal 0 w (-((centered u l z).1.1+(centered u l z).1.2)) /
      gaussianPDFReal 0 1 0 :=
    div_nonneg (mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (gaussianPDFReal_nonneg _ _ _)) (gaussianPDFReal_nonneg _ _ _)) (gaussianPDFReal_nonneg _ _ _)
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)),
    ← ENNReal.ofReal_mul hnon]
  exact H

theorem preserving_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {T : α → β} (hT : MeasurePreserving T μ ν)
    {k : β → ℝ≥0∞} (hk : Measurable k) (j : α → ℝ≥0∞) (he : ∀ z, j z = k (T z)) :
    MeasurePreserving T (μ.withDensity j) (ν.withDensity k) := by
  refine ⟨hT.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs),
    withDensity_apply _ hs]
  simp_rw [he]
  exact hT.setLIntegral_comp_preimage hs hk

theorem centered_law (u l w : ℝ≥0) (hu : u ≠ 0) (hl : l ≠ 0) (hw : w ≠ 0)
    (hs : (u:ℝ)+l+w=1) :
    MeasurePreserving (centered u l)
      (((gaussianReal 0 u).prod (gaussianReal 0 l)).prod (gaussianReal 0 w))
      (((volume : Measure Pair).withDensity (endpointDensity u l w)).prod (gaussianReal 0 1)) := by
  simp only [gaussianReal_of_var_ne_zero 0 hu,gaussianReal_of_var_ne_zero 0 hl,
    gaussianReal_of_var_ne_zero 0 hw,gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    prod_withDensity (by fun_prop) (measurable_gaussianPDF _ _),
    prod_withDensity (measurable_endpointDensity _ _ _) (measurable_gaussianPDF _ _)]
  exact preserving_withDensity (centered_preserves_volume u l) (((measurable_endpointDensity u l w).comp measurable_fst).mul ((measurable_gaussianPDF _ _).comp measurable_snd)) _
    (density_center u l w hu hl hw hs)

end MO491049.Window
end

-- Source module: WindowIndependence
section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MO491049.Window

abbrev WindowTime (L : ℝ≥0) := Set.Iic L
abbrev Exterior (u L : ℝ≥0) := {t : ℝ≥0 // t ≤ u ∨ u+L ≤ t}

noncomputable def fluct {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (u L : ℝ≥0)
    (t : WindowTime L) (ω : Ω) : ℝ :=
  W (u+t.1) ω - W u ω - ((t.1:ℝ)/(L:ℝ))*(W (u+L) ω-W u ω)

theorem fluct_indep_exterior {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (u L : ℝ≥0) (hL : 0 < L) :
    IndepFun (fun ω t => fluct W u L t ω) (fun ω (s : Exterior u L) => W s.1 ω) μ := by
  classical
  have hG := hW.isGaussianProcess
  have := hG.isProbabilityMeasure
  have hW2 (t : ℝ≥0) := (hG.hasGaussianLaw_eval t).memLp_two
  apply IsGaussianProcess.indepFun_of_covariance_eq_zero
    (X := fluct W u L) (Y := fun (s : Exterior u L) => W s.1)
  · apply hG.of_isGaussianProcess
    rintro (t|s)
    · refine ⟨{u+t.1,u,u+L}, ?_, ?_⟩
      · exact {
          toFun := fun x => x ⟨u+t.1,by simp⟩ - x ⟨u,by simp⟩ -
            ((t.1:ℝ)/(L:ℝ))*(x ⟨u+L,by simp⟩ - x ⟨u,by simp⟩)
          map_add' := fun x y => by simp; ring
          map_smul' := fun c x => by simp; ring }
      · intro ω
        rfl
    · refine ⟨{s.1}, {
        toFun := fun x => x ⟨s.1,by simp⟩
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }, fun ω => rfl⟩
  · intro t
    exact ((hW.aemeasurable _).sub (hW.aemeasurable _)).sub
      (aemeasurable_const.mul ((hW.aemeasurable _).sub (hW.aemeasurable _)))
  · intro s
    exact hW.aemeasurable s.1
  · intro t s
    have hLe : (0:ℝ) < L := by exact_mod_cast hL
    have htL : t.1 ≤ L := t.2
    change cov[fun ω => (W (u+t.1) ω-W u ω)-((t.1:ℝ)/(L:ℝ))*
      (W (u+L) ω-W u ω), W s.1; μ] = 0
    rw [covariance_fun_sub_left, covariance_fun_sub_left, covariance_const_mul_left,
      covariance_fun_sub_left]
    · simp only [hW.covariance_eval]
      rcases s.2 with hs|hs
      · rw [min_eq_right (le_trans hs (by simp)), min_eq_right hs,
          min_eq_right (le_trans hs (by simp))]
        simp
      · rw [min_eq_left (le_trans (add_le_add le_rfl htL) hs),
          min_eq_left (le_trans (by simp) hs), min_eq_left hs]
        push_cast
        field_simp
        ring
    all_goals first
      | exact hW2 _
      | exact (hW2 _).sub (hW2 _)
      | exact ((hW2 _).sub (hW2 _)).const_mul _

end MO491049.Window
end

-- Source module: WindowIncrements
section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace MO491049.Window

def increments {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (u L : ℝ≥0) (ω : Ω) :=
  ((W u ω, W (u+L) ω-W u ω), W 1 ω-W (u+L) ω)

theorem fluct_indep_increments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (u L : ℝ≥0) (hL : 0 < L)
    (hs : u+L ≤ 1) :
    IndepFun (fun ω t => fluct W u L t ω) (increments W u L) μ := by
  let a : Exterior u L := ⟨u,Or.inl le_rfl⟩
  let b : Exterior u L := ⟨u+L,Or.inr le_rfl⟩
  let c : Exterior u L := ⟨1,Or.inr hs⟩
  let g (p : Exterior u L → ℝ) := ((p a,p b-p a),p c-p b)
  exact (fluct_indep_exterior hW u L hL).comp measurable_id
      (show Measurable g by dsimp [g]; fun_prop)

theorem increments_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (u L : ℝ≥0) (hs : u+L ≤ 1) :
    HasLaw (increments W u L)
      (((gaussianReal 0 u).prod (gaussianReal 0 L)).prod (gaussianReal 0 (1-(u+L)))) μ := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let v : Fin 4 → ℝ≥0 := ![0,u,u+L,1]
  have hmono : Monotone v := by
    apply Fin.monotone_iff_le_succ.2
    intro j
    fin_cases j <;> simp [v,hs]
  let d (j : Fin 3) (ω : Ω) := W (v j.succ) ω - W (v j.castSucc) ω
  have hi : iIndepFun d μ := hW.hasIndepIncrements 3 v hmono
  have hmeas (j : Fin 3) : AEMeasurable (d j) μ := (hW.aemeasurable _).sub (hW.aemeasurable _)
  have h01 := hi.indepFun (i := (0:Fin 3)) (j := 1) (by decide)
  have h012 := hi.indepFun_prodMk₀ hmeas (0:Fin 3) 1 2 (by decide) (by decide)
  have ha : HasLaw (d 0) (gaussianReal 0 u) μ := by
    apply (hW.hasLaw_eval u).congr
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω h
    change W u ω - W 0 ω = W u ω
    rw [h, sub_zero]
  have hb : HasLaw (d 1) (gaussianReal 0 L) μ := by
    have he : nndist (↑(u+L):ℝ) (u:ℝ) = L := by
      apply NNReal.eq
      simp [abs_of_nonneg]
    exact he ▸ hW.hasLaw_sub (u+L) u
  have hc : HasLaw (d 2) (gaussianReal 0 (1-(u+L))) μ := by
    have he : nndist (1:ℝ) (↑(u+L):ℝ) = 1-(u+L) := by
      apply NNReal.eq
      rw [NNReal.coe_sub hs]
      simp only [coe_nndist, Real.dist_eq, NNReal.coe_one]
      rw [abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast hs))]
    exact he ▸ hW.hasLaw_sub 1 (u+L)
  have hab := (indepFun_iff_hasLaw_prodMk_prod ha hb).1 h01
  have habc := (indepFun_iff_hasLaw_prodMk_prod hab hc).1 h012
  apply habc.congr
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω h
  change ((W u ω,_),_) = ((W u ω-W 0 ω,_),_)
  rw [h,sub_zero]
  rfl

end MO491049.Window
end

-- Source module: WindowLaw
section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace MO491049.Window

abbrev Path (L : ℝ≥0) := WindowTime L → ℝ

noncomputable def bridgeWindow {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (u L : ℝ≥0) (ω : Ω) :
    Path L := fun t => W (u+t.1) ω - (u+t.1:ℝ≥0) * W 1 ω

def brownianWindow {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (u L : ℝ≥0) (ω : Ω) :
    Path L := fun t => W (u+t.1) ω - W u ω

noncomputable def rebuild (L : ℝ≥0) (q : Path L) (z : Pair) : Path L :=
  fun t => q t + z.1 + ((t.1:ℝ)/(L:ℝ))*z.2

lemma measurable_rebuild (L : ℝ≥0) :
    Measurable (fun p : Path L × Pair => rebuild L p.1 p.2) := by
  apply measurable_pi_lambda
  intro t
  unfold rebuild
  fun_prop

noncomputable def tilt (u w : ℝ≥0) (z : Pair) :=
  ENNReal.ofReal (gaussianPDFReal 0 u z.1 * gaussianPDFReal 0 w (-(z.1+z.2)) /
     gaussianPDFReal 0 1 0)

lemma measurable_tilt (u w : ℝ≥0) : Measurable (tilt u w) := by
  unfold tilt
  fun_prop

lemma endpointLaw_eq (u l w : ℝ≥0) (hl : l ≠ 0) :
    (volume : Measure Pair).withDensity (endpointDensity u l w) =
    ((volume : Measure ℝ).prod (gaussianReal 0 l)).withDensity (tilt u w) := by
  rw [gaussianReal_of_var_ne_zero 0 hl, prod_withDensity_right (measurable_gaussianPDF _ _),
    ← withDensity_mul _ (by fun_prop) (measurable_tilt _ _)]
  congr 1
  funext z
  change ENNReal.ofReal _ = ENNReal.ofReal (gaussianPDFReal 0 l z.2)*ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  apply congrArg
  ring

lemma lintegral_hasLaw {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {ν : Measure E} {X : Ω → E} (h : HasLaw X ν μ)
    {F : E → ℝ≥0∞} (hF : Measurable F) : ∫⁻ ω, F (X ω) ∂μ = ∫⁻ z, F z ∂ν := by
  rw [← h.map_eq]
  exact (lintegral_map' hF.aemeasurable h.aemeasurable).symm

lemma window_paths {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (u L : ℝ≥0) (hL : 0 < L) (ω : Ω) :
    bridgeWindow W u L ω =
      rebuild L (fun t => fluct W u L t ω) (centered u L (increments W u L ω)).1 := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  funext t
  dsimp [bridgeWindow, rebuild, fluct, centered,total,increments]
  field_simp
  ring

lemma window_brownian {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (u L : ℝ≥0) (ω : Ω) (x : ℝ) :
    (fun t => x + brownianWindow W u L ω t) =
      rebuild L (fun t => fluct W u L t ω) (x,(increments W u L ω).1.2) := by
  funext t
  dsimp [brownianWindow, rebuild, fluct, increments]
  ring

theorem joint_window_coordinates {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (u L : ℝ≥0) (hu : 0 < u)
    (hL : 0 < L) (hs : u+L < 1)
    (hQ : AEMeasurable (fun ω t => fluct W u L t ω) μ) :
    let Q := μ.map (fun ω t => fluct W u L t ω)
    let e := increments W u L
    let w := 1-(u+L)
    HasLaw (fun ω => (fun t => fluct W u L t ω,(centered u L (e ω)).1))
      (Q.prod ((volume : Measure Pair).withDensity (endpointDensity u L w))) μ ∧
    HasLaw (fun ω => (fun t => fluct W u L t ω,(e ω).1.2)) (Q.prod (gaussianReal 0 L)) μ := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let w : ℝ≥0 := 1-(u+L)
  have hw : 0 < w := tsub_pos_of_lt hs
  have htotal : (u:ℝ)+L+w = 1 := by dsimp [w]; rw [NNReal.coe_sub hs.le]; push_cast; ring
  have hlaw := increments_law hW u L hs.le
  have h := (centered_law u L w hu.ne' hL.ne' hw.ne' htotal).fun_comp_hasLaw hlaw
  have hc := (measurePreserving_fst (ν := gaussianReal 0 1)).fun_comp_hasLaw h
  have hj := fluct_indep_increments hW u L hL hs.le
  have hq : HasLaw (fun ω t => fluct W u L t ω) _ μ := ⟨hQ,rfl⟩
  have hi := hj.comp measurable_id (measurable_fst.comp (measurable_centered u L))
  have hg1 := (measurePreserving_fst (ν := gaussianReal 0 w)).fun_comp_hasLaw hlaw
  have hg2 := (measurePreserving_snd (μ := gaussianReal 0 u)).fun_comp_hasLaw hg1
  exact ⟨(indepFun_iff_hasLaw_prodMk_prod hq hc).1 hi,
    (indepFun_iff_hasLaw_prodMk_prod hq hg2).1 (hj.comp measurable_id (measurable_snd.comp measurable_fst))⟩

end MO491049.Window
end

-- Source module: Window
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace MO491049.Window

/-- Averaging a translated observation time removes the need to know its distribution. -/
theorem sliding_average {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (J : Set ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (w : Ω → ℝ≥0∞) (hw : Measurable w) (τ : Ω → ℝ) (hτ : Measurable τ) :
    (∫⁻ u in J, ∫⁻ ω, w ω * g (u + τ ω) ∂P) ≤
      (∫⁻ ω, w ω ∂P) * ∫⁻ x, g x := by
  have hf : Measurable (fun p : ℝ × Ω => w p.2 * g (p.1 + τ p.2)) :=
    (hw.comp measurable_snd).mul (hg.comp (measurable_fst.add (hτ.comp measurable_snd)))
  rw [lintegral_lintegral_swap hf.aemeasurable]
  calc
    _ ≤ ∫⁻ ω, w ω * (∫⁻ x, g x) ∂P := by
      apply lintegral_mono
      intro ω
      change (∫⁻ u in J, w ω * g (u + τ ω)) ≤ w ω * ∫⁻ x, g x
      have hshift : Measurable (fun u : ℝ => g (u + τ ω)) := hg.comp (measurable_id.add_const _)
      rw [lintegral_const_mul (w ω) hshift]
      have hh : (∫⁻ u in J, g (u+τ ω)) ≤ ∫⁻ x, g x := calc
        _ ≤ ∫⁻ u, g (u+τ ω) := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
        _ = _ := lintegral_add_right_eq_self g (τ ω)
      exact mul_le_mul le_rfl hh zero_le zero_le
    _ = _ := lintegral_mul_const _ hw

/-- A Gaussian at the left end of a sliding window, controlled by the height of its
increment path. This estimate is uniform in the size of the interval. -/
theorem start_exponent {s u H x V : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hus : u ≤ s/2) (hH : 0 < H) (hV : V ≤ H/2) (htop : H ≤ x+V) :
    Real.exp (-(x^2)/(2*u)) ≤ 32*s^2/H^4 := by
  have hx : H/2 ≤ x := by linarith
  have hxs : H^2/4 ≤ x^2 := by nlinarith [sq_nonneg (x-H/2),mul_nonneg (sub_nonneg.mpr hx) hH.le]
  have harg : H^2/(4*s) ≤ x^2/(2*u) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hus) (sq_nonneg H),
               mul_nonneg hs.le (sub_nonneg.mpr hxs)]
  have he : Real.exp (-(x^2)/(2*u)) ≤ Real.exp (-(H^2/(4*s))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    exact neg_le_neg harg
  have hy : 0 ≤ H^2/(4*s) := by positivity
  have hTaylor := Real.quadratic_le_exp_of_nonneg hy
  have hInv : (H^2/(4*s))^2/2 ≤ Real.exp (H^2/(4*s)) := by linarith
  calc
    _ ≤ _ := he
    _ ≤ 32*s^2/H^4 := by
      rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      field_simp [ne_of_gt hs] at hInv
      nlinarith only [hInv]

end MO491049.Window
end
end

-- Source module: WindowTilt
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MO491049.Window

lemma tilt_formula {u w : ℝ≥0} (hu : 0 < u) (hw : 0 < w) (x v : ℝ) :
    tilt u w (x,v) = ENNReal.ofReal
      ((1 / (Real.sqrt (2*Real.pi) * Real.sqrt (u:ℝ) * Real.sqrt (w:ℝ))) *
        Real.exp (-(x^2)/(2*(u:ℝ))) * Real.exp (-((x+v)^2)/(2*(w:ℝ)))) := by
  have hu' : 0 < (u:ℝ) := hu
  have hw' : 0 < (w:ℝ) := hw
  have hpi : 0 < 2*Real.pi := by positivity
  unfold tilt
  apply congrArg ENNReal.ofReal
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, zero_pow (by decide : 2 ≠ 0),
    neg_zero, zero_div, Real.exp_zero, neg_sq]
  rw [Real.sqrt_mul hpi.le, Real.sqrt_mul hpi.le]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hpi),ne_of_gt (Real.sqrt_pos.2 hu'),
    ne_of_gt (Real.sqrt_pos.2 hw')]

lemma tilt_prefactor_bound {s u w : ℝ} (hs : 0 < s) (hu : s/4 ≤ u) (hw : 1/4 ≤ w) :
    1 / (Real.sqrt (2*Real.pi)*Real.sqrt u*Real.sqrt w) ≤ 4/Real.sqrt s := by
  have hu' : 0 < u := by linarith
  have hw' : 0 < w := by linarith
  have hp : 1 ≤ Real.sqrt (2*Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  have hU : Real.sqrt s ≤ 2*Real.sqrt u := by
    calc
      _ ≤ Real.sqrt (4*u) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have hW : 1 ≤ 2*Real.sqrt w := by
    have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 4*w by linarith)
    rw [Real.sqrt_one, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at h
    norm_num at h
    exact h
  apply (div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 hs)).2
  calc
    1*Real.sqrt s ≤ 2*Real.sqrt u := by simpa using hU
    _ ≤ (2*Real.sqrt u) * (2*Real.sqrt w) := le_mul_of_one_le_right (by positivity) hW
    _ ≤ Real.sqrt (2*Real.pi) * ((2*Real.sqrt u)*(2*Real.sqrt w)) :=
      le_mul_of_one_le_left (by positivity) hp
    _ = _ := by ring

theorem tilt_pointwise {s : ℝ} {u w : ℝ≥0} (hs : 0 < s)
    (hu : s/4 ≤ (u:ℝ)) (hw : 1/4 ≤ (w:ℝ)) (x v : ℝ) :
    tilt u w (x,v) ≤ ENNReal.ofReal
      (4 / Real.sqrt s * Real.exp (-(x^2)/(2*(u:ℝ)))) := by
  have hu' : 0 < (u:ℝ) := by linarith
  have hw' : 0 < (w:ℝ) := by linarith
  rw [tilt_formula (show 0 < u from hu') (show 0 < w from hw')]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-((x+v)^2)/(2*(w:ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x+v)])
      (by positivity))
  exact (mul_le_of_le_one_right (by positivity) he).trans
    (mul_le_mul_of_nonneg_right (tilt_prefactor_bound hs hu hw) (Real.exp_pos _).le)

theorem tilt_le {s : ℝ} {u w : ℝ≥0} (hs : 0 < s)
    (hu : s/4 ≤ (u:ℝ)) (hw : 1/4 ≤ (w:ℝ)) (x v : ℝ) :
    tilt u w (x,v) ≤ ENNReal.ofReal (4 / Real.sqrt s) := by
  apply (tilt_pointwise hs hu hw x v).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x])
    (by positivity))

theorem tilt_le_high {s H x V : ℝ} {u w : ℝ≥0} (hs : 0 < s)
    (hu : s/4 ≤ (u:ℝ)) (hu' : (u:ℝ) ≤ s/2) (hw : 1/4 ≤ (w:ℝ))
    (hH : 0 < H) (hV : V ≤ H/2) (htop : H ≤ x+V) (v : ℝ) :
    tilt u w (x,v) ≤ ENNReal.ofReal ((4 / Real.sqrt s) * (32*s^2/H^4)) := by
  exact (tilt_pointwise hs hu hw x v).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (start_exponent hs (by linarith) hu' hH hV htop) (by positivity)))

end MO491049.Window
end

-- Source module: WindowStrip
section
open MeasureTheory Set
open scoped NNReal ENNReal

namespace MO491049.Window

/-- For a fixed trajectory, the admissible initial heights form an interval. -/
theorem strip_measure (H b V : ℝ) :
    volume {x : ℝ | H < x+V ∧ x+V ≤ b} = ENNReal.ofReal (b-H) := by
  have h : {x : ℝ | H < x+V ∧ x+V ≤ b} = Ioc (H-V) (b-V) := by
    ext x
    change (_ ∧ _) ↔ (_ ∧ _)
    constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith
  rw [h, Real.volume_Ioc]
  congr 1
  ring

noncomputable def stripBound (s H V : ℝ) : ℝ≥0∞ :=
  if V ≤ H/2 then ENNReal.ofReal ((4 / Real.sqrt s) * (32*s^2/H^4))
  else ENNReal.ofReal (4/Real.sqrt s)

theorem tilt_strip {s H : ℝ} {u w : ℝ≥0} (hs : 0 < s)
    (hu : s/4 ≤ (u:ℝ)) (hu' : (u:ℝ) ≤ s/2) (hw : 1/4 ≤ (w:ℝ))
    (hH : 0 < H) (b V v : ℝ) :
    ∫⁻ x in {x : ℝ | H < x+V ∧ x+V ≤ b}, tilt u w (x,v) ≤
      stripBound s H V * ENNReal.ofReal (b-H) := by
  classical
  have hm : MeasurableSet {x : ℝ | H < x+V ∧ x+V ≤ b} :=
    (measurableSet_lt measurable_const (measurable_id.add_const _)).inter
      (measurableSet_le (measurable_id.add_const _) measurable_const)
  calc
    _ ≤ ∫⁻ _x in {x : ℝ | H < x+V ∧ x+V ≤ b}, stripBound s H V := by
      apply setLIntegral_mono' hm
      intro x hx
      by_cases h : V ≤ H/2
      · simpa [stripBound,h] using tilt_le_high hs hu hu' hw hH h hx.1.le v
      · simpa [stripBound,h] using tilt_le hs hu hw x v
    _ = _ := by rw [setLIntegral_const,strip_measure]

end MO491049.Window
end

-- Source module: WindowMax
section
open Set MeasureTheory TopologicalSpace
open scoped NNReal Topology
noncomputable section
namespace MO491049.Window

instance windowTime_compact (L : ℝ≥0) : CompactSpace (WindowTime L) := by
  apply isCompact_iff_compactSpace.1
  change IsCompact (Iic L)
  have h : Iic L = Icc 0 L := by ext x; simp
  rw [h]
  exact isCompact_Icc

def windowHeight {L : ℝ≥0} (q : Path L) : ℝ := ⨆ j, q (denseSeq (WindowTime L) j)

lemma windowHeight_measurable (L : ℝ≥0) : Measurable (@windowHeight L) :=
  Measurable.iSup (fun j => measurable_pi_apply (denseSeq (WindowTime L) j))

theorem windowHeight_max {L : ℝ≥0} {q : Path L} (hq : Continuous q) :
    (∃ t, q t = windowHeight q) ∧ ∀ t, q t ≤ windowHeight q := by
  obtain ⟨m,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hq.continuousOn
  have hh (t : WindowTime L) : q t ≤ q m := hm (mem_univ t)
  have b : BddAbove (range (fun j => q (denseSeq (WindowTime L) j))) := by
    refine ⟨q m,?_⟩
    rintro _ ⟨j,rfl⟩
    exact hh _
  have hle (t : WindowTime L) : q t ≤ windowHeight q :=
    (denseRange_denseSeq _).induction_on t (isClosed_le hq continuous_const) (le_ciSup b)
  refine ⟨⟨m, le_antisymm (hle m) (ciSup_le fun j => hh _)⟩,hle⟩

def prefixHeight {L : ℝ≥0} (q : Path L) (r : WindowTime L) : ℝ :=
  windowHeight (fun t => q (min r t))

lemma prefixHeight_measurable {L : ℝ≥0} (r : WindowTime L) :
    Measurable (fun q : Path L => prefixHeight q r) := by
  apply (windowHeight_measurable L).comp
  exact measurable_pi_lambda _ (fun t => measurable_pi_apply (min r t))

theorem prefixHeight_eq_iff {L : ℝ≥0} {q : Path L} (hq : Continuous q) (r : WindowTime L) :
    prefixHeight q r = windowHeight q ↔ ∃ t ≤ r, q t = windowHeight q := by
  have hp := windowHeight_max (hq.comp (continuous_const.min continuous_id) :
    Continuous (fun t => q (min r t)))
  have hm := windowHeight_max hq
  constructor
  · intro he
    obtain ⟨t,ht⟩ := hp.1
    exact ⟨min r t,min_le_left _ _,ht.trans he⟩
  · rintro ⟨t,ht,he⟩
    obtain ⟨v,hv⟩ := hp.1
    change q (min r v) = prefixHeight q r at hv
    refine le_antisymm (hv.symm.le.trans (hm.2 (min r v))) ?_
    have h := hp.2 t
    change q (min r t) ≤ prefixHeight q r at h
    simpa [min_eq_right ht,he] using h

private def candidate {L : ℝ≥0} (q : Path L) (n : ℕ) : ℝ := by
  classical
  let r := denseSeq (WindowTime L) n
  exact if prefixHeight q r = windowHeight q then (r.1:ℝ) else (L:ℝ)

def windowFirst {L : ℝ≥0} (q : Path L) : ℝ := ⨅ j, candidate q j

lemma windowFirst_measurable (L : ℝ≥0) : Measurable (@windowFirst L) := by
  apply Measurable.iInf
  intro j
  unfold candidate
  exact Measurable.ite (measurableSet_eq_fun (prefixHeight_measurable _)
    (windowHeight_measurable L)) measurable_const measurable_const

private lemma candidate_bounds {L : ℝ≥0} (q : Path L) (j : ℕ) :
    0 ≤ candidate q j ∧ candidate q j ≤ (L:ℝ) := by
  simp only [candidate]
  split
  · exact ⟨(denseSeq (WindowTime L) j).1.2,(denseSeq (WindowTime L) j).2⟩
  · exact ⟨L.2,le_rfl⟩

theorem windowFirst_spec {L : ℝ≥0} {q : Path L} (hq : Continuous q) :
    ∃ t : WindowTime L, (t.1:ℝ) = windowFirst q ∧
      IsLeast {v | q v = windowHeight q} t := by
  classical
  have hc : IsClosed {v | q v = windowHeight q} := isClosed_eq hq continuous_const
  obtain ⟨t,ht⟩ := hc.isCompact.exists_isLeast (windowHeight_max hq).1
  refine ⟨t,le_antisymm ?_ ?_,ht⟩
  · apply le_ciInf
    intro j
    simp only [candidate]
    split
    · rename_i h
      obtain ⟨v,hv,he⟩ := (prefixHeight_eq_iff hq _).1 h
      exact_mod_cast (ht.2 he).trans hv
    · exact t.2
  · have bb : BddBelow (range (candidate q)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨j,rfl⟩
      exact (candidate_bounds q j).1
    have hL : windowFirst q ≤ (L:ℝ) := (ciInf_le bb 0).trans (candidate_bounds q 0).2
    by_contra! hh
    have h0 : 0 ≤ windowFirst q := t.1.2.trans hh.le
    let b : WindowTime L := ⟨⟨windowFirst q,h0⟩,hL⟩
    have htb : t < b := hh
    obtain ⟨j,hj⟩ := (denseRange_denseSeq (WindowTime L)).exists_mem_open
      isOpen_Ioo (nonempty_Ioo.2 htb)
    have hwin : prefixHeight q (denseSeq _ j) = windowHeight q :=
      (prefixHeight_eq_iff hq _).2 ⟨t,hj.1.le,ht.1⟩
    have hcand : candidate q j = ((denseSeq (WindowTime L) j).1:ℝ) := by
      simp [candidate,hwin]
    have hle : windowFirst q ≤ (denseSeq (WindowTime L) j).1 := hcand ▸ ciInf_le bb j
    exact (not_lt_of_ge hle) hj.2

end MO491049.Window
end
end

-- Source module: WindowIntegral
section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MO491049.Window

/-- Disintegrate the endpoint density, retaining the independent fluctuation path.
This form allows Borel tests with no differentiability or boundedness hypotheses. -/
theorem integrate_endpoints {L : ℝ≥0} (u w : ℝ≥0) (hL : L ≠ 0)
    (Q : Measure (Path L)) [IsProbabilityMeasure Q] {F : Path L → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p : Path L × Pair, F (rebuild L p.1 p.2)
        ∂Q.prod ((volume : Measure Pair).withDensity (endpointDensity u L w)) =
    ∫⁻ x : ℝ, ∫⁻ p : Path L × ℝ, tilt u w (x,p.2) * F (rebuild L p.1 (x,p.2))
      ∂Q.prod (gaussianReal 0 L) := by
  let G (z : Pair) := ∫⁻ q, F (rebuild L q z) ∂Q
  have hG : Measurable G := by
    exact Measurable.lintegral_prod_right' (ν := Q) (f := fun z : Pair × Path L =>
      F (rebuild L z.2 z.1)) ((hF.comp (measurable_rebuild L)).comp measurable_swap)
  rw [lintegral_prod_symm' (fun p : Path L × Pair => F (rebuild L p.1 p.2)) (hF.comp (measurable_rebuild L)),
      endpointLaw_eq u L w hL]
  change ∫⁻ z, G z ∂((volume : Measure ℝ).prod (gaussianReal 0 L)).withDensity (tilt u w) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_tilt u w) hG,
    lintegral_prod _ ((measurable_tilt u w).mul hG).aemeasurable]
  apply lintegral_congr
  intro x
  let J (p : Path L × ℝ) := tilt u w (x,p.2) * F (rebuild L p.1 (x,p.2))
  have hm : Measurable J := by
    dsimp [J]
    apply Measurable.mul
    · apply (measurable_tilt u w).comp
      fun_prop
    · apply hF.comp
      exact (measurable_rebuild L).comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))
  change _ = ∫⁻ p, J p ∂Q.prod (gaussianReal 0 L)
  rw [lintegral_prod_symm' _ hm]
  apply lintegral_congr
  intro v
  change _ = ∫⁻ q, tilt u w (x,v) * F (rebuild L q (x,v)) ∂Q
  exact (lintegral_const_mul (μ := Q) (f := fun q => F (rebuild L q (x,v)))
    (tilt u w (x,v)) ((hF.comp (measurable_rebuild L)).comp
    (measurable_id.prodMk measurable_const))).symm

theorem bridge_window_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (u L : ℝ≥0)
    (hu : 0 < u) (hL : 0 < L) (hs : u+L < 1)
    (hQ : AEMeasurable (fun ω t => fluct W u L t ω) μ)
    {F : Path L → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (bridgeWindow W u L ω) ∂μ =
    ∫⁻ x : ℝ, ∫⁻ ω, tilt u (1-(u+L)) (x,W (u+L) ω-W u ω) *
      F (fun t => x+brownianWindow W u L ω t) ∂μ := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  let q : Ω → Path L := fun ω t => fluct W u L t ω
  let Q := μ.map q
  have hlawQ : HasLaw q Q μ := ⟨hQ,rfl⟩
  have : IsProbabilityMeasure Q := hlawQ.isProbabilityMeasure_iff.1 inferInstance
  obtain ⟨hb,hw⟩ := joint_window_coordinates hW u L hu hL hs hQ
  simp_rw [window_paths W u L hL]
  rw [lintegral_hasLaw hb (F := fun p : Path L × Pair => F (rebuild L p.1 p.2))
        (hF.comp (measurable_rebuild L)),
      integrate_endpoints u (1-(u+L)) hL.ne' Q hF]
  apply lintegral_congr
  intro x
  let g (p : Path L × ℝ) := tilt u (1-(u+L)) (x,p.2) * F (rebuild L p.1 (x,p.2))
  have hg : Measurable g := by
    dsimp [g]
    exact ((measurable_tilt _ _).comp (measurable_const.prodMk measurable_snd)).mul
      ((hF.comp (measurable_rebuild L)).comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd)))
  simp_rw [window_brownian W u L _ x]
  exact (lintegral_hasLaw hw hg).symm

end MO491049.Window
end

-- Source module: WindowMeasurable
section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal Topology

namespace MO491049.Window

/-- A separably indexed, almost surely continuous process with measurable coordinates
has a jointly defined measurable path modification in the product σ-algebra. -/
theorem aemeasurable_paths {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [PseudoMetricSpace S] [SeparableSpace S] [Nonempty S] (X : Ω → S → ℝ)
    (hm : ∀ t, AEMeasurable (fun ω => X ω t) μ) (hc : ∀ᵐ ω ∂μ, Continuous (X ω)) :
    AEMeasurable X μ := by
  classical
  let D := denseSeq S
  have hs (t : S) : ∃ i : ℕ → ℕ, Tendsto (fun n => D (i n)) atTop (𝓝 t) := by
    obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_denseSeq S t)
    choose i hi using hv
    refine ⟨i, ?_⟩
    have he : (fun n => D (i n)) = v := funext hi
    rwa [he]
  choose i hi using hs
  let Y (k : ℕ) := (hm (D k)).mk _
  have heq : ∀ᵐ ω ∂μ, ∀ k, X ω (D k) = Y k ω :=
    ae_all_iff.2 (fun k => (hm (D k)).ae_eq_mk)
  let Z (ω : Ω) (t : S) := limUnder atTop (fun n => Y (i t n) ω)
  have hZ : Measurable Z := by
    apply measurable_pi_lambda
    intro t
    exact (StronglyMeasurable.limUnder (fun n =>
      (hm (D (i t n))).measurable_mk.stronglyMeasurable)).measurable
  refine ⟨Z,hZ,?_⟩
  filter_upwards [heq,hc] with ω hω hcont
  funext t
  have ht := (hcont.tendsto t).comp (hi t)
  change X ω t = limUnder atTop (fun n => Y (i t n) ω)
  have he : (fun n => Y (i t n) ω) = X ω ∘ (fun n => D (i t n)) :=
    funext (fun n => (hω _).symm)
  rw [he]
  exact ht.limUnder_eq.symm

theorem fluct_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) (u L : ℝ≥0) :
    AEMeasurable (fun ω t => fluct W u L t ω) μ := by
  apply aemeasurable_paths
  · intro t
    exact ((hW.aemeasurable _).sub (hW.aemeasurable _)).sub
      (aemeasurable_const.mul ((hW.aemeasurable _).sub (hW.aemeasurable _)))
  · filter_upwards [hW.cont] with ω hω
    unfold fluct
    fun_prop

end MO491049.Window
end

-- Source module: WindowBrownian
section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MO491049.Window

/-- On a real Brownian motion, the pinned process has the local Wiener density on every
interior window. All functions tested here are Borel measurable in the evaluation σ-field. -/
theorem bridge_window_integral_of_brownian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) (u L : ℝ≥0)
    (hu : 0 < u) (hL : 0 < L) (hs : u+L < 1)
    {F : Path L → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (bridgeWindow W u L ω) ∂μ =
    ∫⁻ x : ℝ, ∫⁻ ω, tilt u (1-(u+L)) (x,W (u+L) ω-W u ω) *
      F (fun t => x+brownianWindow W u L ω t) ∂μ :=
  bridge_window_integral hW.toIsPreBrownianReal u L hu hL hs (fluct_aemeasurable hW u L) hF

end MO491049.Window
end

-- Source module: WindowFixed
section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MO491049.Window

theorem brownian_paths_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) :
    AEMeasurable (fun ω t => W t ω) μ := aemeasurable_paths _ _ hW.aemeasurable hW.cont

theorem shifted_path_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) (u : ℝ≥0) :
    IdentDistrib (fun ω t => W (u+t) ω-W u ω) (fun ω t => W t ω) μ μ := by
  let : IsProbabilityMeasure μ := hW.isGaussianProcess.isProbabilityMeasure
  have h := hW.shift u
  apply (identDistrib_iff_forall_finset_identDistrib (brownian_paths_measurable h)
    (brownian_paths_measurable hW)).2
  intro I
  exact ⟨(h.hasLaw I).aemeasurable,(hW.hasLaw I).aemeasurable,
    (h.hasLaw I).map_eq.trans (hW.hasLaw I).map_eq.symm⟩

theorem bridge_window_fixed_wiener {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) (u L : ℝ≥0)
    (hu : 0 < u) (hL : 0 < L) (hs : u+L < 1)
    {F : Path L → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (bridgeWindow W u L ω) ∂μ =
    ∫⁻ x : ℝ, ∫⁻ ω, tilt u (1-(u+L)) (x,W L ω) *
      F (fun t => x+W t.1 ω) ∂μ := by
  rw [bridge_window_integral_of_brownian hW u L hu hL hs hF]
  apply lintegral_congr
  intro x
  let m (v : ℝ≥0 → ℝ) := tilt u (1-(u+L)) (x,v L) * F (fun t => x+v t.1)
  have hm : Measurable m := by
    apply Measurable.mul
    · exact (measurable_tilt _ _).comp (measurable_const.prodMk (measurable_pi_apply L))
    · exact hF.comp (measurable_pi_lambda _ fun t => measurable_const.add (measurable_pi_apply t.1))
  exact ((shifted_path_law hW u).comp hm).lintegral_eq

end MO491049.Window
end

-- Source module: MaxTail
section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal unitInterval
namespace MO491049.Dyadic
noncomputable section

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {W : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω' → ℝ}

/-- A continuous version of ordinary Brownian paths on the unit time interval. -/
def motionPaths (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : C(I,ℝ) := by
  classical
  exact if h : Continuous (fun t : I => W (bridgeTime t) ω) then ⟨_,h⟩ else 0

theorem motion_rep (hW : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ t, motionPaths W ω t = W (bridgeTime t) ω := by
  filter_upwards [hW.cont] with ω hω
  have ht : Continuous bridgeTime := Continuous.subtype_mk (by fun_prop) _
  intro t
  simp [motionPaths, show Continuous (fun t : I => W (bridgeTime t) ω) from hω.comp ht]

theorem motion_paths_gaussian (hW : IsBrownianReal W P) : HasGaussianLaw (motionPaths W) P :=
  gaussian_continuous_path (hW.isGaussianProcess.comp_right bridgeTime)
    (fun _ => hW.integral_eval _) (motion_rep hW)

private theorem finite_norm_law (hW : IsPreBrownianReal W P) (hV : IsPreBrownianReal V Q) (n : ℕ) :
    IdentDistrib (fun ω => ‖polySample (W ∘ bridgeTime) n ω‖)
      (fun ω => ‖polySample (V ∘ bridgeTime) n ω‖) P Q := by
  classical
  let T (i : Fin (n+1)) := bridgeTime (bernstein.z i)
  let S := Finset.univ.image T
  let pos (i : Fin (n+1)) : S := ⟨T i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let G (v : S → ℝ) := ‖∑ i : Fin (n+1), v (pos i) • bernstein n i‖
  have gM : Measurable G := (by unfold G; fun_prop : Continuous G).measurable
  have H : IdentDistrib (fun ω => S.restrict (W · ω)) (fun ω => S.restrict (V · ω)) P Q :=
    ⟨(hW.hasLaw S).aemeasurable,(hV.hasLaw S).aemeasurable,
       (hW.hasLaw S).map_eq.trans (hV.hasLaw S).map_eq.symm⟩
  exact H.comp gM

theorem unit_sup_law (hW : IsBrownianReal W P) (hV : IsBrownianReal V Q) :
    IdentDistrib (fun ω => ‖motionPaths W ω‖) (fun ω => ‖motionPaths V ω‖) P Q := by
  let X (n : ℕ) (ω : Ω) := ‖polySample (W ∘ bridgeTime) n ω‖
  let Y (n : ℕ) (ω : Ω') := ‖polySample (V ∘ bridgeTime) n ω‖
  have H (n : ℕ) : IdentDistrib (X n) (Y n) P Q :=
    finite_norm_law hW.toIsPreBrownianReal hV.toIsPreBrownianReal n
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure Q := hV.isGaussianProcess.isProbabilityMeasure
  have ha : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 ‖motionPaths W ω‖) :=
    (poly_tendsto (motion_rep hW)).mono fun _ h => h.norm
  have hb : ∀ᵐ ω ∂Q, Tendsto (fun n => Y n ω) atTop (𝓝 ‖motionPaths V ω‖) :=
    (poly_tendsto (motion_rep hV)).mono fun _ h => h.norm
  have DA := (tendstoInMeasure_of_tendsto_ae (fun n => (H n).aemeasurable_fst.aestronglyMeasurable) ha).tendstoInDistribution (fun n => (H n).aemeasurable_fst)
  have DB := (tendstoInMeasure_of_tendsto_ae (fun n => (H n).aemeasurable_snd.aestronglyMeasurable) hb).tendstoInDistribution (fun n => (H n).aemeasurable_snd)
  have DC : TendstoInDistribution X atTop (fun ω => ‖motionPaths V ω‖) (fun _ => P) Q :=
    ⟨fun n => (H n).aemeasurable_fst, DB.aemeasurable_limit,
      DB.tendsto.congr' (Eventually.of_forall fun n => Subtype.ext (H n).map_eq.symm)⟩
  exact ⟨DA.aemeasurable_limit,DB.aemeasurable_limit,tendstoInDistribution_unique X DA DC⟩

/-- Uniform fourth-order bound on the maximum of Brownian motion up to arbitrary time T.
The constant is its common fourth moment of the absolute maximum on [0,1]. -/
theorem motion_max_fourth (hW : IsBrownianReal W P) (T : ℝ≥0) (hT : T ≠ 0) {K : ℝ}
    (hK : 0 < K) :
    P.real {ω | ∃ t : ℝ≥0, t ≤ T ∧ K < W t ω} ≤
      ((∫ ω, ‖motionPaths W ω‖^4 ∂P) * (T:ℝ)^2) / K^4 := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  let V (t : ℝ≥0) (ω : Ω) := (Real.sqrt T)⁻¹ * W (T*t) ω
  have hV : IsBrownianReal V P := hW.smul hT
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hT)
  have hroot : 0 < Real.sqrt T := Real.sqrt_pos.2 hT'
  let c := K / Real.sqrt T
  have hC : 0 < c := div_pos hK hroot
  have hsub : {ω | ∃ t : ℝ≥0, t ≤ T ∧ K < W t ω} ≤ᵐ[P]
      {ω | c^4 ≤ ‖motionPaths V ω‖^4} := by
    filter_upwards [motion_rep hV] with ω hw ⟨t,ht,hVal⟩
    let u : I := ⟨(t:ℝ)/(T:ℝ), div_nonneg t.property T.property,
      (div_le_one hT').2 (by exact_mod_cast ht)⟩
    have htu : T * bridgeTime u = t := by
      ext
      change (T:ℝ)*((t:ℝ)/(T:ℝ)) = t
      field_simp
    have hpos : c ≤ motionPaths V ω u := by
      rw [hw u]
      change K / Real.sqrt T ≤ (Real.sqrt T)⁻¹ * W (T*bridgeTime u) ω
      rw [htu,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hVal.le (inv_nonneg.mpr hroot.le)
    have habs : c ≤ ‖motionPaths V ω‖ :=
      hpos.trans ((le_abs_self _).trans ((motionPaths V ω).norm_coe_le_norm u))
    exact pow_le_pow_left₀ hC.le habs 4
  have hInt : Integrable (fun ω => ‖motionPaths V ω‖^4) P :=
    ((motion_paths_gaussian hV).memLp (p:=4) (by norm_num)).integrable_norm_pow (by norm_num)
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) 4)
    hInt (c^4)
  have law := (unit_sup_law hV hW).comp (show Measurable (fun x : ℝ => x^4) by fun_prop)
  have e : (∫ ω, ‖motionPaths V ω‖^4 ∂P) = ∫ ω, ‖motionPaths W ω‖^4 ∂P := law.integral_eq
  rw [e] at hm
  have hsubsetR : P.real {ω | ∃ t : ℝ≥0, t ≤ T ∧ K < W t ω} ≤
      P.real {ω | c^4 ≤ ‖motionPaths V ω‖^4} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hsmall : P.real {ω | ∃ t : ℝ≥0, t ≤ T ∧ K < W t ω} ≤
      (∫ ω, ‖motionPaths W ω‖^4 ∂P) / c^4 :=
    hsubsetR.trans ((le_div_iff₀ (pow_pos hC _)).2 (by simpa only [mul_comm] using hm))
  apply hsmall.trans_eq
  dsimp [c]
  field_simp
  congr 1
  calc
    (Real.sqrt (T:ℝ))^4 = ((Real.sqrt (T:ℝ))^2)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hT'.le]

theorem motion_window_fourth (hW : IsBrownianReal W P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ≥0), s ≠ 0 → ∀ H : ℝ, 0 < H →
    P.real {ω | ∃ t : ℝ≥0, t ≤ 2*s ∧ H/2 < W t ω} ≤ C*(s:ℝ)^2/H^4 := by
  let M := ∫ ω, ‖motionPaths W ω‖^4 ∂P
  have hm : 0 ≤ M := integral_nonneg fun _ => by positivity
  refine ⟨64*M,by positivity,?_⟩
  intro s hs H hH
  have h := motion_max_fourth hW (2*s) (mul_ne_zero (by norm_num) hs) (K:=H/2) (by positivity)
  apply h.trans_eq
  push_cast
  dsimp only [M]
  ring

end
end MO491049.Dyadic
end

-- Source module: WindowTail
section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace MO491049.Window

def wienerPath {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (L : ℝ≥0) (ω : Ω) : Path L :=
  fun t => W t.1 ω

theorem wienerPath_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) (L : ℝ≥0) :
    AEMeasurable (wienerPath W L) μ :=
  (show Measurable (fun p : ℝ≥0 → ℝ => fun t : WindowTime L => p t.1) from
      measurable_pi_lambda _ (fun t => measurable_pi_apply t.1)).comp_aemeasurable
    (brownian_paths_measurable hW)

theorem window_height_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ≥0), s ≠ 0 → ∀ H : ℝ, 0 < H →
      μ {ω | H/2 < windowHeight (wienerPath W (2*s) ω)} ≤
        ENNReal.ofReal (C*(s:ℝ)^2/H^4) := by
  let : IsProbabilityMeasure μ := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C,hC,h⟩ := MO491049.Dyadic.motion_window_fourth hW
  refine ⟨C,hC,?_⟩
  intro s hs H hH
  let E := {ω | ∃ t : ℝ≥0, t ≤ 2*s ∧ H/2 < W t ω}
  have hle : μ {ω | H/2 < windowHeight (wienerPath W (2*s) ω)} ≤ μ E := by
    apply measure_mono_ae
    filter_upwards [hW.cont] with ω hc hh
    obtain ⟨t,ht⟩ := (windowHeight_max (hc.comp continuous_subtype_val :
      Continuous (wienerPath W (2*s) ω))).1
    exact ⟨t.1,t.2,hh.trans_le ht.symm.le⟩
  exact hle.trans ((ENNReal.ofReal_toReal (measure_ne_top μ E)).ge.trans
    (ENNReal.ofReal_le_ofReal (h s hs H hH)))

theorem stripBound_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {V : Ω → ℝ} (hV : AEMeasurable V μ)
    {s H C : ℝ} (hs : 0 < s) (hH : 0 < H) (hC : 0 ≤ C)
    (ht : μ {ω | H/2 < V ω} ≤ ENNReal.ofReal (C*s^2/H^4)) :
    ∫⁻ ω, stripBound s H (V ω) ∂μ ≤
      ENNReal.ofReal (4/Real.sqrt s * ((32+C)*s^2/H^4)) := by
  classical
  let E := {ω | H/2 < V ω}
  have he : NullMeasurableSet E μ := hV.nullMeasurableSet_preimage measurableSet_Ioi
  let a := ENNReal.ofReal (4/Real.sqrt s)
  let b := ENNReal.ofReal (32*s^2/H^4)
  calc
    _ ≤ ∫⁻ ω, a * (b+E.indicator (fun _ => (1:ℝ≥0∞)) ω) ∂μ := by
      apply lintegral_mono
      intro ω
      by_cases hm : V ω ≤ H/2
      · have hn : ω ∉ E := not_lt_of_ge hm
        simp [stripBound,hm,Set.indicator_of_notMem hn,a,b,
          ENNReal.ofReal_mul (by positivity : 0 ≤ 4/Real.sqrt s)]
      · have hn : ω ∈ E := lt_of_not_ge hm
        simp only [stripBound,if_neg hm,Set.indicator_of_mem hn]
        exact le_mul_of_one_le_right zero_le (le_add_self)
    _ = a * (b+μ E) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,
        lintegral_const,measure_univ,mul_one,lintegral_indicator₀ he,setLIntegral_one]
    _ ≤ a * (b+ENNReal.ofReal (C*s^2/H^4)) := by gcongr
    _ = _ := by
      dsimp [a,b]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem stripBound_wiener_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ≥0), 0 < s → ∀ H : ℝ, 0 < H →
      ∫⁻ ω, stripBound (s:ℝ) H (windowHeight (wienerPath W (2*s) ω)) ∂μ ≤
        ENNReal.ofReal (4/Real.sqrt (s:ℝ) * ((32+C)*(s:ℝ)^2/H^4)) := by
  let : IsProbabilityMeasure μ := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C,hC,h⟩ := window_height_tail hW
  exact ⟨C,hC,fun s hs H hH => stripBound_mean ((windowHeight_measurable _).comp_aemeasurable
    (wienerPath_meas hW _)) (show 0 < (s:ℝ) from hs) hH hC (h s hs.ne' H hH)⟩

end MO491049.Window
end
end

-- Source module: WindowMaxShift
section
open Set MeasureTheory
open scoped NNReal
noncomputable section
namespace MO491049.Window

theorem windowHeight_add {L : ℝ≥0} {q : Path L} (hq : Continuous q) (x : ℝ) :
    windowHeight (fun t => x+q t) = x+windowHeight q := by
  have hs := windowHeight_max (continuous_const.add hq : Continuous (fun t => x+q t))
  have hm := windowHeight_max hq
  obtain ⟨j,hj⟩ := hs.1
  obtain ⟨i,hi⟩ := hm.1
  exact le_antisymm (hj.symm.le.trans (add_le_add_right (hm.2 _) _))
    ((add_le_add_right hi.symm.le _).trans (hs.2 i))

theorem windowFirst_add {L : ℝ≥0} {q : Path L} (hq : Continuous q) (x : ℝ) :
    windowFirst (fun t => x+q t) = windowFirst q := by
  obtain ⟨j,hj,hl⟩ := windowFirst_spec (continuous_const.add hq : Continuous (fun t => x+q t))
  obtain ⟨i,hi,hm⟩ := windowFirst_spec hq
  have h : {v | x+q v = windowHeight (fun t => x+q t)} = {v | q v = windowHeight q} := by
    ext v
    simp only [Set.mem_ofPred_eq,windowHeight_add hq x,add_right_inj]
  change IsLeast {v | x+q v = windowHeight (fun t => x+q t)} j at hl
  change (j.1:ℝ) = windowFirst (fun t => x+q t) at hj
  rw [h] at hl
  rw [← hj,← hi,hm.unique hl]

def subWindow {T : ℝ≥0} (q : Path T) (u L : ℝ≥0) (h : u+L ≤ T) : Path L :=
  fun t => q ⟨u+t.1,(add_le_add_right t.2 u).trans h⟩

theorem subWindow_spec {T : ℝ≥0} {q : Path T} (hq : Continuous q)
    (u L : ℝ≥0) (h : u+L ≤ T)
    (ha : (u:ℝ) ≤ windowFirst q) (hb : windowFirst q ≤ (u:ℝ)+L) :
    windowHeight (subWindow q u L h) = windowHeight q ∧
      (u:ℝ) + windowFirst (subWindow q u L h) = windowFirst q := by
  have hs : Continuous (subWindow q u L h) :=
    hq.comp (Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _)
  obtain ⟨m,hm,hmin⟩ := windowFirst_spec hq
  obtain ⟨n,hn,hnmin⟩ := windowFirst_spec hs
  rw [← hm] at ha hb
  have hum : u ≤ m.1 := ha
  have hmu : m.1 ≤ u+L := by exact_mod_cast hb
  let a : WindowTime L := ⟨m.1-u,tsub_le_iff_right.2 (add_comm u L ▸ hmu)⟩
  have hloc : (⟨u+a.1,(add_le_add_right a.2 u).trans h⟩ : WindowTime T) = m := by
    apply Subtype.ext
    exact add_tsub_cancel_of_le hum
  have hev : subWindow q u L h a = windowHeight q := by
    change q _ = _
    rw [hloc]
    exact hmin.1
  let b : WindowTime T := ⟨u+n.1,(add_le_add_right n.2 u).trans h⟩
  have hbv : q b = windowHeight (subWindow q u L h) := hnmin.1
  have he : windowHeight (subWindow q u L h) = windowHeight q :=
    le_antisymm (hbv.symm.le.trans ((windowHeight_max hq).2 b))
      (hev.symm.le.trans ((windowHeight_max hs).2 a))
  refine ⟨he,?_⟩
  have hna : n ≤ a := hnmin.2 (hev.trans he.symm)
  have hmb : m ≤ b := hmin.2 (hbv.trans he)
  have hbn : u+n.1 ≤ m.1 := (add_le_add_right (show n.1 ≤ a.1 from hna) u).trans_eq
    (congrArg Subtype.val hloc)
  rw [← hn,← hm,← NNReal.coe_add,le_antisymm hbn hmb]

end MO491049.Window
end
end

-- Source module: WindowEvent
section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace MO491049.Window

def windowEvent {L : ℝ≥0} (u H : ℝ) (K : Set ℝ) (f : ℝ → ℝ) : Set (Path L) :=
  {p | u+windowFirst p ∈ K ∧ H < windowHeight p ∧ windowHeight p ≤ f (u+windowFirst p)}

lemma windowEvent_meas {L : ℝ≥0} (u H : ℝ) {K : Set ℝ} (hK : MeasurableSet K)
    {f : ℝ → ℝ} (hf : Measurable f) : MeasurableSet (windowEvent (L:=L) u H K f) := by
  let T (p : Path L) := u+windowFirst p
  have ht : Measurable T := measurable_const.add (windowFirst_measurable L)
  exact (hK.preimage ht).inter ((measurableSet_lt measurable_const (windowHeight_measurable L)).inter
    (measurableSet_le (windowHeight_measurable L) (hf.comp ht)))

lemma windowTest {L : ℝ≥0} {p : Path L} (hp : Continuous p) (u H x : ℝ)
    (K : Set ℝ) (f : ℝ → ℝ) :
    (fun t => x+p t) ∈ windowEvent u H K f ↔
    u+windowFirst p ∈ K ∧ H < x+windowHeight p ∧ x+windowHeight p ≤ f (u+windowFirst p) := by
  simp only [windowEvent,Set.mem_ofPred_eq,windowFirst_add hp,windowHeight_add hp]

lemma tilt_event_integral {L u w : ℝ≥0} {p : Path L} (hp : Continuous p)
    {s H : ℝ} (hs : 0 < s) (hu : s/4 ≤ (u:ℝ)) (hu' : (u:ℝ) ≤ s/2)
    (hw : 1/4 ≤ (w:ℝ)) (hH : 0 < H) (K : Set ℝ) (f : ℝ → ℝ) :
    (∫⁻ x, tilt u w (x,p ⟨L,show L ≤ L from le_rfl⟩) *
      (windowEvent u H K f).indicator (fun _ => (1:ℝ≥0∞)) (fun t => x+p t)) ≤
    stripBound s H (windowHeight p) *
      K.indicator (fun t => ENNReal.ofReal (f t-H)) (u+windowFirst p) := by
  classical
  let S := {x : ℝ | H < x+windowHeight p ∧ x+windowHeight p ≤ f (u+windowFirst p)}
  by_cases ht : (u:ℝ)+windowFirst p ∈ K
  · have he (x : ℝ) : (fun t => x+p t) ∈ windowEvent u H K f ↔ x ∈ S := by
      rw [windowTest hp]
      simp only [ht,true_and,S,Set.mem_ofPred_eq]
    have hfun (x : ℝ) : tilt u w (x,p ⟨L,show L ≤ L from le_rfl⟩) *
          (windowEvent u H K f).indicator (fun _ => (1:ℝ≥0∞)) (fun t => x+p t) =
        S.indicator (fun x => tilt u w (x,p ⟨L,show L ≤ L from le_rfl⟩)) x := by
      by_cases hx : x ∈ S
      · simp [Set.indicator_of_mem hx,Set.indicator_of_mem ((he x).2 hx)]
      · simp [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt (he x).1 hx)]
    simp_rw [hfun]
    rw [lintegral_indicator,Set.indicator_of_mem ht]
    · exact tilt_strip hs hu hu' hw hH _ _ _
    · exact (measurableSet_lt measurable_const (measurable_id.add_const _)).inter
        (measurableSet_le (measurable_id.add_const _) measurable_const)
  · have he (x : ℝ) : (fun t => x+p t) ∉ windowEvent u H K f := by
      rw [windowTest hp]
      simp [ht]
    simp [Set.indicator_of_notMem ht,Set.indicator_of_notMem (he _)]

theorem fixed_start_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) (u L : ℝ≥0)
    (hu0 : 0 < u) (hL : 0 < L) (huL : u+L < 1)
    {s H : ℝ} (hs : 0 < s) (hu : s/4 ≤ (u:ℝ)) (hu' : (u:ℝ) ≤ s/2)
    (hw : 1/4 ≤ ((1-(u+L):ℝ≥0):ℝ)) (hH : 0 < H)
    {K : Set ℝ} (hK : MeasurableSet K) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫⁻ ω, (windowEvent u H K f).indicator (fun _ => (1:ℝ≥0∞)) (bridgeWindow W u L ω) ∂μ) ≤
    ∫⁻ ω, stripBound s H (windowHeight (fun t : WindowTime L => W t.1 ω)) *
      K.indicator (fun t => ENNReal.ofReal (f t-H))
        ((u:ℝ)+windowFirst (fun t : WindowTime L => W t.1 ω)) ∂μ := by
  classical
  let : IsProbabilityMeasure μ := hW.isGaussianProcess.isProbabilityMeasure
  let Y (ω : Ω) : Path L := fun t => W t.1 ω
  have hY : AEMeasurable Y μ := (show Measurable (fun a : ℝ≥0 → ℝ =>
    fun t : WindowTime L => a t.1) from measurable_pi_lambda _ (fun t => measurable_pi_apply t.1)
    ).comp_aemeasurable (brownian_paths_measurable hW)
  let G (z : ℝ × Path L) := tilt u (1-(u+L)) (z.1,z.2 ⟨L,show L ≤ L from le_rfl⟩) *
    (windowEvent u H K f).indicator (fun _ => (1:ℝ≥0∞)) (fun t => z.1+z.2 t)
  have hF : Measurable ((windowEvent (L:=L) u H K f).indicator (fun _ => (1:ℝ≥0∞))) :=
    measurable_const.indicator (windowEvent_meas (L:=L) (u:ℝ) H hK hf)
  have hG : Measurable G := by
    apply Measurable.mul
    · exact (measurable_tilt _ _).comp
        (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))
    · exact hF.comp (measurable_pi_lambda _ (fun t => measurable_fst.add
        ((measurable_pi_apply t).comp measurable_snd)))
  rw [bridge_window_fixed_wiener hW u L hu0 hL huL hF]
  change (∫⁻ x, ∫⁻ ω, G (x,Y ω) ∂μ) ≤ _
  calc
    _ = ∫⁻ x, ∫⁻ ω, G (x,hY.mk Y ω) ∂μ := by
      apply lintegral_congr
      intro x
      apply lintegral_congr_ae
      filter_upwards [hY.ae_eq_mk] with ω hω using congrArg (fun p => G (x,p)) hω
    _ = ∫⁻ ω, ∫⁻ x, G (x,hY.mk Y ω) ∂volume ∂μ :=
      lintegral_lintegral_swap (hG.comp (measurable_fst.prodMk
        (hY.measurable_mk.comp measurable_snd))).aemeasurable
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hY.ae_eq_mk,hW.cont] with ω he hc
      rw [← he]
      exact tilt_event_integral (hc.comp continuous_subtype_val) hs hu hu' hw hH K f

end MO491049.Window
end
end

-- Source module: CapAverage
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace MO491049.Window

/-- If a fixed event is covered by the same translated Wiener observable for every
window start, averaging in the start replaces the barrier by its local area deficit. -/
theorem slab_average {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    {s : ℝ} (hs : 0 < s) (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (w : Ω → ℝ≥0∞) (hw : Measurable w) (τ : Ω → ℝ) (hτ : Measurable τ)
    (p : ℝ≥0∞) (hp : ∀ u ∈ Icc (s/4) (s/2), p ≤ ∫⁻ ω, w ω * g (u + τ ω) ∂P) :
    p ≤ ENNReal.ofReal (4/s) * (∫⁻ ω, w ω ∂P) * ∫⁻ x, g x := by
  let J := Icc (s/4) (s/2)
  have hJ : volume J = ENNReal.ofReal (s/4) := by
    rw [show J = Icc (s/4) (s/2) from rfl, Real.volume_Icc]
    congr 1
    ring
  have hi : ENNReal.ofReal (s/4) * p ≤ (∫⁻ ω, w ω ∂P) * ∫⁻ x, g x := by
    calc
      _ = ∫⁻ _ in J, p := by simp [hJ,mul_comm]
      _ ≤ ∫⁻ u in J, ∫⁻ ω, w ω * g (u+τ ω) ∂P := by
        exact setLIntegral_mono' measurableSet_Icc hp
      _ ≤ _ := sliding_average P J g hg w hw τ hτ
  have hone : ENNReal.ofReal (4/s) * ENNReal.ofReal (s/4) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4/s)]
    field_simp
    simp
  calc
    _ = ENNReal.ofReal (4/s) * (ENNReal.ofReal (s/4) * p) := by rw [← mul_assoc,hone,one_mul]
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_right hi (ENNReal.ofReal (4/s))

end MO491049.Window
end
end

-- Source module: WindowLayer
section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace MO491049.Window

def fullBridge {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : Path 1 :=
  fun t => W t.1 ω-(t.1:ℝ)*W 1 ω

theorem fullBridge_cont {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t => W t ω)) : Continuous (fullBridge W ω) :=
  (hc.comp continuous_subtype_val).sub ((NNReal.continuous_coe.comp continuous_subtype_val).mul
    continuous_const)

def slabMass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (H : ℝ) (K : Set ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (windowEvent 0 H K f).indicator (fun _ => 1) (fullBridge W ω) ∂μ

theorem slabMass_le_window {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) (u L : ℝ≥0) (huL : u+L < 1)
    (H : ℝ) (K : Set ℝ) (f : ℝ → ℝ) (hK : K ⊆ Icc (u:ℝ) ((u:ℝ)+L)) :
    slabMass μ W H K f ≤
    ∫⁻ ω, (windowEvent u H K f).indicator (fun _ => 1) (bridgeWindow W u L ω) ∂μ := by
  classical
  apply lintegral_mono_ae
  filter_upwards [hW.cont] with ω hω
  by_cases ha : fullBridge W ω ∈ windowEvent 0 H K f
  · change (0:ℝ)+windowFirst (fullBridge W ω) ∈ K ∧ _ ∧ _ at ha
    simp only [zero_add] at ha
    obtain ⟨h1,h2⟩ := hK ha.1
    obtain ⟨hv,ht⟩ := subWindow_spec (fullBridge_cont hω) u L huL.le h1 h2
    have heq : subWindow (fullBridge W ω) u L huL.le = bridgeWindow W u L ω := rfl
    rw [heq] at hv ht
    have hl : bridgeWindow W u L ω ∈ windowEvent u H K f := by
      change (u:ℝ)+windowFirst _ ∈ K ∧ H < windowHeight _ ∧ windowHeight _ ≤ _
      rw [ht,hv]
      exact ha
    rw [Set.indicator_of_mem hl]
    by_cases he : fullBridge W ω ∈ windowEvent 0 H K f <;> simp [he]
  · simp [Set.indicator_of_notMem ha]

lemma slab_average_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {s : ℝ} (hs : 0 < s) (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (w : Ω → ℝ≥0∞) (hw : AEMeasurable w μ) (τ : Ω → ℝ) (hτ : AEMeasurable τ μ)
    (p : ℝ≥0∞) (hp : ∀ u ∈ Icc (s/4) (s/2), p ≤ ∫⁻ ω, w ω * g (u + τ ω) ∂μ) :
    p ≤ ENNReal.ofReal (4/s) * (∫⁻ ω, w ω ∂μ) * ∫⁻ x, g x := by
  have h := slab_average μ hs g hg (hw.mk _) hw.measurable_mk (hτ.mk _) hτ.measurable_mk p
  rw [lintegral_congr_ae hw.ae_eq_mk]
  apply h
  intro u hu
  refine (hp u hu).trans_eq (lintegral_congr_ae ?_)
  filter_upwards [hw.ae_eq_mk,hτ.ae_eq_mk] with ω hw' ht' using by rw [hw',ht']

lemma measurable_stripBound (s H : ℝ) : Measurable (stripBound s H) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

theorem global_slab_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ≥0}, 0 < s → (s:ℝ) ≤ 1/4 →
    ∀ {H : ℝ}, 0 < H → ∀ {K : Set ℝ}, MeasurableSet K → K ⊆ Icc (s:ℝ) (2*(s:ℝ)) →
    ∀ {f : ℝ → ℝ}, Measurable f →
      slabMass μ W H K f ≤ ENNReal.ofReal (C*Real.sqrt (s:ℝ)/H^4) *
        ∫⁻ x in K, ENNReal.ofReal (f x-H) := by
  let : IsProbabilityMeasure μ := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨M,hM,hmean⟩ := stripBound_wiener_mean hW
  refine ⟨16*(32+M),by positivity,?_⟩
  intro s hs hsmall H hH K hK hsubset f hf
  have hs' : 0 < (s:ℝ) := hs
  let L := 2*s
  let Y := wienerPath W L
  let w (ω : Ω) := stripBound (s:ℝ) H (windowHeight (Y ω))
  let τ (ω : Ω) := windowFirst (Y ω)
  let g := K.indicator (fun x => ENNReal.ofReal (f x-H))
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp (hf.sub_const _)).indicator hK
  have hw : AEMeasurable w μ := (measurable_stripBound _ _).comp_aemeasurable
    ((windowHeight_measurable L).comp_aemeasurable (wienerPath_meas hW L))
  have ht : AEMeasurable τ μ := (windowFirst_measurable L).comp_aemeasurable (wienerPath_meas hW L)
  have hL : (L:ℝ) = 2*(s:ℝ) := by simp [L]
  have hfix (v : ℝ) (hv : v ∈ Icc ((s:ℝ)/4) ((s:ℝ)/2)) :
      slabMass μ W H K f ≤ ∫⁻ ω, w ω * g (v + τ ω) ∂μ := by
    have hv' : 0 < v := by linarith [hv.1]
    let u : ℝ≥0 := ⟨v,hv'.le⟩
    have hu : (u:ℝ) = v := rfl
    have huL : u+L < 1 := by
      change (u:ℝ)+L < 1
      linarith [hv.2]
    have hlast : 1/4 ≤ ((1-(u+L):ℝ≥0):ℝ) := by
      rw [NNReal.coe_sub huL.le,NNReal.coe_one,NNReal.coe_add]
      linarith [hv.2]
    have hk' : K ⊆ Icc (u:ℝ) ((u:ℝ)+L) := by
      intro z hz
      obtain ⟨ha,hb⟩ := hsubset hz
      exact ⟨by linarith [hv.2],by linarith⟩
    exact (slabMass_le_window hW u L huL H K f hk').trans (fixed_start_bound hW u L
      (show 0 < u from hv') (mul_pos (by norm_num) hs) huL hs' hv.1 hv.2 hlast hH hK hf)
  have ha := slab_average_ae μ hs' g hg w hw τ ht _ hfix
  have hc := hmean s hs H hH
  have hcoef : ENNReal.ofReal (4/(s:ℝ)) *
      ENNReal.ofReal (4/Real.sqrt (s:ℝ) * ((32+M)*(s:ℝ)^2/H^4)) =
      ENNReal.ofReal ((16*(32+M))*Real.sqrt (s:ℝ)/H^4) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [ne_of_gt hs',ne_of_gt (Real.sqrt_pos.2 hs')]
    rw [Real.sq_sqrt hs'.le]
    ring
  dsimp only [g] at ha
  rw [lintegral_indicator hK] at ha
  refine ha.trans ?_
  rw [← hcoef]
  gcongr

end MO491049.Window
end
end

-- Source module: WindowLayerMeasure
section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace MO491049.Window

theorem fullBridge_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) : AEMeasurable (fullBridge W) μ := by
  apply aemeasurable_paths
  · intro t
    exact (hW.aemeasurable t.1).sub (aemeasurable_const.mul (hW.aemeasurable 1))
  · filter_upwards [hW.cont] with ω hc using fullBridge_cont hc

theorem slabMass_eq_measure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) (H : ℝ)
    {K : Set ℝ} (hK : MeasurableSet K) {f : ℝ → ℝ} (hf : Measurable f) :
    slabMass μ W H K f = μ {ω | windowFirst (fullBridge W ω) ∈ K ∧
      H < windowHeight (fullBridge W ω) ∧ windowHeight (fullBridge W ω) ≤
        f (windowFirst (fullBridge W ω))} := by
  classical
  let E := fullBridge W ⁻¹' windowEvent 0 H K f
  have hE : NullMeasurableSet E μ := (fullBridge_meas hW).nullMeasurableSet_preimage
    (windowEvent_meas _ _ hK hf)
  have hi (ω : Ω) :
      (windowEvent 0 H K f).indicator (fun _ => (1:ℝ≥0∞)) (fullBridge W ω) =
      E.indicator (fun _ => (1:ℝ≥0∞)) ω := by
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show _ ∈ windowEvent 0 H K f from h)]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem
        (show _ ∉ windowEvent 0 H K f from h)]
  dsimp only [slabMass]
  simp_rw [hi]
  rw [lintegral_indicator₀ hE,setLIntegral_one]
  congr 1
  ext ω
  simp [E,windowEvent]

end MO491049.Window
end
end

-- Source module: EarlyBridge
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace MO491049.Window
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

def peakEvent (W : ℝ≥0 → Ω → ℝ) (H : ℝ) (K : Set ℝ) (f : ℝ → ℝ) : Set Ω :=
  {ω | windowFirst (fullBridge W ω) ∈ K ∧ H < windowHeight (fullBridge W ω) ∧
    windowHeight (fullBridge W ω) ≤ f (windowFirst (fullBridge W ω))}

theorem early_bridge_bound (hW : IsBrownianReal W P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ}, 0 < H → ∀ {f : ℝ → ℝ}, Measurable f →
    P (peakEvent W H (Ioc 0 (1/2)) f) ≤ ENNReal.ofReal (C/H^4) *
      ∫⁻ t in Ioc (0:ℝ) (1/2), ENNReal.ofReal (f t-H) := by
  obtain ⟨C,hC,h⟩ := global_slab_bound hW
  refine ⟨C,hC,?_⟩
  intro H hH f hf
  let S (n : ℕ) := peakEvent W H (earlySlab n) f
  have eq : peakEvent W H (Ioc 0 (1/2)) f = ⋃ n, S n := by
    rw [← early_partition]
    ext ω
    simp only [peakEvent,S,Set.mem_setOf_eq,Set.mem_iUnion,exists_and_right]
  rw [eq]
  apply early_sum_bound P S
  intro n
  obtain ⟨hpos,hle⟩ := scale_bounds n
  let s : ℝ≥0 := ⟨scale n,hpos.le⟩
  have hsub : earlySlab n ⊆ Icc (s:ℝ) (2*(s:ℝ)) := Ioc_subset_Icc_self
  have hi := h (s:=s) hpos hle hH (K:=earlySlab n) measurableSet_Ioc hsub hf
  rw [slabMass_eq_measure hW H (K:=earlySlab n) measurableSet_Ioc hf] at hi
  apply hi.trans
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : Real.sqrt (s:ℝ) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,by change scale n ≤ (1:ℝ)^2; linarith⟩
  simpa using mul_le_mul_of_nonneg_left h1 hC

end MO491049.Window
end
end

-- Source module: WindowReverse
section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace MO491049.Window

/-- The interval with endpoints `1-t` and `max 1 t` expands by exactly time `t`.
The signed Brownian increments along these nested intervals form a Brownian motion. -/
def reversedMotion {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  W (1-t) ω - W (max 1 t) ω

theorem reversedMotion_brownian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) : IsBrownianReal (reversedMotion W) μ := by
  let : IsProbabilityMeasure μ := hW.isGaussianProcess.isProbabilityMeasure
  have h2 (t : ℝ≥0) : MemLp (W t) 2 μ := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hg : IsGaussianProcess (reversedMotion W) μ := by
    classical
    apply hW.isGaussianProcess.of_isGaussianProcess
    intro t
    let I : Finset ℝ≥0 := {1-t,max 1 t}
    let i : I := ⟨1-t,by simp [I]⟩
    let j : I := ⟨max 1 t,by simp [I]⟩
    refine ⟨I,{
        toFun := fun x => x i-x j
        map_add' := fun x y => by simp; ring
        map_smul' := fun c x => by simp; ring },fun _ => rfl⟩
  refine ⟨hg.isPreBrownianReal_of_covariance ?_ ?_,?_⟩
  · intro t
    unfold reversedMotion
    rw [integral_sub (hW.integrable_eval _) (hW.integrable_eval _),hW.integral_eval,
      hW.integral_eval,sub_zero]
  · intro s t hst
    unfold reversedMotion
    rw [covariance_fun_sub_fun_sub (h2 _) (h2 _) (h2 _) (h2 _)]
    simp only [hW.covariance_eval]
    have ha : 1-t ≤ 1-s := tsub_le_tsub_left hst 1
    have hb : max 1 s ≤ max 1 t := max_le_max_left _ hst
    have hc : 1-s ≤ max 1 t := (tsub_le_self : 1-s ≤ 1).trans (le_max_left _ _)
    have hd : 1-t ≤ max 1 s := (tsub_le_self : 1-t ≤ 1).trans (le_max_left _ _)
    rw [min_eq_right ha,min_eq_left hc,min_eq_right hd,min_eq_left hb]
    rcases le_total s 1 with h|h
    · rw [max_eq_left h, NNReal.coe_sub h]
      ring
    · rw [max_eq_right h, tsub_eq_zero_of_le h,NNReal.coe_zero]
      ring
  · filter_upwards [hW.cont] with ω hω
    unfold reversedMotion
    exact (hω.comp (continuous_const.sub continuous_id)).sub
      (hω.comp (continuous_const.max continuous_id))

def reverseTime (t : WindowTime 1) : WindowTime 1 :=
  ⟨1-t.1,show 1-t.1 ≤ 1 from tsub_le_self⟩

def reversePath (p : Path 1) : Path 1 := fun t => p (reverseTime t)

theorem reverseTime_coe (t : WindowTime 1) : ((reverseTime t).1:ℝ) = 1-(t.1:ℝ) := by
  exact NNReal.coe_sub t.2

theorem reverseTime_reverseTime (t : WindowTime 1) : reverseTime (reverseTime t) = t := by
  apply Subtype.ext
  exact tsub_tsub_cancel_of_le t.2

theorem reverseTime_cont : Continuous reverseTime :=
  Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

theorem reversePath_meas : Measurable reversePath :=
  measurable_pi_lambda _ (fun t => measurable_pi_apply (reverseTime t))

theorem reverse_bridge_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) :
    IdentDistrib (fun ω => reversePath (fullBridge W ω)) (fullBridge W) μ μ := by
  let : IsProbabilityMeasure μ := hW.isGaussianProcess.isProbabilityMeasure
  have hv := reversedMotion_brownian hW
  have H : IdentDistrib (fun ω t => reversedMotion W t ω) (fun ω t => W t ω) μ μ := by
    apply (identDistrib_iff_forall_finset_identDistrib (brownian_paths_measurable hv)
      (brownian_paths_measurable hW)).2
    intro I
    exact ⟨(hv.hasLaw I).aemeasurable,(hW.hasLaw I).aemeasurable,
      (hv.hasLaw I).map_eq.trans (hW.hasLaw I).map_eq.symm⟩
  let G (p : ℝ≥0 → ℝ) : Path 1 := fun t => p t.1-(t.1:ℝ)*p 1
  have hG : Measurable G := measurable_pi_lambda _ (fun t => (measurable_pi_apply t.1).sub
    (measurable_const.mul (measurable_pi_apply 1)))
  have hLaw := H.comp hG
  refine (IdentDistrib.of_ae_eq hLaw.aemeasurable_fst ?_).symm.trans hLaw
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω hz
  funext t
  change (W (1-t.1) ω-W (max 1 t.1) ω)-(t.1:ℝ)*(W (1-1) ω-W (max 1 1) ω) =
    W (1-t.1) ω-((reverseTime t).1:ℝ)*W 1 ω
  rw [tsub_self,max_self,hz,max_eq_left t.2,reverseTime_coe]
  ring

end MO491049.Window
end
end

-- Source module: WindowReverseEvent
section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace MO491049.Window

theorem windowHeight_reverse {p : Path 1} (hc : Continuous p) :
    windowHeight (reversePath p) = windowHeight p := by
  have h := windowHeight_max hc
  have g := windowHeight_max (hc.comp reverseTime_cont : Continuous (reversePath p))
  obtain ⟨t,ht⟩ := g.1
  obtain ⟨v,hv⟩ := h.1
  apply le_antisymm (ht.symm.le.trans (h.2 (reverseTime t)))
  have hh := g.2 (reverseTime v)
  change p (reverseTime (reverseTime v)) ≤ _ at hh
  rwa [reverseTime_reverseTime,hv] at hh

theorem windowFirst_add_reverse_le {p : Path 1} (hc : Continuous p) :
    windowFirst p + windowFirst (reversePath p) ≤ 1 := by
  obtain ⟨t,ht,hm⟩ := windowFirst_spec hc
  obtain ⟨r,hr,hn⟩ := windowFirst_spec (hc.comp reverseTime_cont : Continuous (reversePath p))
  change (r.1:ℝ) = windowFirst (reversePath p) at hr
  have hv : p (reverseTime r) = windowHeight p := hn.1.trans (windowHeight_reverse hc)
  have hle : (t.1:ℝ) ≤ (reverseTime r).1 := hm.2 hv
  rw [reverseTime_coe] at hle
  rw [← ht,← hr]
  linarith

theorem cap_crossing_early {p : Path 1} (hc : Continuous p) (H : ℝ) (f : ℝ → ℝ)
    (h0 : p ⟨0,by simp [WindowTime]⟩ ≤ H) (h1 : p ⟨1,by simp [WindowTime]⟩ ≤ H)
    (hf : ∀ t : WindowTime 1, p t ≤ f (t.1:ℝ)) (hh : ∃ t, H < p t) :
    p ∈ windowEvent 0 H (Ioc 0 (1/2)) f ∨
      reversePath p ∈ windowEvent 0 H (Ioc 0 (1/2)) (fun t => f (1-t)) := by
  have hr := hc.comp reverseTime_cont
  obtain ⟨t,ht,hm⟩ := windowFirst_spec hc
  obtain ⟨r,hr',hn⟩ := windowFirst_spec (show Continuous (reversePath p) from hr)
  change (r.1:ℝ) = windowFirst (reversePath p) at hr'
  obtain ⟨i,hi⟩ := hh
  have htop : H < windowHeight p := hi.trans_le ((windowHeight_max hc).2 i)
  have hrev : windowHeight (reversePath p) = windowHeight p := windowHeight_reverse hc
  have he : p (reverseTime r) = windowHeight p := hn.1.trans hrev
  have hpos : 0 < (t.1:ℝ) := by
    by_contra! h
    have ht0 : t = (⟨0,by simp [WindowTime]⟩ : WindowTime 1) := Subtype.ext (le_antisymm h (by simp))
    exact (not_lt_of_ge h0) (ht0 ▸ htop.trans_le hm.1.symm.le)
  have hrpos : 0 < (r.1:ℝ) := by
    by_contra! h
    have h1r : reverseTime r = (⟨1,by simp [WindowTime]⟩ : WindowTime 1) := by
      apply Subtype.ext
      change 1-r.1 = 1
      rw [show r.1 = 0 from le_antisymm h (by simp),tsub_zero]
    exact (not_lt_of_ge h1) (h1r ▸ htop.trans_le he.symm.le)
  by_cases half : windowFirst p ≤ 1/2
  · left
    change 0+windowFirst p ∈ Ioc 0 (1/2) ∧ H < windowHeight p ∧ windowHeight p ≤ _
    simp only [zero_add]
    exact ⟨⟨ht ▸ hpos,half⟩,htop,hm.1.symm.le.trans (ht ▸ hf t)⟩
  · right
    have hpair := windowFirst_add_reverse_le hc
    change 0+windowFirst (reversePath p) ∈ Ioc 0 (1/2) ∧ H < windowHeight (reversePath p) ∧
      windowHeight (reversePath p) ≤ _
    simp only [zero_add,hrev]
    refine ⟨⟨hr' ▸ hrpos,by linarith⟩,htop,?_⟩
    have hbound := he.symm.le.trans (hf (reverseTime r))
    rwa [reverseTime_coe,hr'] at hbound

theorem reverse_event_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) (H : ℝ) {K : Set ℝ}
    (hK : MeasurableSet K) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫⁻ ω, (windowEvent 0 H K f).indicator (fun _ => (1:ℝ≥0∞))
      (reversePath (fullBridge W ω)) ∂μ) = slabMass μ W H K f :=
  ((reverse_bridge_law hW).comp (measurable_const.indicator (windowEvent_meas _ _ hK hf) :
    Measurable ((windowEvent (L:=1) 0 H K f).indicator (fun _ => (1:ℝ≥0∞))))).lintegral_eq

end MO491049.Window
end
end

-- Source module: WindowCapLoss
section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace MO491049.Window

theorem cap_loss_early_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) {H : ℝ} (hH : 0 ≤ H)
    {f : ℝ → ℝ} (hf : Measurable f) :
    μ {ω | (∀ t : WindowTime 1, fullBridge W ω t ≤ f (t.1:ℝ)) ∧
      ∃ t, H < fullBridge W ω t} ≤
    slabMass μ W H (Ioc 0 (1/2)) f +
      slabMass μ W H (Ioc 0 (1/2)) (fun t => f (1-t)) := by
  let K := Ioc (0:ℝ) (1/2)
  let f' (t : ℝ) := f (1-t)
  let A := (fullBridge W) ⁻¹' windowEvent 0 H K f
  let R := (fun ω => reversePath (fullBridge W ω)) ⁻¹' windowEvent 0 H K f'
  have hr : Measurable f' := hf.comp (measurable_const.sub measurable_id)
  have hsub : {ω | (∀ t : WindowTime 1, fullBridge W ω t ≤ f (t.1:ℝ)) ∧
      ∃ t, H < fullBridge W ω t} ≤ᵐ[μ] (A ∪ R : Set Ω) := by
    filter_upwards [hW.cont,hW.eval_zero_ae_eq_zero] with ω hc hz hh
    apply cap_crossing_early (fullBridge_cont hc) H f _ _ hh.1 hh.2
    · simpa [fullBridge,hz] using hH
    · simpa [fullBridge] using hH
  have he (b : ℝ → ℝ) (hb : Measurable b) :
      μ ((fullBridge W) ⁻¹' windowEvent 0 H K b) = slabMass μ W H K b := by
    rw [slabMass_eq_measure hW H measurableSet_Ioc hb]
    congr 1
    ext ω
    simp [windowEvent,K]
  have hrev : μ R = slabMass μ W H K f' :=
    ((reverse_bridge_law hW).measure_mem_eq (windowEvent_meas _ _ measurableSet_Ioc hr)).trans
      (he f' hr)
  exact (measure_mono_ae hsub).trans ((measure_union_le A R).trans_eq (congrArg₂ (·+·) (he f hf) hrev))

end MO491049.Window
end
end

-- Source module: GlobalCap
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace MO491049.Window
open MO491049.Dyadic
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private theorem reflection_half_le {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t in Ioc (0:ℝ) (1/2), g (1-t)) ≤ ∫⁻ t in Icc (0:ℝ) 1, g t := by
  have h := (volume.measurePreserving_sub_left (1:ℝ)).setLIntegral_comp_preimage
    (s:=Icc 0 1) measurableSet_Icc hg
  apply le_trans _ h.le
  apply lintegral_mono_set
  intro t ht
  change 0 ≤ 1-t ∧ 1-t ≤ 1
  obtain ⟨ha,hb⟩ := ht
  constructor <;> linarith

private theorem positive_strip {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (H : ℝ) :
    (∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (f t-H)) =
      ENNReal.ofReal (∫ t in 0..1, max (f t-H) 0) := by
  have hfi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf
  have hH : IntegrableOn (fun _ : ℝ => H) (Ioc 0 1) :=
    integrableOn_const (hs:=by simp)
  have hplus := (hfi.sub hH).pos_part
  change Integrable (fun t => max (f t-H) 0) (volume.restrict (Ioc 0 1)) at hplus
  rw [← Measure.restrict_congr_set (μ:=volume) (s:=Ioc (0:ℝ) 1) (t:=Icc 0 1) Ioc_ae_eq_Icc,
    intervalIntegral.integral_of_le zero_le_one,ofReal_integral_eq_lintegral_ofReal hplus
      (ae_of_all _ fun t => le_max_right _ _)]
  apply lintegral_congr
  intro t
  simp

omit [MeasurableSpace Ω] in
private theorem high_cover (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (H : ℝ) :
    belowFunction W f ⊆ belowFunction W (fun t => min (f t) H) ∪
      {ω | (∀ t : WindowTime 1, fullBridge W ω t ≤ f (t.1:ℝ)) ∧ ∃ t, H < fullBridge W ω t} := by
  intro ω hw
  by_cases hb : ∀ t : WindowTime 1, fullBridge W ω t ≤ H
  · left
    intro t ht
    refine le_min (hw t ht) ?_
    let u : WindowTime 1 := ⟨⟨t,ht.1⟩,by exact_mod_cast ht.2⟩
    have he : t.toNNReal = u.1 := Real.toNNReal_of_nonneg ht.1
    rw [he]
    exact hb u
  · right
    push Not at hb
    refine ⟨?_,hb⟩
    intro t
    have hh : (t.1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨t.1.property,by exact_mod_cast t.property⟩
    have he : (t.1:ℝ).toNNReal = t.1 := by simp
    change bridge W t.1 ω ≤ f (t.1:ℝ)
    simpa only [he] using hw _ hh

/-- A uniform cap at height H loses at most a constant times H^-4 times the
area removed. The constant is independent of the barrier and of the budget. -/
theorem true_cap_loss (hW : IsBrownianReal W P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ), 0 < H → ∀ (f : ℝ → ℝ), Measurable f →
    IntervalIntegrable f volume 0 1 →
    P.real (belowFunction W f) - P.real (belowFunction W (fun t => min (f t) H)) ≤
      (C/H^4)*(∫ t in 0..1,max (f t-H) 0) := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B,hB,hhalf⟩ := early_bridge_bound hW
  refine ⟨2*B,by positivity,?_⟩
  intro H hH f hm hi
  let K := Ioc (0:ℝ) (1/2)
  let E : Set Ω := {ω | (∀ t : WindowTime 1, fullBridge W ω t ≤ f (t.1:ℝ)) ∧ ∃ t, H < fullBridge W ω t}
  let g (x : ℝ) := ENNReal.ofReal (f x-H)
  have hg : Measurable g := (hm.sub measurable_const).ennreal_ofReal
  have hsub : K ⊆ Icc (0:ℝ) 1 := fun _ hx => ⟨hx.1.le, hx.2.trans (by norm_num)⟩
  have hf' : Measurable (fun t : ℝ => f (1-t)) := hm.comp (measurable_const.sub measurable_id)
  have hslab {k : ℝ → ℝ} (hk : Measurable k) :
      slabMass P W H K k ≤ ENNReal.ofReal (B/H^4) * ∫⁻ t in K, ENNReal.ofReal (k t-H) := by
    rw [slabMass_eq_measure hW H measurableSet_Ioc hk]
    exact hhalf hH hk
  have hE := cap_loss_early_pair hW hH.le hm
  have hL : P E ≤ ENNReal.ofReal (B/H^4)*(∫⁻ t in Icc (0:ℝ) 1, g t) +
      ENNReal.ofReal (B/H^4)*(∫⁻ t in Icc (0:ℝ) 1, g t) := by
    refine hE.trans (add_le_add ?_ ?_)
    · exact (hslab hm).trans (mul_le_mul_right (lintegral_mono_set hsub) _)
    · exact (hslab hf').trans (mul_le_mul_right (reflection_half_le hg) _)
  let d := ∫ t in 0..1,max (f t-H) 0
  have hd : 0 ≤ d := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => le_max_right _ _)
  change P E ≤ ENNReal.ofReal (B/H^4)*(∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (f t-H)) +
    ENNReal.ofReal (B/H^4)*(∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (f t-H)) at hL
  rw [positive_strip hi H,← ENNReal.ofReal_mul (by positivity : 0 ≤ B/H^4),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) hd) (mul_nonneg (by positivity) hd)] at hL
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (by positivity) hd) (mul_nonneg (by positivity) hd))] at hReal
  have he : P.real (belowFunction W f) ≤ P.real (belowFunction W (fun t => min (f t) H)) + P.real E :=
    (measureReal_mono (high_cover W f H)).trans (measureReal_union_le _ _)
  change P.real E ≤ B/H^4*d + B/H^4*d at hReal
  change _ ≤ (2*B/H^4)*d
  calc
    _ ≤ P.real E := sub_le_iff_le_add'.mpr he
    _ ≤ _ := hReal.trans_eq (by ring)

end MO491049.Window
end
end

-- Source module: BudgetSpace
section
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace MO491049.Budget

variable {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsFiniteMeasure μ]

def integralOn (s : Set I) (hs : MeasurableSet s) : Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℝ))

theorem integralOn_apply (s : Set I) (hs : MeasurableSet s) (g : Lp ℝ 2 μ) :
    integralOn μ s hs g = ∫ x in s, g x ∂μ := by
  change inner ℝ (indicatorConstLp 2 hs _ (1:ℝ)) g = _
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ hs _ 1 g]
  simp

def domain (H A : ℝ) : Set (Lp ℝ 2 μ) :=
  Icc 0 (Lp.const 2 μ H) ∩ {f | integralOn μ Set.univ MeasurableSet.univ f ≤ A}

theorem domain_closed (H A : ℝ) : IsClosed (domain μ H A) :=
  isClosed_Icc.inter (isClosed_le (integralOn μ _ _).continuous continuous_const)

theorem domain_bound {H A : ℝ} {g : Lp ℝ 2 μ} (hg : g ∈ domain μ H A) :
    ‖g‖ ≤ ‖Lp.const 2 μ H‖ := by
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg hg.1.1, abs_of_nonneg (hg.1.1.trans hg.1.2)]
  exact hg.1.2

theorem domain_convex (H A : ℝ) : Convex ℝ (domain μ H A) := by
  intro x hx y hy r s hr hs hrs
  obtain ⟨⟨hx0,hxH⟩,hxA⟩ := hx
  obtain ⟨⟨hy0,hyH⟩,hyA⟩ := hy
  have hpt : ∀ᵐ t ∂μ, 0 ≤ (r • x+s • y) t ∧ (r • x+s • y) t ≤ H := by
    filter_upwards [(Lp.coeFn_nonneg x).mpr hx0,(Lp.coeFn_nonneg y).mpr hy0,
      (Lp.coeFn_le x _).mpr hxH,(Lp.coeFn_le y _).mpr hyH,Lp.coeFn_const 2 μ H,
      Lp.coeFn_add (r • x) (s • y),Lp.coeFn_smul r x,Lp.coeFn_smul s y]
      with t hx0 hy0 hxH hyH hc hadd h1 h2
    change (Lp.const 2 μ H) t = H at hc
    change 0 ≤ x t at hx0
    change 0 ≤ y t at hy0
    change x t ≤ (Lp.const 2 μ H) t at hxH
    change y t ≤ (Lp.const 2 μ H) t at hyH
    rw [hc] at hxH hyH
    change (r • x+s • y) t = (r • x) t + (s • y) t at hadd
    change (r • x) t = r*x t at h1
    change (s • y) t = s*y t at h2
    rw [hadd,h1,h2]
    exact ⟨add_nonneg (mul_nonneg hr hx0) (mul_nonneg hs hy0),by
      calc
        _ ≤ r*H+s*H := add_le_add (mul_le_mul_of_nonneg_left hxH hr) (mul_le_mul_of_nonneg_left hyH hs)
        _ = H := by rw [← add_mul, hrs, one_mul]⟩
  refine ⟨⟨(Lp.coeFn_nonneg _).mp (hpt.mono fun t h => h.1), (Lp.coeFn_le _ _).mp ?_⟩,?_⟩
  · filter_upwards [hpt,Lp.coeFn_const 2 μ H] with t h hc
    exact h.2.trans_eq hc.symm
  · change integralOn μ _ _ (r • x+s • y) ≤ A
    rw [map_add,map_smul,map_smul]
    change r * _ + s * _ ≤ A
    calc
      _ ≤ r*A+s*A := add_le_add (mul_le_mul_of_nonneg_left hxA hr) (mul_le_mul_of_nonneg_left hyA hs)
      _ = A := by rw [← add_mul,hrs,one_mul]

end MO491049.Budget
end
end

-- Source module: DyadicOrder
section
open MeasureTheory Filter Set Topology
namespace MO491049.Dyadic
noncomputable section

def node (n i : ℕ) : ℝ := (i:ℝ) / (2:ℝ)^n

private theorem node_mem {n i : ℕ} (hi : i ≤ 2^n) :
    node n i ∈ Icc (0:ℝ) 1 := by
  constructor
  · unfold node; positivity
  · rw [node, div_le_iff₀ (by positivity)]
    simp only [one_mul]
    exact_mod_cast hi

private theorem cell_mono {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hc : ∀ n i : ℕ, i < 2^n → 0 ≤ ∫ t in node n i..node n (i+1), f t)
    (n : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2^n) :
    (∫ t in 0..node n i, f t) ≤ (∫ t in 0..node n j, f t) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hm := node_mem (n:=n) (Nat.le_of_succ_le hj)
    have hm' := node_mem (n:=n) hj
    have H {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
        IntervalIntegrable f volume a b := by
      apply hf.mono_set
      rw [uIcc_of_le zero_le_one]
      exact uIcc_subset_Icc ha hb
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (H (by simp) hm) (H hm hm')]
    exact (ih (Nat.le_of_succ_le hj)).trans (le_add_of_nonneg_right (hc n j hj))

private def index (n : ℕ) (x : ℝ) := ⌊x*(2:ℝ)^n⌋₊

private lemma index_le {x : ℝ} (hx : x ≤ 1) (n : ℕ) : index n x ≤ 2^n := by
  apply Nat.floor_le_of_le
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hx (show 0≤(2:ℝ)^n by positivity)]

private lemma node_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => node n (index n x)) atTop (𝓝 x) := by
  exact (tendsto_nat_floor_mul_div_atTop hx).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ)))

theorem monotone_primitive_of_cells {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hc : ∀ n i : ℕ, i < 2^n → 0 ≤ ∫ t in node n i..node n (i+1), f t) :
    MonotoneOn (fun x => ∫ t in 0..x, f t) (Icc 0 1) := by
  have hcont := intervalIntegral.continuousOn_primitive_interval' hf Set.left_mem_uIcc
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hcont
  have lim {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :=
    (hcont x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (node_tendsto hx.1) (Eventually.of_forall fun n => node_mem (index_le hx.2 n)))
  intro x hx y hy hxy
  apply le_of_tendsto_of_tendsto (lim hx) (lim hy)
  exact Eventually.of_forall fun n =>
    cell_mono hf hc n (Nat.floor_mono (mul_le_mul_of_nonneg_right hxy (by positivity))) (index_le hy.2 n)

theorem ae_nonneg_of_cells {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hc : ∀ n i : ℕ, i < 2^n → 0 ≤ ∫ t in node n i..node n (i+1), f t) :
    ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → 0 ≤ f x := by
  have hder := hf.ae_hasDerivAt_integral
  rw [uIcc_of_le zero_le_one] at hder
  filter_upwards [hder] with x h hx
  have h' := (h hx 0 (by simp)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1) x hx)
  rw [← h']
  exact (monotone_primitive_of_cells hf hc).derivWithin_nonneg

end
end MO491049.Dyadic
end

-- Source module: Envelope
section
open MeasureTheory Filter Set Topology
namespace MO491049.Dyadic
noncomputable section

/-- A countable local description of a value below the essential lower envelope.
The a.e. quantifier is taken relative to the closed time interval. -/
def UnderEnvelope (f : ℝ → ℝ) (x value : ℝ) : Prop :=
  ∀ q : ℚ, (q:ℝ) < value → ∃ a b : ℚ, (a:ℝ) < x ∧ x < (b:ℝ) ∧
    ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → t ∈ Ioo (a:ℝ) (b:ℝ) → (q:ℝ) ≤ f t

theorem envelope_iff_ae {f g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    (∀ x ∈ Icc (0:ℝ) 1, UnderEnvelope f x (g x)) ↔
      ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → g t ≤ f t := by
  constructor
  · intro h
    have hall : ∀ᵐ t, ∀ q a b : ℚ,
        (∀ᵐ y, y ∈ Icc (0:ℝ) 1 → y ∈ Ioo (a:ℝ) (b:ℝ) → (q:ℝ) ≤ f y) →
        t ∈ Icc (0:ℝ) 1 → t ∈ Ioo (a:ℝ) (b:ℝ) → (q:ℝ) ≤ f t := by
      simp only [ae_all_iff]
      exact fun _ _ _ h => h
    filter_upwards [hall] with x hx hxI
    by_contra! hb
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hb
    obtain ⟨a,b,ha,hb,hlocal⟩ := h x hxI q hq₂
    exact hq₁.not_ge (hx q a b hlocal hxI ⟨ha,hb⟩)
  · intro h x hx q hq
    have hloc : {y : ℝ | (q:ℝ) < g y} ∈ 𝓝[Icc (0:ℝ) 1] x :=
      (hg x hx).tendsto (lt_mem_nhds hq)
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hloc
    obtain ⟨a,ha₁,ha₂⟩ := exists_rat_btwn (sub_lt_self x hε)
    obtain ⟨b,hb₁,hb₂⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    refine ⟨a,b,ha₂,hb₁,?_⟩
    filter_upwards [h] with t ht htI htab
    apply le_trans _ (ht htI)
    apply le_of_lt
    apply hsub
    refine ⟨?_,htI⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [htab.1, htab.2]

private lemma subcells {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (n i : ℕ) (hi : i < 2^n) :
    (∫ t in node n i..node n (i+1), f t - g t) =
    (∫ t in node n i..node n (i+1), f t) - ∫ t in node n i..node n (i+1), g t := by
  apply intervalIntegral.integral_sub
  all_goals apply IntervalIntegrable.mono_set (by first | exact hf | exact hg)
  all_goals
    rw [Set.uIcc_of_le zero_le_one]
    apply uIcc_subset_Icc
    · constructor
      · unfold node; positivity
      · rw [node, div_le_iff₀ (by positivity), one_mul]
        exact_mod_cast hi.le
    · constructor
      · unfold node; positivity
      · rw [node, div_le_iff₀ (by positivity), one_mul]
        exact_mod_cast hi

theorem cells_iff_envelope {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : ContinuousOn g (Icc 0 1)) :
    (∀ n i : ℕ, i < 2^n → (∫ t in node n i..node n (i+1), g t) ≤
      ∫ t in node n i..node n (i+1), f t) ↔
    (∀ x ∈ Icc (0:ℝ) 1, UnderEnvelope f x (g x)) := by
  rw [envelope_iff_ae hg]
  have hg' : IntervalIntegrable g volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one hg
  constructor
  · intro hc
    have h := ae_nonneg_of_cells (hf.sub hg') (fun n i hi => by
      rw [subcells hf hg' n i hi]; exact sub_nonneg.mpr (hc n i hi))
    exact h.mono fun _ ht hx => sub_nonneg.mp (ht hx)
  · intro h n i hi
    have hs {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 1) :
        IntervalIntegrable F volume (node n i) (node n (i+1)) := by
      apply hF.mono_set
      rw [uIcc_of_le zero_le_one]
      apply uIcc_subset_Icc
      all_goals
        constructor
        · unfold node; positivity
        · rw [node, div_le_iff₀ (by positivity), one_mul]
          exact_mod_cast (by omega : _)
    have hn : node n i ≤ node n (i+1) := by
      unfold node
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)
    apply intervalIntegral.integral_mono_ae_restrict hn (hs hg') (hs hf)
    change ∀ᵐ x ∂volume.restrict (Icc (node n i) (node n (i+1))), g x ≤ f x
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h] with x hx hxi
    apply hx
    constructor
    · exact le_trans (by unfold node; positivity) hxi.1
    · apply hxi.2.trans
      rw [node, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast hi

end
end MO491049.Dyadic
end

-- Source module: EnvelopeRep
section
open MeasureTheory Set Filter Topology
namespace MO491049.Dyadic
noncomputable section

def LowerTest (f : ℝ → ℝ) (q : ℚ) (x : ℝ) : Prop :=
  ∃ a b : ℚ, (a:ℝ) < x ∧ x < (b:ℝ) ∧
    ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → t ∈ Ioo (a:ℝ) (b:ℝ) → (q:ℝ) ≤ f t

private def lowerValues (H : ℝ) (f : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {v | v=0 ∨ ∃ q : ℚ, v=(q:ℝ) ∧ (q:ℝ) ≤ H ∧ LowerTest f q x}

def lowerRep (H : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := sSup (lowerValues H f x)

private theorem lower_zero_mem (H : ℝ) (f : ℝ → ℝ) (x : ℝ) : 0 ∈ lowerValues H f x :=
  Or.inl rfl

private theorem lower_cap (hH : 0 ≤ H) (f : ℝ → ℝ) (x : ℝ) :
    H ∈ upperBounds (lowerValues H f x) := by
  rintro v (rfl|⟨q,rfl,hq,_⟩)
  · exact hH
  · exact hq

theorem lowerRep_bounds (hH : 0 ≤ H) (f : ℝ → ℝ) (x : ℝ) :
    0 ≤ lowerRep H f x ∧ lowerRep H f x ≤ H :=
  ⟨le_csSup ⟨H,lower_cap hH f x⟩ (lower_zero_mem H f x),
    csSup_le ⟨0,lower_zero_mem H f x⟩ (lower_cap hH f x)⟩

private theorem lower_witness (h : z < lowerRep H f x) :
    ∃ v ∈ lowerValues H f x, z<v := by
  by_contra! hnone
  exact h.not_ge (csSup_le ⟨0,lower_zero_mem H f x⟩ hnone)

theorem lowerRep_lsc (hH : 0 ≤ H) (f : ℝ → ℝ) : LowerSemicontinuous (lowerRep H f) := by
  intro x z hz
  obtain ⟨v,hv,hzv⟩ := lower_witness hz
  rcases hv with rfl|⟨q,rfl,hq,a,b,hax,hxb,hw⟩
  · exact Filter.Eventually.of_forall (fun y => hzv.trans_le (lowerRep_bounds hH f y).1)
  · filter_upwards [Ioo_mem_nhds hax hxb] with y hy
    apply hzv.trans_le
    apply le_csSup ⟨H,lower_cap hH f y⟩
    exact Or.inr ⟨q,rfl,hq,a,b,hy.1,hy.2,hw⟩

theorem lowerRep_le_ae (f : ℝ → ℝ)
    (hf : ∀ᵐ y, y ∈ Icc (0:ℝ) 1 → 0 ≤ f y) (H : ℝ) :
    ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → lowerRep H f x ≤ f x := by
  have hall : ∀ᵐ t, ∀ q a b : ℚ,
      (∀ᵐ y, y ∈ Icc (0:ℝ) 1 → y ∈ Ioo (a:ℝ) (b:ℝ) → (q:ℝ) ≤ f y) →
      t ∈ Icc (0:ℝ) 1 → t ∈ Ioo (a:ℝ) (b:ℝ) → (q:ℝ) ≤ f t := by
    simp only [ae_all_iff]
    exact fun _ _ _ h => h
  filter_upwards [hf,hall] with x hx hw hxI
  apply csSup_le ⟨0,lower_zero_mem H f x⟩
  rintro v (rfl|⟨q,rfl,_,a,b,hax,hxb,hlocal⟩)
  · exact hx hxI
  · exact hw q a b hlocal hxI ⟨hax,hxb⟩

private theorem test_le_cap (hf : ∀ᵐ y, y ∈ Icc (0:ℝ) 1 → f y ≤ H)
    (hx : x ∈ Icc (0:ℝ) 1) {q : ℚ} (h : LowerTest f q x) : (q:ℝ) ≤ H := by
  obtain ⟨a,b,hax,hxb,hw⟩ := h
  by_contra! hq
  let A := max (a:ℝ) 0
  let B := min (b:ℝ) 1
  have hab : A < B := by
    dsimp [A,B]
    exact max_lt (lt_min (hax.trans hxb) (hax.trans_le hx.2))
      (lt_min (hx.1.trans_lt hxb) zero_lt_one)
  have hn : ∀ᵐ y, y ∉ Ioo A B := by
    filter_upwards [hf,hw] with y hy hwy hy'
    have hyI : y ∈ Icc (0:ℝ) 1 :=
      ⟨(le_max_right _ _).trans hy'.1.le, hy'.2.le.trans (min_le_right _ _)⟩
    have hyab : y ∈ Ioo (a:ℝ) (b:ℝ) :=
      ⟨(le_max_left _ _).trans_lt hy'.1, hy'.2.trans_le (min_le_left _ _)⟩
    exact hq.not_ge ((hwy hyI hyab).trans (hy hyI))
  rw [ae_iff] at hn
  have hz : volume (Ioo A B) = 0 := by simpa only [not_not,Set.ofPred_mem_eq] using hn
  exact (ne_of_gt (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr hab))) hz

theorem underEnvelope_iff_le_lowerRep (hH : 0≤H) (hf₀ : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → 0≤f t)
    (hfH : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → f t≤H) (hx : x∈Icc (0:ℝ) 1) (v : ℝ) :
    UnderEnvelope f x v ↔ v ≤ lowerRep H f x := by
  constructor
  · intro h
    by_contra! hb
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hb
    have hg : LowerTest f q x := h q hq₂
    exact hq₁.not_ge (le_csSup ⟨H,lower_cap hH f x⟩
      (Or.inr ⟨q,rfl,test_le_cap hfH hx hg,hg⟩ : (q:ℝ) ∈ lowerValues H f x))
  · intro h q hq
    obtain ⟨w,hw,hqw⟩ := lower_witness (hq.trans_le h)
    rcases hw with rfl|⟨r,rfl,_,a,b,hax,hxb,hlocal⟩
    · refine ⟨-1,2,?_,?_,?_⟩
      · norm_num; linarith [hx.1]
      · norm_num; linarith [hx.2]
      · exact hf₀.mono fun y hy hyI _ => hqw.le.trans (hy hyI)
    · refine ⟨a,b,hax,hxb,?_⟩
      exact hlocal.mono fun y hy hyI hyab => hqw.le.trans (hy hyI hyab)

theorem cells_iff_below_lowerRep {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : ContinuousOn g (Icc 0 1)) (hH : 0≤H)
    (hf₀ : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → 0≤f t) (hfH : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → f t≤H) :
    (∀ n i : ℕ, i < 2^n → (∫ t in node n i..node n (i+1), g t) ≤
      ∫ t in node n i..node n (i+1), f t) ↔
    ∀ x ∈ Icc (0:ℝ) 1, g x ≤ lowerRep H f x := by
  rw [cells_iff_envelope hf hg]
  exact forall₂_congr (fun x hx => underEnvelope_iff_le_lowerRep hH hf₀ hfH hx _)

end
end MO491049.Dyadic
end

-- Source module: EnvelopeProbability
section
open MeasureTheory ProbabilityTheory Set Topology Filter
open scoped unitInterval NNReal
namespace MO491049.Dyadic
noncomputable section

def cellLevel (n : ℕ) (f : ℝ → ℝ) : Set C(I,ℝ) :=
  {g | ∀ i : Fin (2^n), cellL (node n i) (node n (i+1)) g ≤
    ∫ t in node n i..node n (i+1),f t}

theorem cellLevel_closed (n : ℕ) (f : ℝ → ℝ) : IsClosed (cellLevel n f) := by
  let E (i : Fin (2^n)) := {g : C(I,ℝ) | cellL (node n i) (node n (i+1)) g ≤
    ∫ t in node n i..node n (i+1),f t}
  have heq : cellLevel n f = ⋂ i, E i := by ext g; simp [E,cellLevel]
  rw [heq]
  exact isClosed_iInter (fun i => isClosed_le (cellL _ _).continuous continuous_const)

private theorem grid_in {n i : ℕ} (h : i≤2^n) : node n i ∈ Icc (0:ℝ) 1 := by
  constructor
  · unfold node; positivity
  · rw [node,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast h

private theorem ibetween {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {x y : ℝ} (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    IntervalIntegrable f volume x y := by
  apply hf.mono_set
  rw [uIcc_of_le zero_le_one]
  exact uIcc_subset_Icc hx hy

private theorem even_node (n i : ℕ) : node (n+1) (2*i)=node n i := by
  unfold node
  push_cast
  rw [pow_succ]
  field_simp

theorem cellLevel_antitone {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    Antitone (fun n => cellLevel n f) := by
  apply antitone_nat_of_succ_le
  intro n g hg i
  have hi := i.isLt
  have hne : 2*(i:ℕ)+1 < 2^(n+1) := by rw [pow_succ]; omega
  let u := node (n+1) (2*(i:ℕ)+1)
  let l := node n (i:ℕ)
  let r := node n ((i:ℕ)+1)
  have hl : l∈Icc (0:ℝ) 1 := grid_in hi.le
  have hr : r∈Icc (0:ℝ) 1 := grid_in hi
  have hu : u∈Icc (0:ℝ) 1 := grid_in hne.le
  have h1 := hg ⟨2*(i:ℕ),by omega⟩
  have h2 := hg ⟨2*(i:ℕ)+1,hne⟩
  simp only [even_node] at h1 h2
  rw [show 2*(i:ℕ)+1+1=2*((i:ℕ)+1) by omega, even_node] at h2
  change cellL l u g ≤ ∫ t in l..u, f t at h1
  change cellL u r g ≤ ∫ t in u..r, f t at h2
  change cellL l r g ≤ ∫ t in l..r, f t
  have hg' : Continuous (fun t => g (clip t)) := g.continuous.comp clip_cont
  rw [cellL_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (hg'.intervalIntegrable l u) (hg'.intervalIntegrable u r),
    ← intervalIntegral.integral_add_adjacent_intervals (ibetween hf hl hu) (ibetween hf hu hr)]
  exact add_le_add h1 h2

theorem cellLevel_inter {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hH : 0≤H) (hf₀ : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → 0≤f t)
    (hfH : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → f t≤H) :
    (⋂ n, cellLevel n f) = {g | ∀ x ∈ Icc (0:ℝ) 1, g (clip x) ≤ lowerRep H f x} := by
  ext g
  rw [mem_iInter]
  change (∀ n, g ∈ cellLevel n f) ↔ ∀ x ∈ Icc (0:ℝ) 1, g (clip x) ≤ lowerRep H f x
  rw [← cells_iff_below_lowerRep (g:=fun t => g (clip t)) hf
    (g.continuous.comp clip_cont).continuousOn hH hf₀ hfH]
  exact ⟨fun h n i hi => h n ⟨i,hi⟩, fun h n i => h n i i.isLt⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem true_prob_tendsto {f : ℝ → ℝ} (hW : IsBrownianReal W P)
    (hf : IntervalIntegrable f volume 0 1) (hH : 0≤H)
    (hf₀ : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → 0≤f t) (hfH : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → f t≤H) :
    Tendsto (fun n => P.map (bridgePaths W) (cellLevel n f)) atTop
      (𝓝 (P (belowFunction W (lowerRep H f)))) := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  let μ := P.map (bridgePaths W)
  have lim := tendsto_measure_iInter_atTop (μ:=μ)
    (fun n => (cellLevel_closed n f).measurableSet.nullMeasurableSet) (cellLevel_antitone hf)
    ⟨0,measure_ne_top _ _⟩
  suffices heq : P (belowFunction W (lowerRep H f)) = P.map (bridgePaths W) (⋂ n,cellLevel n f) by
    rw [heq]
    exact lim
  rw [Measure.map_apply_of_aemeasurable (bridge_paths_gaussian hW).aemeasurable
    (MeasurableSet.iInter (fun n => (cellLevel_closed n f).measurableSet)),
    cellLevel_inter hf hH hf₀ hfH]
  apply measure_congr
  filter_upwards [bridge_rep hW] with ω hw
  apply propext
  change (∀ t ∈ Icc (0:ℝ) 1, bridge W t.toNNReal ω ≤ _) ↔
      ∀ t ∈ Icc (0:ℝ) 1, bridgePaths W ω (clip t) ≤ _
  apply forall₂_congr
  intro t ht
  rw [hw]
  have e : bridgeTime (clip t) = t.toNNReal := by
    ext
    simp [bridgeTime,clip,Set.projIcc_of_mem zero_le_one ht, Real.toNNReal_of_nonneg ht.1]
    rfl
  rw [e]

end
end MO491049.Dyadic
end

-- Source module: BudgetFill
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal unitInterval
namespace MO491049.Dyadic
noncomputable section

def pin (g : ℝ → ℝ) (t : ℝ) := if t=0 ∨ t=1 then 0 else g t

theorem pin_ae (g : ℝ → ℝ) : pin g =ᵐ[volume] g := by
  have hn (a : ℝ) : ∀ᵐ t : ℝ, t≠a := by simp [ae_iff]
  filter_upwards [hn 0,hn 1] with t h₀ h₁
  simp [pin,h₀,h₁]

theorem pin_zero_one (g : ℝ → ℝ) : pin g 0 = 0 ∧ pin g 1 = 0 := by simp [pin]

theorem lowerRep_integrable (hH : 0≤H) (f : ℝ → ℝ) :
    IntervalIntegrable (lowerRep H f) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply (integrableOn_const (s:=Ioc (0:ℝ) 1) (C:=H) (hs:=by simp)).mono'
    (lowerRep_lsc hH f).measurable.aestronglyMeasurable
  exact ae_of_all _ fun t => by
    simp only [Real.norm_eq_abs,abs_of_nonneg (lowerRep_bounds hH f t).1]
    exact (lowerRep_bounds hH f t).2

theorem lowerRep_area_le {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (hH : 0≤H)
    (hf₀ : ∀ᵐ t, t∈Icc (0:ℝ) 1 → 0≤f t) :
    (∫ t in 0..1, lowerRep H f t) ≤ ∫ t in 0..1, f t := by
  apply intervalIntegral.integral_mono_ae_restrict zero_le_one (lowerRep_integrable hH f) hf
  change ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), lowerRep H f t ≤ f t
  rw [ae_restrict_iff' measurableSet_Icc]
  exact lowerRep_le_ae f hf₀ H

def filled (H A : ℝ) (g : ℝ → ℝ) : ℝ → ℝ :=
  let B := ∫ t in 0..1,g t
  let θ := (A-B)/(H-B)
  pin (fun t => (1-θ)*g t+θ*H)

theorem filled_properties {H A : ℝ} (g : ℝ → ℝ) (hg : IntervalIntegrable g volume 0 1)
    (hgb : ∀ t, 0≤g t ∧ g t≤H) (hA : (∫ t in 0..1,g t)≤A) (hH : A≤H) :
    filled H A g 0=0 ∧ filled H A g 1=0 ∧
    (∀ t,0≤filled H A g t ∧ filled H A g t≤H) ∧
    (∀ t, t≠0 → t≠1 → g t≤filled H A g t) ∧
    IntervalIntegrable (filled H A g) volume 0 1 ∧
    (∫ t in 0..1, filled H A g t) = A := by
  let B := ∫ t in 0..1,g t
  let θ := (A-B)/(H-B)
  have hBA : B≤A := hA
  have hBH := hBA.trans hH
  have h0H := (hgb 0).1.trans (hgb 0).2
  have ht0 : 0≤θ := div_nonneg (sub_nonneg.mpr hBA) (sub_nonneg.mpr hBH)
  have ht1 : θ≤1 := by
    by_cases he : B=H
    · simp [θ,he]
    · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne hBH he))).mpr (by linarith)
  have hbar : (1-θ)*B+θ*H=A := by
    by_cases he : B=H
    · have ha : A=H := le_antisymm hH (he ▸ hBA)
      simp [θ,he,ha]
    · have ht : θ*(H-B)=A-B := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he))
      linarith
  let G (t : ℝ) := (1-θ)*g t+θ*H
  have hbG (t : ℝ) : g t≤G t ∧ G t≤H := by
    have h1 := mul_nonneg ht0 (sub_nonneg.mpr (hgb t).2)
    have h2 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (hgb t).2)
    dsimp [G]
    constructor <;> nlinarith
  have hGI : IntervalIntegrable G volume 0 1 := (hg.const_mul _).add intervalIntegrable_const
  have hpin : IntervalIntegrable (pin G) volume 0 1 := hGI.congr_ae (ae_restrict_of_ae (pin_ae G).symm)
  change pin G 0=0 ∧ pin G 1=0 ∧ _
  refine ⟨(pin_zero_one G).1,(pin_zero_one G).2,?_,?_,hpin,?_⟩
  · intro t
    change 0≤pin G t ∧ pin G t≤H
    unfold pin
    split
    · exact ⟨le_rfl,h0H⟩
    · exact ⟨(hgb t).1.trans (hbG t).1,(hbG t).2⟩
  · intro t h₀ h₁
    change g t≤pin G t
    rw [pin,if_neg (not_or.mpr ⟨h₀,h₁⟩)]
    exact (hbG t).1
  · change (∫ t in 0..1,pin G t)=A
    calc
      _ = ∫ t in 0..1,G t := intervalIntegral.integral_congr_ae ((pin_ae G).mono (fun _ h _ => h))
      _ = (1-θ)*B+θ*H := by
        rw [show G=(fun t => (1-θ)*g t+(θ*H)) from rfl,
          intervalIntegral.integral_add (hg.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
        simp [B]
      _ = A := hbar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem filled_event_le (hW : IsBrownianReal W P) {g : ℝ → ℝ} {A H : ℝ}
    (hg : IntervalIntegrable g volume 0 1) (hgb : ∀ t, 0≤g t ∧ g t≤H)
    (hA : (∫ t in 0..1,g t)≤A) (hH : A≤H) :
    P (belowFunction W g) ≤ P (belowFunction W (filled H A g)) := by
  obtain ⟨z,o,_,hm,_,_⟩ := filled_properties g hg hgb hA hH
  apply measure_mono_ae
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω hw hg' t ht
  by_cases ht0 : t=0
  · subst t; simp [z,bridge,hw]
  by_cases ht1 : t=1
  · subst t; simp [o,bridge]
  exact (hg' t ht).trans (hm t ht0 ht1)

end
end MO491049.Dyadic
end

-- Source module: ProfileRep
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal unitInterval
namespace MO491049.Dyadic
noncomputable section

abbrev unitVolume : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 1)

instance unitVolume_finite : IsFiniteMeasure unitVolume := by
  constructor
  simp [unitVolume]

def profileThreshold (n : ℕ) (i : Fin (2^n)) : Lp ℝ 2 unitVolume →L[ℝ] ℝ :=
  Budget.integralOn unitVolume (Ioc (node n i) (node n (i+1))) measurableSet_Ioc

theorem profileThreshold_eq (n : ℕ) (i : Fin (2^n)) (x : Lp ℝ 2 unitVolume) :
    profileThreshold n i x = ∫ t in node n i..node n (i+1), x t := by
  have hnode {j : ℕ} (hj : j≤2^n) : node n j ≤ 1 := by
    rw [node,div_le_iff₀ (by positivity),one_mul]; exact_mod_cast hj
  have hle : node n i ≤ node n (i+1) := by
    unfold node
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (i:ℕ)) (by positivity)
  rw [profileThreshold,Budget.integralOn_apply,intervalIntegral.integral_of_le hle]
  change (∫ t, x t ∂((volume : Measure ℝ).restrict (Ioc 0 1)).restrict (Ioc _ _)) = _
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr]
  exact Ioc_subset_Ioc (by unfold node; positivity) (hnode i.isLt)

theorem profile_data {H A : ℝ} {x : Lp ℝ 2 unitVolume} (hx : x ∈ Budget.domain unitVolume H A) :
    IntervalIntegrable (fun t => x t) volume 0 1 ∧
    (∀ᵐ t, t∈Icc (0:ℝ) 1 → 0≤x t) ∧ (∀ᵐ t, t∈Icc (0:ℝ) 1 → x t≤H) ∧
    (∫ t in 0..1, x t) ≤ A := by
  have h₀ := (Lp.coeFn_nonneg x).mpr hx.1.1
  have hH := (Lp.coeFn_le x _).mpr hx.1.2
  have hH' : ∀ᵐ t ∂unitVolume, x t ≤ H := by
    filter_upwards [hH,Lp.coeFn_const 2 unitVolume H] with t ht hc
    exact ht.trans_eq hc
  have h₀' : ∀ᵐ t ∂unitVolume, 0 ≤ x t := h₀
  have pass {Q : ℝ → Prop} (hQ : ∀ᵐ t ∂unitVolume, Q t) : ∀ᵐ t, t∈Icc (0:ℝ) 1 → Q t := by
    rw [← ae_restrict_iff' measurableSet_Icc]
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  refine ⟨?_,pass h₀',pass hH',?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (Lp.memLp x).integrable (by norm_num)
  · rw [intervalIntegral.integral_of_le zero_le_one]
    have hk : Budget.integralOn unitVolume univ MeasurableSet.univ x ≤ A := hx.2
    rw [Budget.integralOn_apply,Measure.restrict_univ] at hk
    exact hk

theorem profileLevel_eq (n : ℕ) (x : Lp ℝ 2 unitVolume) :
    cellLevel n x = {g | ∀ i : Fin (2^n),
      cellL (node n i) (node n (i+1)) g ≤ profileThreshold n i x} := by
  ext g
  simp only [cellLevel,mem_ofPred_eq,profileThreshold_eq]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem profile_limit (hW : IsBrownianReal W P) {H A : ℝ} (hH : 0≤H)
    {x : Lp ℝ 2 unitVolume} (hx : x∈Budget.domain unitVolume H A) :
    Tendsto (fun n => P.map (bridgePaths W) (cellLevel n x)) atTop
      (𝓝 (P (belowFunction W (lowerRep H x)))) := by
  obtain ⟨hi,hl,hu,_⟩ := profile_data hx
  exact true_prob_tendsto hW hi hH hl hu

theorem profile_admissible (hW : IsBrownianReal W P) {H A : ℝ} (hH : 0≤H) (hAH : A≤H)
    {x : Lp ℝ 2 unitVolume} (hx : x∈Budget.domain unitVolume H A) :
    ∃ g : ℝ → ℝ, g 0=0 ∧ g 1=0 ∧ (∀ t, 0≤g t ∧ g t≤H) ∧
      IntervalIntegrable g volume 0 1 ∧ (∫ t in 0..1,g t)=A ∧
      P (belowFunction W (lowerRep H x)) ≤ P (belowFunction W g) := by
  obtain ⟨hi,hl,_,hm⟩ := profile_data hx
  let e := lowerRep H (fun t => x t)
  have heI : IntervalIntegrable e volume 0 1 := lowerRep_integrable hH _
  have heb := lowerRep_bounds hH (fun t => x t)
  have heA := (lowerRep_area_le hi hH hl).trans hm
  obtain ⟨h₀,h₁,hb,_,hg,he⟩ := filled_properties e heI heb heA hAH
  exact ⟨filled H A e,h₀,h₁,hb,hg,he,filled_event_le hW heI heb heA hAH⟩

end
end MO491049.Dyadic
end

-- Source module: CappedComparison
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal unitInterval
namespace MO491049.Dyadic
noncomputable section

theorem profile_of_capped {H A : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hb : ∀ t∈Icc (0:ℝ) 1, 0≤f t ∧ f t≤H)
    (hA : (∫ t in 0..1,f t)≤A) :
    ∃ x ∈ Budget.domain unitVolume H A, x =ᵐ[unitVolume] f := by
  have hfi : Integrable f unitVolume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf
  have hb' : ∀ᵐ t ∂unitVolume, 0≤f t ∧ f t≤H := by
    exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hb t ⟨ht.1.le,ht.2⟩
  have hp : MemLp f 2 unitVolume := MemLp.of_bound hfi.aestronglyMeasurable H
    (hb'.mono fun t ht => by simpa only [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2)
  let x := hp.toLp f
  have hx : x =ᵐ[unitVolume] f := hp.coeFn_toLp
  refine ⟨x,⟨⟨(Lp.coeFn_nonneg x).mp ?_,(Lp.coeFn_le x _).mp ?_⟩,?_⟩,hx⟩
  · exact (hx.and hb').mono fun t h => h.1.symm ▸ h.2.1
  · filter_upwards [hx,hb',Lp.coeFn_const 2 unitVolume H] with t ht hb hc
    exact ht.trans_le (hb.2.trans_eq hc.symm)
  · change Budget.integralOn unitVolume univ MeasurableSet.univ x ≤ A
    rw [Budget.integralOn_apply,Measure.restrict_univ,integral_congr_ae hx]
    simpa only [intervalIntegral.integral_of_le zero_le_one] using hA

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem original_le_profile (hW : IsBrownianReal W P) {H A : ℝ} {f : ℝ → ℝ} (hH : 0≤H)
    (hf : IntervalIntegrable f volume 0 1) (hb : ∀ t∈Icc (0:ℝ) 1, 0≤f t ∧ f t≤H)
    (hA : (∫ t in 0..1,f t)≤A) :
    ∃ x ∈ Budget.domain unitVolume H A, P (belowFunction W f) ≤ P (belowFunction W (lowerRep H x)) := by
  obtain ⟨x,hx,hxf⟩ := profile_of_capped hf hb hA
  refine ⟨x,hx,measure_mono_ae ?_⟩
  obtain ⟨_,hl,hu,_⟩ := profile_data hx
  have hxf' : ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → x t = f t := by
    rw [← ae_restrict_iff' measurableSet_Icc,Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact hxf
  filter_upwards [bridge_continuous hW] with ω hw hgood
  have hpath : ContinuousOn (fun t : ℝ => bridge W t.toNNReal ω) (Icc 0 1) :=
    (hw.comp continuous_real_toNNReal).continuousOn
  have under := (envelope_iff_ae (f:=fun t => x t) hpath).mpr
    (hxf'.mono fun t ht hI => (hgood t hI).trans_eq (ht hI).symm)
  exact fun t ht => (underEnvelope_iff_le_lowerRep hH hl hu ht _).mp (under t ht)

end
end MO491049.Dyadic
end

-- Source module: Hilbert
section
open Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace MO491049

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem minimal_point {S : Set E} (hn : S.Nonempty) (hc : IsClosed S) (hv : Convex ℝ S) :
    ∃ p ∈ S, ∀ x ∈ S, ‖x-p‖^2 ≤ ‖x‖^2 - ‖p‖^2 := by
  obtain ⟨p,hp,hm⟩ := exists_norm_eq_iInf_of_complete_convex hn hc.isComplete hv (0 : E)
  refine ⟨p,hp,?_⟩
  intro x hx
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hv hp).mp hm x hx
  simp only [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at hi
  rw [@norm_sub_sq_real E]
  rw [real_inner_comm p x]
  linarith

theorem nested_minimal_limit {S : ℕ → Set E} (hs : Antitone S)
    (hc : ∀ n, IsClosed (S n)) (hv : ∀ n, Convex ℝ (S n)) (hn : ∀ n, (S n).Nonempty)
    {R : ℝ} (hR : ∀ x ∈ S 0, ‖x‖ ≤ R) :
    ∃ (p : ℕ → E) (a : E), (∀ n, p n ∈ S n) ∧
      (∀ n x, x ∈ S n → ‖x-p n‖^2 ≤ ‖x‖^2-‖p n‖^2) ∧
      Tendsto p atTop (𝓝 a) ∧ (∀ n, a ∈ S n) ∧
      (∀ x, (∀ n, x ∈ S n) → ‖x-a‖^2 ≤ ‖x‖^2-‖a‖^2) := by
  choose p hp hmin using fun n => minimal_point (hn n) (hc n) (hv n)
  let q (n : ℕ) := ‖p n‖^2
  have mono : Monotone q := by
    intro m n hmn
    have h := hmin m (p n) (hs hmn (hp n))
    dsimp [q]
    nlinarith [sq_nonneg ‖p n-p m‖]
  have hb : BddAbove (range q) := by
    refine ⟨R^2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hR _ (hs (Nat.zero_le n) (hp n))) 2
  have hq := (tendsto_atTop_ciSup mono hb).cauchySeq
  have cauchy : CauchySeq p := by
    rw [Metric.cauchySeq_iff] at hq ⊢
    intro ε he
    obtain ⟨N,hN⟩ := hq (ε^2) (sq_pos_of_pos he)
    refine ⟨N,?_⟩
    have aux : ∀ {i j : ℕ}, N ≤ i → i ≤ j → dist (p i) (p j) < ε := by
      intro i j hNi hij
      have hh := hN j (hNi.trans hij) i hNi
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (mono hij))] at hh
      have h := hmin i (p j) (hs hij (hp j))
      rw [dist_comm,dist_eq_norm]
      dsimp [q] at hh
      nlinarith [norm_nonneg (p j-p i)]
    intro i hi j hj
    rcases le_total i j with hij|hji
    · exact aux hi hij
    · rw [dist_comm]; exact aux hj hji
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨p,a,hp,hmin,ha,?_,?_⟩
  · intro n
    exact (hc n).mem_of_tendsto ha (eventually_atTop.2 ⟨n,fun k hk => hs hk (hp k)⟩)
  · intro x hx
    exact le_of_tendsto_of_tendsto' (((tendsto_const_nhds (x:=x)).sub ha).norm.pow 2)
      ((tendsto_const_nhds (x:=‖x‖^2)).sub (ha.norm.pow 2)) (fun n => hmin n x (hx n))

end MO491049
end
end

-- Source module: BarrierChoice
section
open Set Filter Topology
noncomputable section
namespace MO491049

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A dyadic relaxation has a canonical strong limit. The feasible region at a fixed
level involves only that level's Gaussian probabilities and the bounded budget set. -/
theorem canonical_limit {D : Set E} {F : ℕ → E → ℝ} {U : ℕ → ℝ}
    (lower : ∀ n x, x ∈ D → 0 ≤ F n x)
    (nested : ∀ {m n}, m ≤ n → ∀ x ∈ D, F n x ≤ F m x)
    (bounds : ∀ n x, x ∈ D → F n x ≤ U n)
    (attained : ∀ n, ∃ x ∈ D, F n x = U n)
    (closed : ∀ n a, IsClosed {x ∈ D | a ≤ F n x})
    (convex : ∀ n a, Convex ℝ {x ∈ D | a ≤ F n x})
    {R : ℝ} (bounded : ∀ x ∈ D, ‖x‖ ≤ R) :
    ∃ (p : ℕ → E) (a : E), Tendsto p atTop (𝓝 a) ∧ a ∈ D ∧
      (⨅ n, F n a) = ⨅ n, U n ∧
      (∀ x ∈ D, (⨅ n, F n x) ≤ ⨅ n, F n a) ∧
      (∀ x ∈ D, (⨅ n, F n x) = (⨅ n, F n a) →
        ‖x-a‖^2 ≤ ‖x‖^2-‖a‖^2) ∧
      (∀ n, p n ∈ D ∧ (⨅ j, U j) ≤ F n (p n) ∧
        ∀ x ∈ D, (⨅ j, U j) ≤ F n x → ‖x-p n‖^2 ≤ ‖x‖^2-‖p n‖^2) := by
  let M := ⨅ n, U n
  let S (n : ℕ) := {x ∈ D | M ≤ F n x}
  have bu : BddBelow (range U) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    obtain ⟨x,hx,he⟩ := attained n
    exact he ▸ lower n x hx
  have bf : ∀ x ∈ D, BddBelow (range fun n => F n x) := by
    intro x hx
    exact ⟨0,Set.forall_mem_range.2 (fun n => lower n x hx)⟩
  have sn : ∀ n, (S n).Nonempty := by
    intro n
    obtain ⟨x,hx,he⟩ := attained n
    exact ⟨x,hx,he.symm ▸ ciInf_le bu n⟩
  have hs : Antitone S := by
    intro m n hmn x hx
    exact ⟨hx.1,hx.2.trans (nested hmn x hx.1)⟩
  obtain ⟨p,a,hp,hmin,ha,hmem,hh⟩ :=
    nested_minimal_limit hs (fun n => closed n M) (fun n => convex n M) sn
      (fun x hx => bounded x hx.1)
  have hD : a ∈ D := (hmem 0).1
  have upper : ∀ x ∈ D, (⨅ n, F n x) ≤ M := by
    intro x hx
    exact le_ciInf fun n => (ciInf_le (bf x hx) n).trans (bounds n x hx)
  have heq : (⨅ n, F n a) = M :=
    le_antisymm (upper a hD) (le_ciInf (fun n => (hmem n).2))
  refine ⟨p,a,ha,hD,heq,?_,?_,?_⟩
  · intro x h
    rw [heq]
    exact upper x h
  · intro x hx eq
    apply hh
    intro n
    refine ⟨hx,?_⟩
    rw [← heq,← eq]
    exact ciInf_le (bf x hx) n
  · intro n
    exact ⟨(hp n).1,(hp n).2,fun x hx hz => hmin n x ⟨hx,hz⟩⟩

/-- Strict gain from mixing a capped barrier with a higher constant. -/
theorem probability_mix_gain {a b u q t : ℝ} (ha : 0 < a) (hau : a ≤ u)
    (ht : 0 ≤ t)
    (mix : Real.exp ((1-t)*Real.log a + t*Real.log b) ≤ q) :
    a + a*t*(Real.log b-Real.log u) ≤ q := by
  have hlog := Real.log_le_log ha hau
  have h1 := Real.add_one_le_exp (t*(Real.log b-Real.log a))
  have h2 : a*(t*(Real.log b-Real.log a)+1) ≤
      a*Real.exp (t*(Real.log b-Real.log a)) := mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a*Real.exp (t*(Real.log b-Real.log a)) =
      Real.exp ((1-t)*Real.log a+t*Real.log b) := by
    nth_rw 1 [← Real.exp_log ha]
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 := mul_nonneg (mul_nonneg ha.le ht) (sub_nonneg.mpr hlog)
  nlinarith [h2.trans (h3.le.trans mix)]

end MO491049
end
end

-- Source module: Relaxation
section
open Set Filter Topology
noncomputable section
namespace MO491049

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- It suffices that every finite test almost attain a common level. The witness
at the limit satisfies every test at the exact level. -/
theorem simultaneous_levels {D : Set E} {F : ℕ → E → ℝ} {v R : ℝ}
    (hn : ∀ {n m}, n ≤ m → ∀ x ∈ D, F m x ≤ F n x)
    (hc : ∀ n a, IsClosed {x ∈ D | a ≤ F n x})
    (hv : ∀ n a, Convex ℝ {x ∈ D | a ≤ F n x})
    (hs : ∀ n a, a < v → ∃ x ∈ D, a ≤ F n x)
    (hb : ∀ x ∈ D, ‖x‖ ≤ R) :
    ∃ (p : ℕ → E) (g : E), Tendsto p atTop (𝓝 g) ∧ g ∈ D ∧ (∀ n, v ≤ F n g) ∧
      (∀ x ∈ D, (∀ n, v ≤ F n x) → ‖x-g‖^2 ≤ ‖x‖^2-‖g‖^2) := by
  let δ (n : ℕ) := (1:ℝ)/(n+1)
  let S (n : ℕ) := {x ∈ D | v - δ n ≤ F n x}
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have anti : Antitone S := by
    intro n m hnm x hx
    obtain ⟨hx,hf⟩ := hx
    have hδ : δ m ≤ δ n := by unfold δ; gcongr
    refine ⟨hx,(sub_le_sub_left hδ _).trans (hf.trans (hn hnm x hx))⟩
  have hex (n : ℕ) : (S n).Nonempty := hs n _ (sub_lt_self _ (hp n))
  obtain ⟨p,g,_,_,hpconv,hg,hbest⟩ := nested_minimal_limit anti
    (fun n => hc n _) (fun n => hv n _) hex (fun x hx => hb x hx.1)
  have h0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => v-δ n) atTop (𝓝 v) := by simpa using tendsto_const_nhds.sub h0
  refine ⟨p,g,hpconv,(hg 0).1,?_,?_⟩
  · intro n
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hg m).2.trans (hn hm g (hg m).1)
  · intro x hx h
    exact hbest x (fun n => ⟨hx,(sub_le_self _ (hp n).le).trans (h n)⟩)

end MO491049
end
end

-- Source module: RelaxedOptimal
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal unitInterval
namespace MO491049.Dyadic
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private theorem domain_zero (hH : 0≤H) (hA : 0≤A) :
    (0 : Lp ℝ 2 unitVolume) ∈ Budget.domain unitVolume H A := by
  refine ⟨⟨le_rfl,(Lp.coeFn_nonneg _).mp ?_⟩,?_⟩
  · filter_upwards [Lp.coeFn_const 2 unitVolume H] with t ht
    change 0 ≤ Lp.const 2 unitVolume H t
    exact hH.trans_eq ht.symm
  · change Budget.integralOn unitVolume univ MeasurableSet.univ 0 ≤ A
    simpa using hA

def relaxValue (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (n : ℕ) (x : Lp ℝ 2 unitVolume) : ℝ :=
  (P.map (bridgePaths W)).real (cellLevel n x)

def capValue (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (H A : ℝ) :=
  sInf (Set.range fun n => sSup (relaxValue W P n '' Budget.domain unitVolume H A))

theorem capped_relaxation (hW : IsBrownianReal W P) {A H : ℝ} (hA : 0≤A) (hAH : A≤H)
    (hc : ∀ n r, IsClosed {x ∈ Budget.domain unitVolume H A | r≤relaxValue W P n x})
    (hc' : ∀ n r, Convex ℝ {x ∈ Budget.domain unitVolume H A | r≤relaxValue W P n x}) :
    ∃ (p : ℕ → Lp ℝ 2 unitVolume) (x : Lp ℝ 2 unitVolume) (g : ℝ → ℝ),
      Tendsto p atTop (𝓝 x) ∧ x∈Budget.domain unitVolume H A ∧
      P.real (belowFunction W (lowerRep H x))=capValue W P H A ∧
      (∀ y ∈ Budget.domain unitVolume H A, P.real (belowFunction W (lowerRep H y)) =
        capValue W P H A → ‖y-x‖^2 ≤ ‖y‖^2-‖x‖^2) ∧
      g 0=0 ∧ g 1=0 ∧ (∀ t, 0≤g t ∧ g t≤H) ∧
      IntervalIntegrable g volume 0 1 ∧ (∫ t in 0..1,g t)=A ∧
      P.real (belowFunction W g)=capValue W P H A ∧
      (∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 → (∀ t∈Icc (0:ℝ) 1,0≤f t ∧ f t≤H) →
        (∫ t in 0..1,f t)≤A → P (belowFunction W f)≤P (belowFunction W g)) := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  let D := Budget.domain unitVolume H A
  let F := relaxValue W P
  let U (n : ℕ) := sSup (F n '' D)
  let v := capValue W P H A
  let actual (x : Lp ℝ 2 unitVolume) := P.real (belowFunction W (lowerRep H x))
  have hH := hA.trans hAH
  have hnz : (0 : Lp ℝ 2 unitVolume) ∈ D := domain_zero hH hA
  have upper (n : ℕ) : BddAbove (F n '' D) := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,_,rfl⟩
    change (P.map (bridgePaths W)).real (cellLevel n x) ≤ 1
    have : IsProbabilityMeasure (P.map (bridgePaths W)) :=
      Measure.isProbabilityMeasure_map (bridge_paths_gaussian hW).aemeasurable
    exact (measureReal_mono (subset_univ _)).trans_eq (by simp)
  have below : BddBelow (range U) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (measureReal_nonneg : 0 ≤ F n 0).trans (le_csSup (upper n) ⟨0,hnz,rfl⟩)
  have anti {n m : ℕ} (hnm : n ≤ m) (x : Lp ℝ 2 unitVolume) (hx : x∈D) : F m x≤F n x :=
    measureReal_mono (cellLevel_antitone (profile_data hx).1 hnm)
  have lim {x : Lp ℝ 2 unitVolume} (hx : x∈D) : Tendsto (fun n => F n x) atTop (𝓝 (actual x)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp (profile_limit hW hH hx)
  have dominates {x : Lp ℝ 2 unitVolume} (hx : x∈D) (n : ℕ) : actual x ≤ F n x :=
    le_of_tendsto (lim hx) ((eventually_ge_atTop n).mono (fun _ hn => anti hn x hx))
  have maxim {x : Lp ℝ 2 unitVolume} (hx : x∈D) : actual x ≤ v := by
    apply le_csInf (range_nonempty U)
    rintro _ ⟨n,rfl⟩
    exact (dominates hx n).trans (le_csSup (upper n) ⟨x,hx,rfl⟩)
  have almost (n : ℕ) (r : ℝ) (hr : r<v) : ∃ x∈D,r≤F n x := by
    have hrv := hr.trans_le (csInf_le below (mem_range_self n))
    by_contra! hn
    exact hrv.not_ge (csSup_le ⟨F n 0,0,hnz,rfl⟩ (by rintro _ ⟨x,hx,rfl⟩; exact (hn x hx).le))
  obtain ⟨p,x,hp,hx,hv,hmin⟩ := simultaneous_levels (D:=D) (F:=F)
    (fun h x hx => anti h x hx) hc hc' almost (fun y hy => Budget.domain_bound unitVolume hy)
  have hvx : actual x=v := le_antisymm (maxim hx) (ge_of_tendsto' (lim hx) hv)
  obtain ⟨g,h₀,h₁,hb,hi,he,hg⟩ := profile_admissible hW hH hAH hx
  have all {f : ℝ → ℝ} (hi' : IntervalIntegrable f volume 0 1)
      (hb' : ∀ t ∈ Icc (0:ℝ) 1, 0≤f t ∧ f t≤H) (ha : (∫ t in 0..1,f t)≤A) :
      P.real (belowFunction W f) ≤ v := by
    obtain ⟨y,hy,hcomp⟩ := original_le_profile hW hH hi' hb' ha
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hcomp).trans (maxim hy)
  have hgval : P.real (belowFunction W g)=v :=
    le_antisymm (all hi (fun t _ => hb t) he.le)
      (hvx ▸ ENNReal.toReal_mono (measure_ne_top _ _) hg)
  refine ⟨p,x,g,hp,hx,hvx,?_,h₀,h₁,hb,hi,he,hgval,?_⟩
  · intro y hy hyv
    exact hmin y hy fun n => le_trans hyv.symm.le (dominates hy n)
  · intro f hi' hb' ha
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact (all hi' hb' ha).trans_eq hgval.symm

end
end MO491049.Dyadic
end

-- Source module: Superlevel
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace MO491049.Gaussian

theorem orthant_convex {m : ℕ} (hm0 : 0 < m) (μ : Measure (Fin m → ℝ)) [IsGaussian μ]
    (hm : ∫ x, x ∂μ = 0) (u : ℝ≥0∞) : Convex ℝ {a | u ≤ μ (Iic a)} := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
  intro a ha b hb r s hr hs hrs
  rcases hr.eq_or_lt with he|hr
  · subst r
    simp_all
  rcases hs.eq_or_lt with he|hs
  · subst s
    simp_all
  have h := centered_orthant μ hm hs (show s<1 by linarith) a b
  have e : 1-s = r := by linarith
  rw [e] at h
  change u ≤ μ (Iic (r • a + s • b))
  calc
    u = u^r * u^s := by rw [← ENNReal.rpow_add_of_nonneg r s hr.le hs.le,hrs,ENNReal.rpow_one]
    _ ≤ (μ (Iic a))^r * (μ (Iic b))^s :=
      mul_le_mul (ENNReal.rpow_le_rpow ha hr.le) (ENNReal.rpow_le_rpow hb hs.le) zero_le zero_le
    _ ≤ _ := h

theorem real_orthant_convex {m : ℕ} (hm0 : 0 < m) (μ : Measure (Fin m → ℝ)) [IsGaussian μ]
    (hm : ∫ x, x ∂μ = 0) (r : ℝ) : Convex ℝ {a | r ≤ μ.real (Iic a)} := by
  have eq : {a | r ≤ μ.real (Iic a)} = {a | ENNReal.ofReal r ≤ μ (Iic a)} := by
    ext a
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).symm
  rw [eq]
  exact orthant_convex hm0 μ hm _

end MO491049.Gaussian
end
end

-- Source module: FiniteLevels
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace MO491049.Gaussian
open MO491049.Dyadic
variable {Ω : Type*} [MeasurableSpace Ω]

def levelProb (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (n : ℕ) (x : Lp ℝ 2 unitVolume) : ℝ :=
  (P.map (bridgePaths W)).real (cellLevel n x)

private def obs (n : ℕ) : C(I,ℝ) →L[ℝ] (Fin (2^n) → ℝ) :=
  ContinuousLinearMap.pi fun i => cellL (node n i) (node n (i+1))

private def thresholds (n : ℕ) : Lp ℝ 2 unitVolume →L[ℝ] (Fin (2^n) → ℝ) :=
  ContinuousLinearMap.pi (profileThreshold n)

private def obsLaw (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (n : ℕ) :=
  (P.map (bridgePaths W)).map (obs n)

private theorem level_eq {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (n : ℕ) (x : Lp ℝ 2 unitVolume) :
    levelProb W P n x = (obsLaw W P n).real (Iic (thresholds n x)) := by
  unfold levelProb obsLaw Measure.real
  rw [Measure.map_apply (obs n).continuous.measurable measurableSet_Iic, profileLevel_eq]
  rfl

theorem level_closed {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianReal W P)
    (n : ℕ) (H A r : ℝ) :
    IsClosed {x ∈ Budget.domain unitVolume H A | r ≤ levelProb W P n x} := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  let ν := obsLaw W P n
  let : IsGaussian (P.map (bridgePaths W)) := (bridge_paths_gaussian hW).isGaussian_map
  let : IsGaussian ν := inferInstanceAs (IsGaussian ((P.map (bridgePaths W)).map (obs n)))
  have hc : IsClosed {z : Fin (2^n) → ℝ | r ≤ ν.real (Iic z)} :=
    MO491049.Finite.closed_threshold ν (Y:=fun i z => z i) (fun i => measurable_pi_apply i) r
  simp only [level_eq]
  exact (Budget.domain_closed unitVolume H A).inter (hc.preimage (thresholds n).continuous)

theorem level_convex {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianReal W P)
    (n : ℕ) (H A r : ℝ) :
    Convex ℝ {x ∈ Budget.domain unitVolume H A | r ≤ levelProb W P n x} := by
  let ν := P.map (bridgePaths W)
  let : IsGaussian ν := (bridge_paths_gaussian hW).isGaussian_map
  let η := ν.map (obs n)
  let : IsGaussian η := inferInstanceAs (IsGaussian (ν.map (obs n)))
  have hν : (∫ x, id x ∂ν) = 0 := by
    rw [show ν = P.map (bridgePaths W) from rfl,
      integral_map (bridge_paths_gaussian hW).aemeasurable aestronglyMeasurable_id]
    exact path_center hW
  have hη : (∫ x, x ∂η) = 0 := by
    change (∫ x, id x ∂(ν.map (obs n))) = 0
    rw [integral_map (obs n).continuous.aemeasurable aestronglyMeasurable_id]
    change (∫ x, obs n x ∂ν) = 0
    rw [(obs n).integral_comp_id_comm IsGaussian.integrable_id,
      show (∫ x, x ∂ν) = 0 from hν,map_zero]
  have hc := real_orthant_convex (by positivity : 0 < 2^n) η hη r
  simp only [level_eq]
  exact (Budget.domain_convex unitVolume H A).inter (hc.linear_preimage (thresholds n).toLinearMap)

end MO491049.Gaussian
end
end

-- Source module: CappedOptimal
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace MO491049.Dyadic
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

theorem capped_optimal (hW : IsBrownianReal W P) {A H : ℝ} (hA : 0≤A) (hAH : A≤H) :
    ∃ g : ℝ → ℝ, g 0=0 ∧ g 1=0 ∧ (∀ t, 0≤g t ∧ g t≤H) ∧
      IntervalIntegrable g volume 0 1 ∧ (∫ t in 0..1,g t)=A ∧
      P.real (belowFunction W g) = capValue W P H A ∧
      (∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 → (∀ t∈Icc (0:ℝ) 1, 0≤f t ∧ f t≤H) →
        (∫ t in 0..1,f t)≤A → P (belowFunction W f)≤P (belowFunction W g)) := by
  obtain ⟨_,_,g,_,_,_,_,hg⟩ := capped_relaxation hW hA hAH
    (fun n r => Gaussian.level_closed hW n H A r) (fun n r => Gaussian.level_convex hW n H A r)
  exact ⟨g,hg⟩

theorem capped_canonical (hW : IsBrownianReal W P) {A H : ℝ} (hA : 0≤A) (hAH : A≤H) :
    ∃ (p : ℕ → Lp ℝ 2 unitVolume) (x : Lp ℝ 2 unitVolume),
      Tendsto p atTop (𝓝 x) ∧ x∈Budget.domain unitVolume H A ∧
      P.real (belowFunction W (lowerRep H x))=capValue W P H A ∧
      (∀ y ∈ Budget.domain unitVolume H A, P.real (belowFunction W (lowerRep H y))=
        capValue W P H A → ‖y-x‖^2 ≤ ‖y‖^2-‖x‖^2) := by
  obtain ⟨p,x,_,hp,hx,he,hm,_⟩ := capped_relaxation hW hA hAH
    (fun n r => Gaussian.level_closed hW n H A r) (fun n r => Gaussian.level_convex hW n H A r)
  exact ⟨p,x,hp,hx,he,hm⟩

end
end MO491049.Dyadic
end

-- Source module: CapBudget
section
open Set Filter Topology
noncomputable section
namespace MO491049

/-- A quantitative restoration of the prescribed area after cutting off a high tail.
The input probabilities are those before the cut, after it, and after mixing. -/
theorem restore_after_cap {A R p b U c D z a q : ℝ}
    (hA : 0 < A) (hR : A < R) (hp : 0 < p) (hd : 0 ≤ D) (hdA : D ≤ A)
    (hz : p/2 ≤ z) (haU : a ≤ U) (hU : 0 < U) (hb : U < b)
    (hc : 0 ≤ c) (hsmall : c*A ≤ p/4)
    (rate : c < (p/4)*(Real.log b-Real.log U)/R)
    (loss : z-a ≤ c*D)
    (mix : Real.exp ((1-D/(R-A+D))*Real.log a+(D/(R-A+D))*Real.log b) ≤ q) :
    z ≤ q ∧ (0 < D → z < q) := by
  have hden : 0 < R-A+D := by linarith
  have hRpos : 0 < R := hA.trans hR
  have hcap : p/4 ≤ a := by nlinarith [mul_le_mul_of_nonneg_left hdA hc]
  have ht : 0 ≤ D/(R-A+D) := div_nonneg hd hden.le
  have hlog : 0 < Real.log b - Real.log U := sub_pos.mpr (Real.log_lt_log hU hb)
  have hgain := probability_mix_gain (lt_of_lt_of_le (by linarith : 0 < p/4) hcap)
    haU ht mix
  have ht' : D/R ≤ D/(R-A+D) := by
    exact div_le_div_of_nonneg_left hd hden (by linarith)
  have hsimple : (p/4)*(D/R)*(Real.log b-Real.log U) ≤
      a*(D/(R-A+D))*(Real.log b-Real.log U) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul hcap ht' (by positivity) (by linarith)) hlog.le
  have hgain' : a + D*((p/4)*(Real.log b-Real.log U)/R) ≤ q := by
    calc
      _ = a + (p/4)*(D/R)*(Real.log b-Real.log U) := by ring
      _ ≤ a + a*(D/(R-A+D))*(Real.log b-Real.log U) := by linarith only [hsimple]
      _ ≤ q := hgain
  constructor
  · nlinarith [mul_nonneg hd (sub_nonneg.mpr rate.le)]
  · intro hpos
    nlinarith [mul_pos hpos (sub_pos.mpr rate)]

theorem constant_budget_weights {A R D : ℝ} (hR : A < R)
    (hd : 0 ≤ D) :
    let t := D/(R-A+D)
    0 ≤ t ∧ t < 1 ∧ (1-t)*(A-D)+t*R=A := by
  dsimp
  have hden : 0 < R-A+D := by linarith
  refine ⟨div_nonneg hd hden.le,(div_lt_one hden).mpr (by linarith),?_⟩
  field_simp [hden.ne']
  ring

end MO491049
end
end

-- Source module: CutoffChoice
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace MO491049.Dyadic
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

abbrev success (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) := P.real (belowFunction W f)

omit [MeasurableSpace Ω] in
theorem below_const_eq (W : ℝ≥0 → Ω → ℝ) (R : ℝ) :
    belowFunction W (fun _ => R) = belowConstant W R := by
  ext ω
  constructor
  · intro h t
    have he : (t:ℝ).toNNReal=bridgeTime t := Real.toNNReal_of_nonneg t.property.1
    simpa only [← he] using h t t.property
  · intro h t ht
    have he : t.toNNReal=bridgeTime ⟨t,ht⟩ := Real.toNNReal_of_nonneg ht.1
    exact he ▸ h (⟨t,ht⟩:unitInterval)

private def cdfAt (a : ℝ) := (gaussianReal 0 (1/12:ℝ≥0)).real (Iic a)

theorem area_le_cdf (hW : IsBrownianReal W P) {f : ℝ → ℝ} {A : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hm : (∫ t in 0..1,f t) ≤ A) :
    success W P f ≤ (gaussianReal 0 (1/12:ℝ≥0)).real (Iic A) :=
  (true_uniform_area_upper hW hf rfl).trans (measureReal_mono (Iic_subset_Iic.mpr hm))

theorem choose_cut_height {R p A b U C : ℝ} (hA : 0<A) (hR : A<R) (hp : 0<p)
    (hU : 0<U) (hb : U<b) (_hC : 0≤C) :
    ∃ H : ℝ, R≤H ∧ 0<H ∧
      (C/H^4)*A ≤ p/4 ∧ C/H^4 < (p/4)*(Real.log b-Real.log U)/R := by
  let m := min (p/(4*A)) ((p/4)*(Real.log b-Real.log U)/R)
  have hh := sub_pos.mpr (Real.log_lt_log hU hb)
  have hRpos := hA.trans hR
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  let H := max (max R 1) (C/m)+1
  have ht : max (max R 1) (C/m) < H := lt_add_of_pos_right _ zero_lt_one
  have hr : R≤H := ((le_max_left R 1).trans (le_max_left _ _)).trans ht.le
  have h1 : 1≤H := ((le_max_right R 1).trans (le_max_left _ _)).trans ht.le
  have hpos : 0<H := zero_lt_one.trans_le h1
  have hr' : C/m<H := (le_max_right _ _).trans_lt ht
  have hpow : H≤H^4 := le_self_pow₀ h1 (by norm_num)
  have hc : C/H^4 < m := (div_lt_iff₀ (by positivity)).mpr <|
    ((div_lt_iff₀ hm).mp hr').trans_le (by rw [mul_comm m]; exact mul_le_mul_of_nonneg_right hpow hm.le)
  have h₁ := hc.trans_le (min_le_left _ _)
  have h₂ := hc.trans_le (min_le_right _ _)
  refine ⟨H,hr,hpos,?_,h₂⟩
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  calc
    _ = (C/H^4)*(4*A) := by ring
    _ ≤ p := ((lt_div_iff₀ (show 0<4*A by positivity)).mp h₁).le

theorem choose_cut_data (hW : IsBrownianReal W P) {A C : ℝ} (hA : 0<A) (hC : 0≤C) :
    ∃ R H U : ℝ, A<R ∧ R≤H ∧ 0<H ∧
      0 < success W P (fun _ => A) ∧ 0<U ∧ U<success W P (fun _ => R) ∧
      (∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 → (∫ t in 0..1,f t)≤A → success W P f≤U) ∧
      (C/H^4)*A ≤ success W P (fun _ => A)/4 ∧
      C/H^4 < (success W P (fun _ => A)/4)*
        (Real.log (success W P (fun _ => R))-Real.log U)/R := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  let U := cdfAt A
  let p := success W P (fun _ => A)
  have hp : 0<p := by
    change 0 < P.real (belowFunction W (fun _ => A))
    rw [below_const_eq]
    exact ENNReal.toReal_pos (ne_of_gt (bridge_constant_pos hW hA)) (measure_ne_top _ _)
  have huu : U<1 := area_upper_strict A
  have hu : 0<U := hp.trans_le (area_le_cdf hW intervalIntegrable_const (by simp))
  have he : ∀ᶠ n : ℕ in atTop, U<P.real (belowConstant W n) :=
    (bridge_constant_tendsto_one hW) (lt_mem_nhds huu)
  have hea : ∀ᶠ n : ℕ in atTop, A<(n:ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop A
  obtain ⟨n,hn,ha⟩ := (he.and hea).exists
  have hb : U<success W P (fun _ => (n:ℝ)) := by
    simpa only [success,below_const_eq] using hn
  obtain ⟨H,hr,hH,h1,h2⟩ := choose_cut_height (C:=C) hA ha hp hu hb hC
  exact ⟨n,H,U,ha,hr,hH,hp,hu,hb,fun _ hf hm => area_le_cdf hW hf hm,h1,h2⟩

theorem real_mix (hW : IsBrownianReal W P) {θ : ℝ} (ht : 0<θ) (ht' : θ<1)
    (f g : ℝ → ℝ) (hf : 0<success W P f) (hg : 0<success W P g) :
    Real.exp ((1-θ)*Real.log (success W P f)+θ*Real.log (success W P g)) ≤
    success W P (fun t => (1-θ)*f t+θ*g t) := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  have h := Gaussian.bridge_measures_logConcave hW ht ht' f g
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow] at hh
  rw [Real.exp_add,mul_comm (1-θ),mul_comm θ,
    ← Real.rpow_def_of_pos hf,← Real.rpow_def_of_pos hg]
  exact hh

end
end MO491049.Dyadic
end

-- Source module: PointwiseHull
section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal unitInterval
noncomputable section
namespace MO491049.Gaussian
open MO491049.Dyadic

private abbrev Minorants (f : ℝ → ℝ) := {p : C(I,ℝ) // ∀ t : I, p t ≤ f t}

def barrierHull (f : ℝ → ℝ) (t : ℝ) : ℝ := ⨆ p : Minorants f, p.val (clip t)

private theorem hull_bdd (f : ℝ → ℝ) (t : ℝ) :
    BddAbove (range (fun p : Minorants f => p.val (clip t))) :=
  ⟨f (clip t), forall_mem_range.mpr fun p => p.property _⟩

theorem hull_lsc (f : ℝ → ℝ) : LowerSemicontinuous (barrierHull f) :=
  lowerSemicontinuous_ciSup (hull_bdd f) (fun p => (p.val.continuous.comp clip_cont).lowerSemicontinuous)

theorem hull_bounds {f : ℝ → ℝ} (h0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t) :
    (∀ t, 0 ≤ barrierHull f t) ∧ (∀ t ∈ Icc (0:ℝ) 1, barrierHull f t ≤ f t) := by
  let z : Minorants f := ⟨0,fun t => h0 t t.property⟩
  let : Nonempty (Minorants f) := ⟨z⟩
  constructor
  · intro t
    exact le_ciSup (hull_bdd f t) z
  · intro t ht
    apply ciSup_le
    intro p
    have ht' : clip t = (⟨t,ht⟩:I) := Set.projIcc_of_mem zero_le_one ht
    rw [ht']
    exact p.property _

theorem hull_event_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {f : ℝ → ℝ} (h0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t) :
    P (belowFunction W f) = P (belowFunction W (barrierHull f)) := by
  rw [← below_law hW,← below_law hW]
  congr 1
  ext p
  constructor
  · intro hp t
    let q : Minorants f := ⟨p,hp⟩
    have h := le_ciSup (hull_bdd f t) q
    have ht : clip t = t := Set.projIcc_of_mem zero_le_one t.property
    change p t ≤ barrierHull f t
    simpa only [barrierHull,ht,q] using h
  · intro hp t
    exact (hp t).trans ((hull_bounds h0).2 t t.property)

theorem hull_integral {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t) :
    IntervalIntegrable (barrierHull f) volume 0 1 ∧
      (∫ t in 0..1, barrierHull f t) ≤ ∫ t in 0..1, f t := by
  obtain ⟨hlo,hhi⟩ := hull_bounds h0
  have hI : IntegrableOn f (Ioc 0 1) := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hf
  have hJ : IntegrableOn (barrierHull f) (Ioc 0 1) := by
    apply hI.mono' (hull_lsc f).measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=1))] with t ht
    simpa [Real.norm_eq_abs,abs_of_nonneg (hlo t)] using hhi t (Ioc_subset_Icc_self ht)
  have hK := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hJ
  exact ⟨hK,intervalIntegral.integral_mono_on zero_le_one hK hf hhi⟩

end MO491049.Gaussian
end
end

-- Source module: CutoffOptimal
section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace MO491049.Dyadic
noncomputable section

private theorem integrated_cap {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hf₀ : ∀ t, 0≤f t) {H : ℝ} (hH : 0≤H) :
    IntervalIntegrable (fun t => min (f t) H) volume 0 1 ∧
    0 ≤ (∫ t in 0..1,max (f t-H) 0) ∧
    (∫ t in 0..1,max (f t-H) 0) ≤ (∫ t in 0..1,f t) ∧
    (∫ t in 0..1,min (f t) H) = (∫ t in 0..1,f t) - ∫ t in 0..1,max (f t-H) 0 := by
  have hfi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf
  have hci : IntervalIntegrable (fun t => min (f t) H) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    apply hfi.mono' (hfi.aestronglyMeasurable.aemeasurable.min aemeasurable_const).aestronglyMeasurable
    exact ae_of_all _ (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hf₀ t) hH)]
      exact min_le_left _ _)
  have he (t : ℝ) : f t - min (f t) H = max (f t-H) 0 := by
    rcases le_total (f t) H with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  have hd := hf.sub hci
  have hd' : IntervalIntegrable (fun t => max (f t-H) 0) volume 0 1 := by
    simpa only [Pi.sub_apply,he] using hd
  have hadd : (∫ t in 0..1,max (f t-H) 0) =
      (∫ t in 0..1,f t)-(∫ t in 0..1,min (f t) H) := by
    simp_rw [← he]
    exact intervalIntegral.integral_sub hf hci
  refine ⟨hci,intervalIntegral.integral_nonneg zero_le_one (fun t _ => le_max_right _ _),?_,by linarith⟩
  apply intervalIntegral.integral_mono_on zero_le_one hd' hf
  intro t _
  exact max_le (sub_le_self _ hH) (hf₀ t)

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

def CapLoss (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (A C : ℝ) : Prop :=
  ∀ H : ℝ, 0<H → ∀ f : ℝ → ℝ, Measurable f → (∀ t,0≤f t) →
    IntervalIntegrable f volume 0 1 → (∫ t in 0..1,f t)≤A →
    success W P f - success W P (fun t => min (f t) H) ≤
      (C/H^4)*(∫ t in 0..1, max (f t-H) 0)

theorem cutoff_optimal (hW : IsBrownianReal W P) {A C : ℝ} (hA : 0<A) (hC : 0≤C)
    (loss : CapLoss W P A C) :
    ∃ (H : ℝ) (g : ℝ → ℝ), A<H ∧ g 0=0 ∧ g 1=0 ∧
      (∀ t, 0≤g t ∧ g t≤H) ∧ IntervalIntegrable g volume 0 1 ∧
      (∫ t in 0..1,g t)=A ∧ success W P g = capValue W P H A ∧
      (∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 → (∀ t∈Icc (0:ℝ) 1,0≤f t) →
        (∫ t in 0..1,f t)≤A → P (belowFunction W f)≤P (belowFunction W g)) := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨R,H,U,hAR,hRH,hH,hp,hU,hb,up,small,rate⟩ := choose_cut_data (C:=C) hW hA hC
  have hAH := hAR.trans_le hRH
  obtain ⟨g,g₀,g₁,gb,gi,ga,gv,best⟩ := capped_optimal hW hA.le hAH.le
  refine ⟨H,g,hAH,g₀,g₁,gb,gi,ga,gv,?_⟩
  intro f hf hf₀ hA'
  let F := Gaussian.barrierHull f
  have Bnonneg : ∀ t,0≤F t := (Gaussian.hull_bounds hf₀).1
  obtain ⟨hFI,hFB⟩ := Gaussian.hull_integral hf hf₀
  have hFarea : (∫ t in 0..1,F t)≤A := hFB.trans hA'
  have hFmeas : Measurable F := (Gaussian.hull_lsc f).measurable
  rw [Gaussian.hull_event_eq hW hf₀]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change success W P F ≤ success W P g
  let p := success W P (fun _ => A)
  let a := fun t => min (F t) H
  let D := ∫ t in 0..1,max (F t-H) 0
  let z := success W P F
  let c := C/H^4
  have hc : 0≤c := div_nonneg hC (by positivity)
  have compare {k : ℝ → ℝ} (hki : IntervalIntegrable k volume 0 1)
      (hkb : ∀ t∈Icc (0:ℝ) 1,0≤k t ∧ k t≤H) (hka : (∫ t in 0..1,k t)≤A) :
      success W P k ≤ success W P g :=
    ENNReal.toReal_mono (measure_ne_top _ _) (best k hki hkb hka)
  have hpg : p ≤ success W P g := compare intervalIntegrable_const
    (fun _ _ => ⟨hA.le,hAH.le⟩) (by simp)
  by_cases hz : p/2≤z
  · obtain ⟨hai,hD,hDF,haInt⟩ := integrated_cap hFI Bnonneg hH.le
    have hDA : D≤A := hDF.trans hFarea
    have hla := loss H hH F hFmeas Bnonneg hFI hFarea
    have hbnd (t : ℝ) : 0≤a t ∧ a t≤H := ⟨le_min (Bnonneg t) hH.le,min_le_right _ _⟩
    have haA : (∫ t in 0..1,a t)≤A := haInt.le.trans ((sub_le_self _ hD).trans hFarea)
    have haU := up a hai haA
    by_cases hD₀ : D=0
    · change z-success W P a≤c*D at hla
      rw [hD₀,mul_zero] at hla
      exact (sub_nonpos.mp hla).trans (compare hai (fun t _ => hbnd t) haA)
    · let θ := D/(R-A+D)
      have hDpos : 0<D := lt_of_le_of_ne hD (Ne.symm hD₀)
      obtain ⟨ht0,ht1,hteq⟩ := constant_budget_weights hAR hD
      have htpos : 0<θ := div_pos hDpos (by linarith)
      let k := fun t => (1-θ)*a t+θ*R
      have hki : IntervalIntegrable k volume 0 1 := (hai.const_mul _).add intervalIntegrable_const
      have hkb (t : ℝ) : 0≤k t ∧ k t≤H := by
        change 0≤(1-θ)*a t+θ*R ∧ (1-θ)*a t+θ*R≤H
        have ht : 0≤1-θ := sub_nonneg.mpr ht1.le
        have hlow := add_nonneg (mul_nonneg ht (hbnd t).1) (mul_nonneg ht0 (hA.trans hAR).le)
        have hhi := add_le_add (mul_le_mul_of_nonneg_left (hbnd t).2 ht)
          (mul_le_mul_of_nonneg_left hRH ht0)
        constructor
        · exact hlow
        · exact hhi.trans_eq (by ring)
      have hka : (∫ t in 0..1,k t)≤A := by
        change (∫ t in 0..1, (1-θ)*a t+θ*R) ≤ A
        rw [intervalIntegral.integral_add (hai.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
        simp only [sub_zero,one_smul]
        have hcut : (∫ t in 0..1,a t)≤ A-D := haInt.le.trans (sub_le_sub_right hFarea D)
        exact (add_le_add (mul_le_mul_of_nonneg_left hcut (sub_nonneg.mpr ht1.le)) (le_refl (θ*R))).trans_eq hteq
      change z - success W P a ≤ c*D at hla
      have hbase : 0 < success W P a := by
        have h1 : c*D≤c*A := mul_le_mul_of_nonneg_left hDA hc
        change c*A≤p/4 at small
        change 0<p at hp
        linarith
      have hmix := real_mix hW htpos ht1 a (fun _ => R) hbase (hU.trans hb)
      have hgrow := restore_after_cap hA hAR hp hD hDA hz haU hU hb hc small rate hla hmix
      exact hgrow.1.trans (compare hki (fun t _ => hkb t) hka)
  · change z ≤ success W P g
    exact ((not_le.mp hz).le.trans (by linarith : p/2≤p)).trans hpg

end
end MO491049.Dyadic
end

-- Source module: CapSweep
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace MO491049.Dyadic
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

theorem capValue_mono (hW : IsBrownianReal W P) {A H K : ℝ} (hA : 0≤A) (hAH : A≤H)
    (hHK : H≤K) : capValue W P H A ≤ capValue W P K A := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨g,_,_,hb,hi,he,hv,_⟩ := capped_optimal hW hA hAH
  obtain ⟨v,_,_,_,_,_,hv',hbest⟩ := capped_optimal hW hA (hAH.trans hHK)
  rw [← hv,← hv']
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (hbest g hi (fun t _ => ⟨(hb t).1,(hb t).2.trans hHK⟩) he.le)

theorem cap_sweep (hW : IsBrownianReal W P) {A H : ℝ} (hA : 0≤A) (g : ℝ → ℝ)
    (hi : IntervalIntegrable g volume 0 1) (hb : ∀ t∈Icc (0:ℝ) 1,0≤g t ∧ g t≤H)
    (he : (∫ t in 0..1,g t)≤A)
    (hbest : ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 →
      (∀ t∈Icc (0:ℝ) 1,0≤f t) → (∫ t in 0..1,f t)≤A →
      P (belowFunction W f)≤P (belowFunction W g)) :
    success W P g = (⨆ k : ℕ, capValue W P (A+k) A) ∧
    Monotone (fun k : ℕ => capValue W P (A+k) A) ∧
    (∀ k : ℕ, H≤A+k → capValue W P (A+k) A=success W P g) ∧
    (∀ᶠ k : ℕ in atTop, capValue W P (A+k) A=success W P g) := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  let V (k : ℕ) := capValue W P (A+k) A
  have hu (k : ℕ) : V k ≤ success W P g := by
    have hAk : A ≤ A+k := le_add_of_nonneg_right (Nat.cast_nonneg _)
    obtain ⟨v,_,_,hvb,hvi,hve,hvv,_⟩ := capped_optimal hW hA hAk
    change capValue W P (A+k) A ≤ _
    rw [← hvv]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hbest v hvi (fun t _ => (hvb t).1) hve.le)
  have heq (k : ℕ) (hK : H≤A+k) : V k = success W P g := by
    have hAk : A ≤ A+k := le_add_of_nonneg_right (Nat.cast_nonneg _)
    obtain ⟨v,_,_,_,_,_,hvv,hvbest⟩ := capped_optimal hW hA hAk
    apply le_antisymm (hu k)
    change _ ≤ capValue W P (A+k) A
    rw [← hvv]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (hvbest g hi (fun t ht => ⟨(hb t ht).1,(hb t ht).2.trans hK⟩) he)
  obtain ⟨m,hm⟩ := exists_nat_ge (H-A)
  have hm' : H≤A+m := by linarith
  refine ⟨?_,?_,heq,(eventually_ge_atTop m).mono (fun k hk => heq k (hm'.trans ?_))⟩
  · change success W P g = ⨆ k, V k
    apply le_antisymm _ (ciSup_le hu)
    exact ((heq m hm').symm.le).trans (le_ciSup ⟨_,forall_mem_range.mpr hu⟩ m)
  · intro k l hkl
    apply capValue_mono hW hA (le_add_of_nonneg_right (Nat.cast_nonneg k))
    exact add_le_add le_rfl (Nat.cast_le.mpr hkl)
  · exact add_le_add le_rfl (Nat.cast_le.mpr hk)

end
end MO491049.Dyadic
end

-- Source module: ZeroArea
section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal unitInterval
noncomputable section
namespace MO491049.Gaussian
open MO491049.Dyadic

/-- Each nonnegative zero-area barrier has exactly the same continuous minorants as zero.
No pointwise Borel assumption on the barrier is required. -/
theorem zero_area_paths {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (ha : ∫ t in 0..1, f t = 0) (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t) :
    pinnedPathsBelow f = pinnedPathsBelow (fun _ => 0) := by
  have hfi : IntegrableOn f (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hf
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] f :=
    (ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono fun t ht => hn t (Ioc_subset_Icc_self ht)
  rw [intervalIntegral.integral_of_le zero_le_one] at ha
  have h0 : f =ᵐ[volume.restrict (Ioc 0 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hfi).1 ha
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h0
  ext p
  constructor
  · intro h
    let g (t : ℝ) := max (p (clip t)) 0
    have hg : Continuous g := (p.continuous.comp clip_cont).max continuous_const
    have he : g =ᵐ[volume.restrict (Icc 0 1)] 0 := by
      filter_upwards [h0,ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht hz
      have hp := h (⟨t,hz⟩:I)
      have hclip : clip t = (⟨t,hz⟩:I) := Set.projIcc_of_mem zero_le_one hz
      change p ⟨t,hz⟩ ≤ f t at hp
      change f t = 0 at ht
      change max (p (clip t)) 0 = 0
      rw [hclip,max_eq_right (hp.trans_eq ht)]
    have hall := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0:ℝ) ≠ 1) he
      hg.continuousOn continuousOn_const
    intro t
    have hmax := hall t.property
    change max (p (clip (t:ℝ))) 0 = 0 at hmax
    rw [show clip (t:ℝ) = t from Set.projIcc_of_mem zero_le_one t.property] at hmax
    exact (le_max_left _ _).trans_eq hmax
  · exact fun h t => (h t).trans (hn t t.property)

theorem zero_area_optimal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (ha : ∫ t in 0..1, f t = 0)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t) :
    P (belowFunction W f) = P (belowFunction W (fun _ => 0)) := by
  rw [← below_law hW,← below_law hW,zero_area_paths hf ha hn]

end MO491049.Gaussian
end
end

-- Source module: BoundedWinner
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace MO491049.Gaussian
open MO491049.Dyadic

/-- No upper bound on competitors is assumed. The winning barrier is bounded,
and its success probability is an increasing supremum of capped finite-level values. -/
theorem bounded_winner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {A : ℝ} (hA : 0 ≤ A) :
    ∃ g : ℝ → ℝ, g 0=0 ∧ g 1=0 ∧ (∀ t, 0≤g t) ∧ IntervalIntegrable g volume 0 1 ∧
      (∫ t in 0..1, g t)=A ∧
      (∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 → (∀ t∈Icc (0:ℝ) 1,0≤f t) →
        (∫ t in 0..1,f t) ≤ A → P (belowFunction W f) ≤ P (belowFunction W g)) ∧
      P.real (belowFunction W g) = ⨆ k : ℕ, capValue W P (A+k) A := by
  have hb : ∃ (H : ℝ) (g : ℝ → ℝ), g 0=0 ∧ g 1=0 ∧ (∀ t,0≤g t ∧ g t≤H) ∧
      IntervalIntegrable g volume 0 1 ∧ (∫ t in 0..1,g t)=A ∧
      ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 → (∀ t∈Icc (0:ℝ) 1,0≤f t) →
        (∫ t in 0..1,f t)≤A → P (belowFunction W f)≤P (belowFunction W g) := by
    rcases hA.eq_or_lt with hZ|hpos
    · subst A
      refine ⟨0,fun _=>0,rfl,rfl,fun _=>⟨le_rfl,le_rfl⟩,intervalIntegrable_const,by simp,?_⟩
      intro f hf hn harea
      have h : 0 ≤ ∫ t in 0..1, f t := intervalIntegral.integral_nonneg zero_le_one hn
      exact (zero_area_optimal hW hf (le_antisymm harea h) hn).le
    · obtain ⟨C,hC,h⟩ := MO491049.Window.true_cap_loss hW
      have hl : CapLoss W P A C := fun H hH f hm _ hi _ => h H hH f hm hi
      obtain ⟨H,g,_,h0,h1,hb,hi,ha,_,hx⟩ := cutoff_optimal hW hpos hC hl
      exact ⟨H,g,h0,h1,hb,hi,ha,hx⟩
  obtain ⟨H,g,h0,h1,hb,hi,ha,hbest⟩ := hb
  exact ⟨g,h0,h1,fun t => (hb t).1,hi,ha,hbest,
    (cap_sweep hW hA g hi (fun t _=>hb t) ha.le hbest).1⟩

end MO491049.Gaussian
end
end

-- Source module: FiniteCells
section
open Set MeasureTheory
open scoped NNReal
noncomputable section
namespace MO491049.Dyadic

def massBox (n : ℕ) (H A : ℝ) : Set (Fin (2^n) → ℝ) :=
  Icc (fun _ => 0) (fun _ => H/(2:ℝ)^n) ∩ {b | (∑ i, b i) ≤ A}

def gridCell (n : ℕ) (i : Fin (2^n)) : Set ℝ := Ioc (node n i) (node n (i+1))

private theorem node_order (n : ℕ) {i j : ℕ} (h : i ≤ j) : node n i ≤ node n j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem node_unit (n : ℕ) {i : ℕ} (h : i ≤ 2^n) : node n i ∈ Icc (0:ℝ) 1 := by
  constructor
  · unfold node; positivity
  · have hh := node_order n h
    simpa [node] using hh

private theorem grid_subset (n : ℕ) (i : Fin (2^n)) : gridCell n i ⊆ Ioc 0 1 :=
  Ioc_subset_Ioc (node_unit n i.isLt.le).1 (node_unit n i.isLt).2

private theorem cell_disjoint (n : ℕ) {i j : Fin (2^n)} (hij : i ≠ j) :
    Disjoint (gridCell n i) (gridCell n j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  by_cases h : i < j
  · exact hy.1.not_ge (hx.2.trans (node_order n (by omega)))
  · exact hx.1.not_ge (hy.2.trans (node_order n (by omega)))

private theorem local_integrable (n : ℕ) (i : Fin (2^n)) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable f volume (node n i) (node n (i+1)) := by
  apply hf.mono_set
  rw [uIcc_of_le zero_le_one]
  exact uIcc_subset_Icc (node_unit n i.isLt.le) (node_unit n i.isLt)

theorem dyadic_sum_integrals (n : ℕ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ∑ i : Fin (2^n), (∫ t in node n i..node n (i+1), f t) = ∫ t in 0..1, f t := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (a:=node n) (n:=2^n) (μ:=volume)
    (f:=f) (fun k hk => local_integrable n ⟨k,hk⟩ hf)
  rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in node n k..node n (k+1), f t)]
  simpa [node] using h

def piecewiseMass (n : ℕ) (b : Fin (2^n) → ℝ) (t : ℝ) :=
  ∑ i, (gridCell n i).indicator (fun _ => (2:ℝ)^n*b i) t

theorem piecewiseMass_cell {n : ℕ} (b : Fin (2^n) → ℝ) {i : Fin (2^n)}
    {t : ℝ} (ht : t ∈ gridCell n i) : piecewiseMass n b t = (2:ℝ)^n*b i := by
  classical
  rw [piecewiseMass,Finset.sum_eq_single i,Set.indicator_of_mem ht]
  · intro j _ hj
    exact Set.indicator_of_notMem (fun h => (Set.disjoint_left.1 (cell_disjoint n hj)) h ht) _
  · simp

theorem piecewiseMass_bounds {n : ℕ} {H A : ℝ} (hH : 0 ≤ H) {b : Fin (2^n) → ℝ}
    (hb : b ∈ massBox n H A) (t : ℝ) : 0 ≤ piecewiseMass n b t ∧ piecewiseMass n b t ≤ H := by
  classical
  by_cases h : ∃ i, t ∈ gridCell n i
  · obtain ⟨i,hi⟩ := h
    rw [piecewiseMass_cell b hi]
    exact ⟨mul_nonneg (by positivity) (hb.1.1 i), by
      have hh := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp (hb.1.2 i)
      simpa [mul_comm] using hh⟩
  · have he : piecewiseMass n b t = 0 := Finset.sum_eq_zero fun i _ =>
      Set.indicator_of_notMem (fun ht => h ⟨i,ht⟩) _
    simpa only [he,le_refl,true_and] using hH

theorem piecewiseMass_integrable (n : ℕ) (b : Fin (2^n) → ℝ) :
    IntervalIntegrable (piecewiseMass n b) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
  apply integrable_finsetSum
  intro i _
  exact (integrable_const _).indicator (measurableSet_Ioc : MeasurableSet (gridCell n i))

theorem piecewiseMass_integral {n : ℕ} (b : Fin (2^n) → ℝ) (i : Fin (2^n)) :
    (∫ t in node n i..node n (i+1), piecewiseMass n b t) = b i := by
  rw [intervalIntegral.integral_of_le (node_order n (Nat.le_succ _))]
  have he : (∫ t in gridCell n i, piecewiseMass n b t) =
      ∫ _t in gridCell n i, (2:ℝ)^n*b i :=
    setIntegral_congr_fun measurableSet_Ioc (fun _ h => piecewiseMass_cell b h)
  change (∫ t in gridCell n i, piecewiseMass n b t) = _
  rw [he,setIntegral_const,gridCell,Real.volume_real_Ioc_of_le (node_order n (Nat.le_succ i.val))]
  simp only [smul_eq_mul,node,Nat.cast_succ]
  field_simp
  ring

theorem thresholds_image (n : ℕ) {H A : ℝ} (hH : 0 ≤ H) :
    (fun x : Lp ℝ 2 unitVolume => fun i => profileThreshold n i x) ''
      Budget.domain unitVolume H A = massBox n H A := by
  ext b
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hi,hlo,hhi,hA⟩ := profile_data hx
    have lower (i : Fin (2^n)) : 0 ≤ profileThreshold n i x := by
      rw [profileThreshold_eq,intervalIntegral.integral_of_le (node_order n (Nat.le_succ _))]
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc,
        ae_restrict_of_ae (s:=gridCell n i) hlo] with t ht hp
      exact hp (Ioc_subset_Icc_self (grid_subset n i ht))
    have upper (i : Fin (2^n)) : profileThreshold n i x ≤ H/(2:ℝ)^n := by
      have hineq : (∫ t in node n i..node n (i+1), x t) ≤ ∫ _t in node n i..node n (i+1), H := by
        apply intervalIntegral.integral_mono_ae_restrict (node_order n (Nat.le_succ _))
          (local_integrable n i hi) intervalIntegrable_const
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc,
          ae_restrict_of_ae (s:=Icc (node n i) (node n (i+1))) hhi] with t ht hp
        exact hp ⟨(node_unit n i.isLt.le).1.trans ht.1,ht.2.trans (node_unit n i.isLt).2⟩
      rw [profileThreshold_eq]
      apply hineq.trans_eq
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul,node,Nat.cast_succ]
      ring
    refine ⟨⟨lower,upper⟩,?_⟩
    simp_rw [profileThreshold_eq]
    exact (dyadic_sum_integrals n hi).le.trans hA
  · intro hb
    have hi := piecewiseMass_integrable n b
    have hA : (∫ t in 0..1, piecewiseMass n b t) ≤ A := by
      rw [← dyadic_sum_integrals n hi]
      simp only [piecewiseMass_integral]
      exact hb.2
    obtain ⟨x,hx,he⟩ := profile_of_capped hi (fun t _ => piecewiseMass_bounds hH hb t) hA
    refine ⟨x,hx,funext fun i => ?_⟩
    change profileThreshold n i x = b i
    rw [profileThreshold_eq,intervalIntegral.integral_of_le (node_order n (Nat.le_succ _))]
    have he' : (fun t => x t) =ᵐ[(volume : Measure ℝ).restrict (gridCell n i)] piecewiseMass n b :=
      ae_restrict_of_ae_restrict_of_subset (grid_subset n i) he
    have hh := piecewiseMass_integral b i
    rw [intervalIntegral.integral_of_le (node_order n (Nat.le_succ i.val))] at hh
    exact (integral_congr_ae he').trans hh

end MO491049.Dyadic
end
end

-- Source module: FiniteBox
section
open Set MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal
noncomputable section
namespace MO491049.Dyadic

variable {Ω : Type*} [MeasurableSpace Ω]

def cellVector (n : ℕ) (p : C(I,ℝ)) : Fin (2^n) → ℝ :=
  fun i => cellL (node n i) (node n (i+1)) p

theorem cellVector_cont (n : ℕ) : Continuous (cellVector n) :=
  continuous_pi (fun _ => (cellL _ _).continuous)

/-- The centered Gaussian law of the vector of unnormalized bridge cell integrals. -/
def cellVectorLaw (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (n : ℕ) :=
  (P.map (bridgePaths W)).map (cellVector n)

theorem cellVectorLaw_gaussian {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBrownianReal W P) (n : ℕ) : IsGaussian (cellVectorLaw W P n) := by
  let D : C(I,ℝ) →L[ℝ] (Fin (2^n) → ℝ) := ContinuousLinearMap.pi (fun i =>
    cellL (node n i) (node n (i+1)))
  let : IsGaussian (P.map (bridgePaths W)) := (bridge_paths_gaussian hW).isGaussian_map
  exact inferInstanceAs (IsGaussian ((P.map (bridgePaths W)).map D))

def boxCDF (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (n : ℕ) (b : Fin (2^n) → ℝ) : ℝ :=
  (cellVectorLaw W P n).real (Iic b)

def boxMaximum (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (n : ℕ) (H A : ℝ) : ℝ :=
  sSup (boxCDF W P n '' massBox n H A)

theorem boxCDF_eq (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (n : ℕ) (b : Fin (2^n) → ℝ) :
    boxCDF W P n b = (P.map (bridgePaths W)).real
      (MO491049.Finite.lowerSet (fun i p => cellVector n p i) b) := by
  unfold boxCDF cellVectorLaw Measure.real
  rw [Measure.map_apply (cellVector_cont n).measurable measurableSet_Iic]
  rfl

theorem relaxValue_eq_boxCDF (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (n : ℕ)
    (x : Lp ℝ 2 unitVolume) :
    relaxValue W P n x = boxCDF W P n (fun i => profileThreshold n i x) := by
  rw [boxCDF_eq,relaxValue,profileLevel_eq]
  rfl

theorem boxCDF_trajectory {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianReal W P)
    (n : ℕ) (b : Fin (2^n) → ℝ) :
    boxCDF W P n b = P.real {ω | ∀ i : Fin (2^n),
      (∫ t in node n i..node n (i+1), bridge W t.toNNReal ω) ≤ b i} := by
  rw [boxCDF_eq]
  unfold Measure.real
  have hm : MeasurableSet (MO491049.Finite.lowerSet (fun i p => cellVector n p i) b) :=
    MO491049.Finite.lowerSet_measurable (fun i => (cellL _ _).continuous.measurable) b
  rw [Measure.map_apply_of_aemeasurable (bridge_paths_gaussian hW).aemeasurable hm]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [bridge_rep hW] with ω hω
  have he (i : Fin (2^n)) : cellVector n (bridgePaths W ω) i =
      ∫ t in node n i..node n (i+1),bridge W t.toNNReal ω := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hle : node n i ≤ node n (i+1) := div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_succ (i:ℕ)) (by positivity)
    rw [uIcc_of_le hle] at ht
    have hnodes : node n (i+1) ≤ 1 := by
      rw [node,div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast i.isLt
    have ht' : t ∈ Icc (0:ℝ) 1 :=
      ⟨(show 0 ≤ node n i from by unfold node; positivity).trans ht.1,ht.2.trans hnodes⟩
    have heq : clip t = (⟨t,ht'⟩ : I) := Set.projIcc_of_mem zero_le_one ht'
    change bridgePaths W ω (clip t) = bridge W t.toNNReal ω
    rw [hω,heq]
    exact congrArg (fun s => bridge W s ω) (Real.toNNReal_of_nonneg ht'.1).symm
  apply propext
  change (∀ i, cellVector n (bridgePaths W ω) i ≤ b i) ↔ _
  simp_rw [he]
  rfl

theorem finite_box_attains {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianReal W P)
    (n : ℕ) {H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A) :
    ∃ b ∈ massBox n H A, boxCDF W P n b = boxMaximum W P n H A ∧
      ∀ c ∈ massBox n H A, boxCDF W P n c ≤ boxCDF W P n b := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure (P.map (bridgePaths W)) :=
    Measure.isProbabilityMeasure_map (bridge_paths_gaussian hW).aemeasurable
  obtain ⟨b,hb,hm⟩ := MO491049.Finite.box_attains (P.map (bridgePaths W))
    (Y:=fun (i : Fin (2^n)) (p : C(I,ℝ)) => cellVector n p i)
    (fun i => (cellL _ _).continuous.measurable) (H:=H/(2:ℝ)^n) (by positivity) hA
  have hi (c) (hc : c ∈ massBox n H A) : boxCDF W P n c ≤ boxCDF W P n b := by
    rw [boxCDF_eq,boxCDF_eq]
    exact hm hc
  have hmax : IsGreatest (boxCDF W P n '' massBox n H A) (boxCDF W P n b) :=
    ⟨⟨b,hb,rfl⟩,by rintro _ ⟨c,hc,rfl⟩; exact hi c hc⟩
  exact ⟨b,hb,hmax.csSup_eq.symm,hi⟩

theorem capValue_finite_boxes (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {H A : ℝ} (hH : 0 ≤ H) :
    capValue W P H A = ⨅ n, boxMaximum W P n H A := by
  unfold capValue boxMaximum iInf
  congr 2
  funext n
  congr 1
  rw [← thresholds_image n hH,Set.image_image]
  exact Set.image_congr (fun x _ => relaxValue_eq_boxCDF W P n x)

end MO491049.Dyadic
end
end

-- Source module: Entry
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval
noncomputable section

namespace MO491049.Result

private theorem value_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {A : ℝ} (hA : 0 ≤ A) :
    OMA.S_mo_491049.optimalValue W P A = ⨆ k : ℕ, Dyadic.capValue W P (A+k) A := by
  unfold OMA.S_mo_491049.optimalValue
  apply iSup_congr
  intro k
  rw [Dyadic.capValue_finite_boxes W P (show 0 ≤ A+k by positivity)]
  apply iInf_congr
  intro n
  unfold Dyadic.boxMaximum
  have he : OMA.S_mo_491049.cellProbability W P n = Dyadic.boxCDF W P n := by
    funext b
    exact (Dyadic.boxCDF_trajectory hW n b).symm
  rw [he]
  rfl

end MO491049.Result

theorem OMA.solution : type_of% @OMA.S_mo_491049.main := by
  intro Ω _ P W hW A hA
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨g,h0,h1,hb,hi,ha,hbest,hv⟩ := MO491049.Gaussian.bounded_winner hW hA
  have hg : OMA.S_mo_491049.admissible A g := ⟨h0,h1,fun t _ => hb t,hi,ha⟩
  have hwin : OMA.S_mo_491049.maximizes W P A g := fun f hf =>
    hbest f hf.2.2.2.1 hf.2.2.1 hf.2.2.2.2.le
  have he : P.real (OMA.S_mo_491049.below W g) = OMA.S_mo_491049.optimalValue W P A :=
    hv.trans (MO491049.Result.value_eq hW hA).symm
  refine ⟨⟨g,hg,hwin,he⟩,?_⟩
  intro f hf
  rw [← he,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change OMA.S_mo_491049.maximizes W P A f ↔
    ∀ n (t : Fin (n+1) → I), P (OMA.S_mo_491049.below W g) ≤
      P {ω | ∀ j, MO491049.Dyadic.bridge W (MO491049.Dyadic.bridgeTime (t j)) ω ≤ f (t j)}
  rw [← MO491049.Gaussian.bridge_threshold_iff hW f]
  exact ⟨fun h => h g hg,fun h y hy => (hwin y hy).trans h⟩
end
end

-- Source module: FiniteProjection
section
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section
namespace MO491049.Dyadic

def cellBasis (n : ℕ) (i : Fin (2^n)) : Lp ℝ 2 unitVolume :=
  indicatorConstLp 2 (measurableSet_Ioc : MeasurableSet (gridCell n i))
    (measure_ne_top unitVolume _) (1:ℝ)

def massLift (n : ℕ) (b : Fin (2^n) → ℝ) : Lp ℝ 2 unitVolume :=
  ∑ i, ((2:ℝ)^n*b i) • cellBasis n i

theorem massLift_ae (n : ℕ) (b : Fin (2^n) → ℝ) :
    (massLift n b : ℝ → ℝ) =ᵐ[unitVolume] piecewiseMass n b := by
  classical
  have hb (i : Fin (2^n)) :
      (fun t => (((2:ℝ)^n*b i) • cellBasis n i) t) =ᵐ[unitVolume]
        (gridCell n i).indicator (fun _ => (2:ℝ)^n*b i) := by
    have hcoe : (cellBasis n i : ℝ → ℝ) =ᵐ[unitVolume]
        (gridCell n i).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    filter_upwards [hcoe,Lp.coeFn_smul ((2:ℝ)^n*b i) (cellBasis n i)] with t ht hs
    rw [hs]
    change (2:ℝ)^n*b i * cellBasis n i t = _
    rw [ht]
    by_cases h : t ∈ gridCell n i <;> simp [h]
  filter_upwards [ae_all_iff.2 hb,Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => ((2:ℝ)^n*b i) • cellBasis n i)] with t hb' he
  exact he.trans (Finset.sum_congr rfl fun i _ => hb' i)

theorem massLift_threshold (n : ℕ) (b : Fin (2^n) → ℝ) (i : Fin (2^n)) :
    profileThreshold n i (massLift n b) = b i := by
  have hle : node n i ≤ node n (i+1) := div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.le_succ (i:ℕ)) (by positivity)
  have hR : node n (i+1) ≤ 1 := by
    rw [node,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast i.isLt
  have hS : gridCell n i ⊆ Ioc 0 1 := Ioc_subset_Ioc (by unfold node; positivity) hR
  have hh := piecewiseMass_integral b i
  rw [intervalIntegral.integral_of_le hle] at hh
  rw [profileThreshold_eq,intervalIntegral.integral_of_le hle]
  have he : (massLift n b : ℝ → ℝ) =ᵐ[volume.restrict (gridCell n i)] piecewiseMass n b :=
    ae_restrict_of_ae_restrict_of_subset hS (massLift_ae n b)
  exact (integral_congr_ae he).trans hh

theorem massLift_mem {n : ℕ} {H A : ℝ} (hH : 0 ≤ H)
    {b : Fin (2^n) → ℝ} (hb : b ∈ massBox n H A) : massLift n b ∈ Budget.domain unitVolume H A := by
  have hi := piecewiseMass_integrable n b
  have hA : (∫ t in 0..1, piecewiseMass n b t) ≤ A := by
    rw [← dyadic_sum_integrals n hi]
    simp only [piecewiseMass_integral]
    exact hb.2
  obtain ⟨x,hx,he⟩ := profile_of_capped hi (fun t _ => piecewiseMass_bounds hH hb t) hA
  rwa [Lp.ext ((massLift_ae n b).trans he.symm)]

theorem massLift_inner (n : ℕ) (b : Fin (2^n) → ℝ) (x : Lp ℝ 2 unitVolume) :
    inner ℝ (massLift n b) x = ∑ i, (2:ℝ)^n*b i * profileThreshold n i x := by
  rw [massLift,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  exact real_inner_smul_left (cellBasis n i) x _

theorem massLift_norm_sq (n : ℕ) (b : Fin (2^n) → ℝ) :
    ‖massLift n b‖^2 = (2:ℝ)^n*∑ i, b i^2 := by
  rw [← real_inner_self_eq_norm_sq,massLift_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [massLift_threshold]
  ring

/-- The step function is the unique least-norm representative of each threshold vector. -/
theorem massLift_pythagoras (n : ℕ) (b : Fin (2^n) → ℝ) (x : Lp ℝ 2 unitVolume)
    (hx : ∀ i, profileThreshold n i x = b i) :
    ‖x-massLift n b‖^2 + ((2:ℝ)^n*∑ i, b i^2) = ‖x‖^2 := by
  have hi : inner ℝ (massLift n b) (x-massLift n b) = 0 := by
    rw [massLift_inner]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_sub,hx,massLift_threshold,sub_self,mul_zero]
  have h := norm_add_sq_real (massLift n b) (x-massLift n b)
  rw [add_sub_cancel,massLift_norm_sq,hi] at h
  linarith

end MO491049.Dyadic
end
end

-- Source module: FiniteCanonical
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace MO491049.Dyadic

variable {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private theorem relax_lift (n : ℕ) (b : Fin (2^n) → ℝ) :
    relaxValue W P n (massLift n b) = boxCDF W P n b := by
  rw [relaxValue_eq_boxCDF]
  congr 1
  funext i
  exact massLift_threshold n b i

/-- Each approximating threshold vector is a finite least-squares minimizer over a Gaussian
superlevel set. Its piecewise-constant realization converges strongly to an optimal L² profile. -/
theorem finite_canonical_profile (hW : IsBrownianReal W P) {H A : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A) :
    ∃ (b : (n : ℕ) → Fin (2^n) → ℝ) (x : Lp ℝ 2 unitVolume),
      Tendsto (fun n => massLift n (b n)) atTop (𝓝 x) ∧ x ∈ Budget.domain unitVolume H A ∧
      P.real (belowFunction W (lowerRep H x)) = capValue W P H A ∧
      ∀ n, b n ∈ massBox n H A ∧ capValue W P H A ≤ boxCDF W P n (b n) ∧
        ∀ c ∈ massBox n H A, capValue W P H A ≤ boxCDF W P n c →
          (∑ i, b n i^2 ≤ ∑ i, c i^2) ∧
          ((∑ i, b n i^2) = (∑ i, c i^2) → c = b n) := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  let D := Budget.domain unitVolume H A
  let F := relaxValue W P
  let U (n : ℕ) := boxMaximum W P n H A
  have nonneg (n) (x) (_ : x ∈ D) : 0 ≤ F n x := measureReal_nonneg
  have anti {n m : ℕ} (hnm : n ≤ m) (x) (hx : x ∈ D) : F m x ≤ F n x :=
    measureReal_mono (cellLevel_antitone (profile_data hx).1 hnm)
  have tobox (n : ℕ) (x : Lp ℝ 2 unitVolume) (hx : x ∈ D) :
      (fun i => profileThreshold n i x) ∈ massBox n H A :=
    thresholds_image n hH ▸ ⟨x,hx,rfl⟩
  have bounds (n) (x) (hx : x ∈ D) : F n x ≤ U n := by
    obtain ⟨b,hb,he,hm⟩ := finite_box_attains hW n hH hA
    exact (relaxValue_eq_boxCDF W P n x).le.trans ((hm _ (tobox n x hx)).trans_eq he)
  have attained (n) : ∃ x ∈ D, F n x = U n := by
    obtain ⟨b,hb,he,_⟩ := finite_box_attains hW n hH hA
    exact ⟨massLift n b,massLift_mem hH hb,(relax_lift n b).trans he⟩
  obtain ⟨p,x,hp,hx,hxe,_,_,hmin⟩ := MO491049.canonical_limit
    (D:=D) (F:=F) (U:=U) nonneg (fun hn x hx => anti hn x hx) bounds attained
    (fun n r => MO491049.Gaussian.level_closed hW n H A r)
    (fun n r => MO491049.Gaussian.level_convex hW n H A r)
    (fun x hx => Budget.domain_bound unitVolume hx)
  let b (n : ℕ) (i : Fin (2^n)) := profileThreshold n i (p n)
  have hb (n) : b n ∈ massBox n H A := tobox n _ (hmin n).1
  have hfloor : capValue W P H A = ⨅ n, U n := capValue_finite_boxes W P hH
  have hF (n) : F n (p n) = boxCDF W P n (b n) := relaxValue_eq_boxCDF W P n _
  have hP (n) : massLift n (b n) = p n := by
    have hfit : (⨅ n, U n) ≤ F n (massLift n (b n)) :=
      (hmin n).2.1.trans_eq ((hF n).trans (relax_lift n (b n)).symm)
    have h:= (hmin n).2.2 (massLift n (b n)) (massLift_mem hH (hb n)) hfit
    have hm := massLift_pythagoras n (b n) (p n) (fun _ => rfl)
    rw [← massLift_norm_sq] at hm
    rw [norm_sub_rev] at hm
    have hz : ‖massLift n (b n)-p n‖ = 0 := by nlinarith [norm_nonneg (massLift n (b n)-p n)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hz)
  have hv : (⨅ n, F n x) = P.real (belowFunction W (lowerRep H x)) := by
    have hlim := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp (profile_limit hW hH hx)
    have hanti : Antitone (fun n => F n x) := fun _ _ h => anti h x hx
    have hbdd : BddBelow (range fun n => F n x) := ⟨0,forall_mem_range.2 (fun n => nonneg n x hx)⟩
    exact tendsto_nhds_unique (tendsto_atTop_ciInf hanti hbdd) hlim
  refine ⟨b,x,?_,hx,hv.symm.trans (hxe.trans hfloor.symm),?_⟩
  · simpa only [hP] using hp
  · intro n
    refine ⟨hb n,hfloor.le.trans ((hmin n).2.1.trans_eq (hF n)),?_⟩
    intro c hc hfc
    have hbc := (hmin n).2.2 (massLift n c) (massLift_mem hH hc)
      (hfloor.symm.le.trans (hfc.trans_eq (relax_lift n c).symm))
    rw [← hP n,massLift_norm_sq,massLift_norm_sq] at hbc
    have hscaled : (2:ℝ)^n*(∑ i, b n i^2) ≤ (2:ℝ)^n*(∑ i, c i^2) := by
      linarith [sq_nonneg ‖massLift n c-massLift n (b n)‖]
    refine ⟨le_of_mul_le_mul_left hscaled (by positivity),?_⟩
    intro he
    rw [he,sub_self] at hbc
    have hz : ‖massLift n c-massLift n (b n)‖ = 0 := by
      nlinarith [norm_nonneg (massLift n c-massLift n (b n))]
    have hl := sub_eq_zero.1 (norm_eq_zero.1 hz)
    funext i
    exact (massLift_threshold n c i).symm.trans
      ((congrArg (profileThreshold n i) hl).trans (massLift_threshold n (b n) i))

end MO491049.Dyadic
end
end

-- Source module: FiniteBarrier
section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace MO491049.Dyadic

theorem canonical_filled_barrier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {A H : ℝ} (hA : 0 ≤ A) (hAH : A ≤ H) {x : Lp ℝ 2 unitVolume}
    (hx : x ∈ Budget.domain unitVolume H A)
    (hv : P.real (belowFunction W (lowerRep H x)) = capValue W P H A) :
    let q := filled H A (lowerRep H x)
    q 0 = 0 ∧ q 1 = 0 ∧ (∀ t, 0 ≤ q t ∧ q t ≤ H) ∧
      IntervalIntegrable q volume 0 1 ∧ (∫ t in 0..1, q t) = A ∧
      P.real (belowFunction W q) = capValue W P H A := by
  let : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  let e := lowerRep H (fun t => x t)
  have hH := hA.trans hAH
  have hi : IntervalIntegrable e volume 0 1 := lowerRep_integrable hH _
  have hb := lowerRep_bounds hH (fun t => x t)
  obtain ⟨hxI,hx0,_,hxA⟩ := profile_data hx
  have harea : (∫ t in 0..1,e t) ≤ A := (lowerRep_area_le hxI hH hx0).trans hxA
  obtain ⟨h0,h1,hb',_,hi',ha'⟩ := filled_properties e hi hb harea hAH
  refine ⟨h0,h1,hb',hi',ha',le_antisymm ?_ ?_⟩
  · obtain ⟨g,_,_,_,_,_,hval,hu⟩ := capped_optimal hW hA hAH
    have h := hu (filled H A e) hi' (fun t _ => hb' t) ha'.le
    exact (ENNReal.toReal_mono (measure_ne_top _ _) h).trans_eq hval
  · exact hv.symm.le.trans (ENNReal.toReal_mono (measure_ne_top _ _) (filled_event_le hW hi hb harea hAH))

end MO491049.Dyadic
end
end

import OMAStatements.S_mo_476756

/-!
# A finite count for Garreta's singular matrices

Proof by Skywardeyes with OpenAI Codex. The subspace estimate below follows by
deleting evaluation sites. The manuscript also gives an interpolation proof,
credits the Chung–Yao, Kopparty–Kumar–Sha and Datta–Johnsen constructions, and
derives the sharp first-order asymptotic by a separate argument.
-/

open Polynomial OMA.S_mo_476756
open scoped Classical
noncomputable section

namespace MO476756

@[simp] theorem eval_node_eq_zero {K : Type*} [Field K] (S : Finset K) (x : K) :
    (node S).eval x = 0 ↔ x ∈ S := by
  classical
  simp [node, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem node_monic {K : Type*} [Field K] (S : Finset K) : (node S).Monic := by
  classical
  exact monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem node_natDegree {K : Type*} [Field K] (S : Finset K) : (node S).natDegree = S.card := by
  classical
  simp [node, Polynomial.natDegree_prod_of_monic, Polynomial.monic_X_sub_C]

end MO476756

namespace MO476756

variable {K : Type*} [Field K] [DecidableEq K]

/-- Supports of size `t` realized by evaluations of nonzero elements of `V`. -/
private noncomputable def supports (H : Finset K) (t : ℕ) (V : Submodule K K[X]) :
    Finset (Finset K) :=
  (H.powersetCard t).filter fun S =>
    ∃ P ∈ V, P ≠ 0 ∧ ∀ a ∈ H, P.eval a ≠ 0 ↔ a ∈ S

omit [DecidableEq K] in
private theorem mem_supports {H S : Finset K} {t : ℕ} {V : Submodule K K[X]} :
    S ∈ supports H t V ↔ S ⊆ H ∧ S.card = t ∧
      ∃ P ∈ V, P ≠ 0 ∧ ∀ a ∈ H, P.eval a ≠ 0 ↔ a ∈ S := by
  simp [supports, Finset.mem_powersetCard, and_assoc]

private theorem without_site {a : K} {H S : Finset K} {t : ℕ} {V : Submodule K K[X]}
    (hm : S ∈ supports (insert a H) t V) (ha : a ∉ S) :
    S ∈ supports H t (V ⊓ LinearMap.ker (leval a)) := by
  obtain ⟨hS, hc, p, hp, hp0, hs⟩ := mem_supports.mp hm
  apply mem_supports.mpr
  refine ⟨?_, hc, p, ⟨hp, ?_⟩, hp0, fun x hx => hs x (Finset.mem_insert_of_mem hx)⟩
  · intro x hx
    exact (Finset.mem_insert.mp (hS hx)).resolve_left (fun e => ha (e ▸ hx))
  · change p.eval a = 0
    by_contra hn
    exact ha ((hs a (Finset.mem_insert_self ..)).mp hn)

private theorem with_site {a : K} {H S : Finset K} {t : ℕ} {V : Submodule K K[X]}
    (ha : a ∉ H) (hm : S ∈ supports (insert a H) (t+1) V) (haS : a ∈ S) :
    S.erase a ∈ supports H t V := by
  obtain ⟨hS, hc, p, hp, hp0, hs⟩ := mem_supports.mp hm
  apply mem_supports.mpr
  refine ⟨?_, by rw [Finset.card_erase_of_mem haS, hc]; omega, p, hp, hp0, ?_⟩
  · intro x hx
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
    exact (Finset.mem_insert.mp (hS hmem)).resolve_left hne
  · intro x hx
    have hne : x ≠ a := fun e => ha (e ▸ hx)
    simpa [Finset.mem_erase, hne] using hs x (Finset.mem_insert_of_mem hx)

/-- Deleting an evaluation site either lowers the support size, or puts the
witness in the kernel of that evaluation. The resulting recurrence is Pascal's. -/
private theorem supports_bound (H : Finset K) (t k : ℕ) (V : Submodule K K[X])
    [FiniteDimensional K V] (hd : Module.finrank K V ≤ k+1) :
    (supports H t V).card ≤ (t+k).choose k := by
  induction H using Finset.induction generalizing t k V with
  | empty =>
    calc
      (supports ∅ t V).card ≤ ((∅ : Finset K).powersetCard t).card := Finset.card_filter_le ..
      _ ≤ 1 := by cases t <;> simp
      _ ≤ (t+k).choose k := Nat.choose_pos (by omega)
  | @insert a H ha ih =>
    cases t with
    | zero =>
      calc
        (supports (insert a H) 0 V).card ≤ ((insert a H).powersetCard 0).card :=
          Finset.card_filter_le ..
        _ ≤ (0+k).choose k := by simp
    | succ t =>
      let W := V ⊓ LinearMap.ker (leval a)
      let : FiniteDimensional K W := Submodule.finiteDimensional_of_le (show W ≤ V from inf_le_left)
      let F := supports (insert a H) (t+1) V
      by_cases he : V ≤ LinearMap.ker (leval a)
      · have hsub : F ⊆ supports H (t+1) V := by
          intro S hS
          have hnot : a ∉ S := by
            obtain ⟨_, _, P, hp, _, hz⟩ := mem_supports.mp hS
            exact fun has => ((hz a (Finset.mem_insert_self ..)).mpr has) (he hp)
          simpa [inf_eq_left.mpr he] using without_site hS hnot
        exact (Finset.card_le_card hsub).trans (ih (t+1) k V hd)
      · have hW : W < V := lt_of_le_of_ne inf_le_left (fun h => he (h ▸ inf_le_right))
        have hdim := Submodule.finrank_lt_finrank_of_lt hW
        let F₁ := F.filter fun S => a ∈ S
        let F₀ := F.filter fun S => a ∉ S
        have hplus : F₁.card ≤ (supports H t V).card := by
          apply Finset.card_le_card_of_injOn (fun S => S.erase a)
          · intro S hS
            obtain ⟨hF, hmem⟩ := Finset.mem_filter.mp hS
            exact with_site ha hF hmem
          · intro S hS T hT hST
            have hS' := (Finset.mem_filter.mp hS).2
            have hT' := (Finset.mem_filter.mp hT).2
            simpa only [Finset.insert_erase hS', Finset.insert_erase hT']
              using congrArg (insert a) hST
        have hminus : F₀ ⊆ supports H (t+1) W := by
          intro S hS
          exact without_site (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2
        have hsplit : F₁.card + F₀.card = F.card := Finset.card_filter_add_card_filter_not ..
        have hp := hplus.trans (ih t k V hd)
        change F.card ≤ _
        rw [← hsplit]
        cases k with
        | zero =>
          have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          have hnil : F₀ = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro S hS
            obtain ⟨_, _, P, hpW, hp0, _⟩ := mem_supports.mp (hminus hS)
            exact hp0 (by simpa [hbot] using hpW)
          simpa [hnil] using hp
        | succ k =>
          have hm := (Finset.card_le_card hminus).trans (ih (t+1) k W (by omega))
          calc
            F₁.card + F₀.card ≤ (t+(k+1)).choose (k+1) + (t+1+k).choose k :=
              Nat.add_le_add hp hm
            _ = (t+1+(k+1)).choose (k+1) := by
              simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
                using (Nat.choose_succ_succ (t+k+1) k).symm

/-- A subspace of dimension at most `k+1` contains at most this many monic
polynomials with precisely `n` distinct roots drawn from `H`. -/
theorem section_bound (H : Finset K) (n k : ℕ) (_hn : n ≤ H.card)
    (V : Submodule K K[X]) [FiniteDimensional K V] (hd : Module.finrank K V ≤ k+1) :
    ((H.powersetCard n).filter (fun S => node S ∈ V)).card ≤ (H.card-n+k).choose k := by
  apply le_trans _ (supports_bound H (H.card-n) k V hd)
  apply Finset.card_le_card_of_injOn (fun S => H \ S)
  · intro S hS
    obtain ⟨hm, hV⟩ := Finset.mem_filter.mp hS
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hm
    apply mem_supports.mpr
    refine ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hsub, hc],
      node S, hV, (node_monic S).ne_zero, ?_⟩
    intro a ha
    simp [ha, eval_node_eq_zero]
  · intro S hS T hT he
    have hs := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    have ht := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
    simpa only [Finset.sdiff_sdiff_eq_self hs, Finset.sdiff_sdiff_eq_self ht] using
      congrArg (fun U => H \ U) he

end MO476756

namespace MO476756

variable (K : Type*) {V I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (v : I → V)

/-- Singular ordered tuples with no repetitions. -/
def SingularTuples (j : ℕ) :=
  {t : Fin j ↪ I // ¬ LinearIndependent K (fun a => v (t a))}

private abbrev Independent (j : ℕ) :=
  {t : Fin j → I // LinearIndependent K (v ∘ t)}

private def extend {j : ℕ} :
    (Σ t : Independent K v j, {i : I // v i ∉ Submodule.span K (Set.range (v ∘ t.val))}) →
      Independent K v (j+1)
  | ⟨t,i⟩ => ⟨Fin.cons i.val t.val, by
      have he : v ∘ Fin.cons i.val t.val = Fin.cons (v i.val) (v ∘ t.val) := by
        funext a
        refine Fin.cases ?_ (fun b => ?_) a <;> simp
      rw [he]
      exact t.prop.finCons i.prop⟩

private theorem extend_injective (j : ℕ) : Function.Injective (extend K v (j := j)) := by
  rintro ⟨⟨t,ht⟩,⟨i,hi⟩⟩ ⟨⟨s,hs⟩,⟨a,ha⟩⟩ h
  have he : (Fin.cons i t : Fin (j+1) → I) = Fin.cons a s := congrArg Subtype.val h
  have ets : t = s := by simpa using congrArg Fin.tail he
  have eia : i = a := by simpa using congrFun he 0
  subst s
  subst a
  rfl

private def forgetEmbedding (j : ℕ) :
    {t : Fin j ↪ I // LinearIndependent K (fun a => v (t a))} ≃ Independent K v j where
  toFun t := ⟨t.val,t.prop⟩
  invFun t := ⟨⟨t.val,fun _ _ h => t.prop.injective (congrArg v h)⟩,t.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem independent_one (h0 : ∀ i, v i ≠ 0) :
    Nat.card I = Nat.card (Independent K v 1) := by
  apply Nat.card_congr
  exact {
    toFun := fun i => ⟨fun _ => i,linearIndependent_unique_iff.mpr (h0 i)⟩
    invFun := fun t => t.val 0
    left_inv := fun _ => rfl
    right_inv := fun t => Subtype.ext (funext fun _ => congrArg t.val (Subsingleton.elim _ _))
  }

variable [Finite I]

private theorem independent_step (j u : ℕ)
    (h : ∀ t : Fin j → I, LinearIndependent K (v ∘ t) →
      Nat.card {i : I // v i ∈ Submodule.span K (Set.range (v ∘ t))} ≤ u) :
    Nat.card (Independent K v j) * (Nat.card I - u) ≤ Nat.card (Independent K v (j+1)) := by
  classical
  let := Fintype.ofFinite I
  have hc := Nat.card_le_card_of_injective _ (extend_injective K v j)
  rw [Nat.card_sigma] at hc
  apply le_trans ?_ hc
  calc
    _ = ∑ _t : Independent K v j, (Nat.card I-u) := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t _
      have ht := h t.val t.prop
      simpa [Nat.card_eq_fintype_card,Fintype.card_subtype_compl] using
        (Nat.sub_le_sub_left ht (Nat.card I))

/-- Once an independent tuple of size k+1 spans at most b k indexed vectors,
count extensions outside that span and subtract the resulting bases. -/
theorem singular_count_le (n : ℕ) (b : ℕ → ℕ) (h0 : ∀ i, v i ≠ 0)
    (hb : ∀ k < n, ∀ t : Fin (k+1) → I, LinearIndependent K (v ∘ t) →
      Nat.card {i : I // v i ∈ Submodule.span K (Set.range (v ∘ t))} ≤ b k) :
    Nat.card (SingularTuples K v (n+1)) ≤ (Nat.card I).descFactorial (n+1) -
      Nat.card I * ∏ k ∈ Finset.range n, (Nat.card I - b k) := by
  classical
  let := Fintype.ofFinite I
  have lower : ∀ j ≤ n, Nat.card I * ∏ k ∈ Finset.range j, (Nat.card I - b k) ≤
      Nat.card (Independent K v (j+1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [Finset.prod_range_zero,mul_one] using (independent_one K v h0).le
    | succ j ih =>
      intro hj
      rw [Finset.prod_range_succ,← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans
        (independent_step K v (j+1) _ (hb j (by omega)))
  have count : Nat.card (SingularTuples K v (n+1)) =
      (Nat.card I).descFactorial (n+1) - Nat.card (Independent K v (n+1)) := by
    rw [← Nat.card_congr (forgetEmbedding K v (n+1))]
    simp [SingularTuples,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  exact count.trans_le (Nat.sub_le_sub_left (lower n le_rfl) _)

end MO476756

namespace MO476756

/-- Explicit upper bound on singular ordered tuples of distinct n-element subsets. -/
theorem ordered_singular_bound {K : Type*} [Field K] [DecidableEq K]
    (H : Finset K) (n : ℕ) (hn : n ≤ H.card) :
    Nat.card (SingularTuples K (fun S : ↥(H.powersetCard n) => node S.val) (n+1)) ≤
      (H.card.choose n).descFactorial (n+1) -
        H.card.choose n * ∏ k ∈ Finset.range n, (H.card.choose n - (H.card-n+k).choose k) := by
  classical
  let A := H.powersetCard n
  let v : A → K[X] := fun i => node i.val
  have hA : Nat.card ↥A = H.card.choose n := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact Finset.card_powersetCard n H
  have count := singular_count_le K v n (fun k => (H.card-n+k).choose k)
    (fun i => (node_monic i.val).ne_zero)
  rw [hA] at count
  apply count
  intro k _ t ht
  let W := Submodule.span K (Set.range (v ∘ t))
  have : FiniteDimensional K W := Module.Finite.span_of_finite K (Set.finite_range _)
  have rank : Module.finrank K W = k+1 := by simpa [W] using finrank_span_eq_card ht
  have e : {i : ↥A // v i ∈ W} ≃ ↥(A.filter (fun S => node S ∈ W)) := {
    toFun i := ⟨i.val.val, Finset.mem_filter.mpr ⟨i.val.prop,i.prop⟩⟩
    invFun S := ⟨⟨S.val, (Finset.mem_filter.mp S.prop).1⟩,(Finset.mem_filter.mp S.prop).2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  change Nat.card {i : ↥A // v i ∈ W} ≤ _
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact section_bound H n k hn W rank.le

end MO476756

namespace MO476756

variable {K : Type*} [Field K]

private def reverseNeg (n : ℕ) : (Fin (n+1) → K) ≃ₗ[K] (Fin (n+1) → K) where
  toFun f i := -f i.rev
  invFun f i := -f i.rev
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
  map_add' f g := by ext i; simp [add_comm]
  map_smul' x f := by ext i; simp

private theorem node_lt (S : Finset K) {n : ℕ} (hs : S.card ≤ n) :
    node S ∈ degreeLT K (n+1) := by
  apply mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt (node_monic S).ne_zero).mp ?_)
  rw [node_natDegree]; omega

theorem coefficient_det_zero_iff {n : ℕ} (S : Fin (n+1) → Finset K)
    (hs : ∀ j, (S j).card = n) :
    (sourceMatrix S).det = 0 ↔ ¬ LinearIndependent K (fun j => node (S j)) := by
  classical
  let P : Fin (n+1) → degreeLT K (n+1) := fun j => ⟨node (S j), node_lt _ (hs j).le⟩
  let e := (degreeLTEquiv K (n+1)).trans (reverseNeg (K := K) n)
  have hcol : (sourceMatrix S).col = e ∘ P := by
    ext j i
    change (-1 : K) ^ (i.val+1) * (S j).val.esymm i.val = -((node (S j)).coeff i.rev.val)
    rw [node, Finset.prod_eq_multiset_prod, Multiset.prod_X_sub_C_coeff]
    · have h1 : (S j).val.card - i.rev.val = i.val := by
        change (S j).card - _ = _
        rw [hs j]; simp [Fin.rev]; omega
      rw [h1,pow_succ]; ring
    · change i.rev.val ≤ (S j).card
      rw [hs j]; omega
  have hi : LinearIndependent K (sourceMatrix S).col ↔
      LinearIndependent K (fun j => node (S j)) := by
    rw [hcol]
    exact (e.toLinearMap.linearIndependent_iff (v := P) (LinearMap.ker_eq_bot.mpr e.injective)).trans
      (((degreeLT K (n+1)).subtype).linearIndependent_iff (by simp) (v := P)).symm
  rw [← hi, Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  simp

end MO476756

namespace MO476756
variable {K : Type*} [Field K] [DecidableEq K]

/-- Polynomials of degree at most r+k that vanish on every root of the r-set R. -/
def rootSection (R : Finset K) (k : ℕ) : Submodule K K[X] :=
  (degreeLT K (k+1)).map (LinearMap.mulLeft K (node R))

instance (R : Finset K) (k : ℕ) : Module.Finite K (rootSection R k) := by
  unfold rootSection
  infer_instance

omit [DecidableEq K] in
theorem rootSection_dim (R : Finset K) (k : ℕ) :
    Module.finrank K (rootSection R k) = k+1 := by
  let f := LinearMap.mulLeft K (node R)
  have inj : Function.Injective f := by
    intro a b h
    exact mul_left_cancel₀ (node_monic R).ne_zero h
  calc
    _ = Module.finrank K (degreeLT K (k+1)) := ((degreeLT K (k+1)).equivMapOfInjective f inj).finrank_eq.symm
    _ = k+1 := by simpa using Module.finrank_eq_card_basis (degreeLT.basis K (k+1))

theorem rootSection_size (H R : Finset K) (n k : ℕ) (hR : R ⊆ H)
    (hs : R.card + k = n) :
    ((H.powersetCard n).filter (fun S => node S ∈ rootSection R k)).card =
      (H.card - R.card).choose k := by
  classical
  have hfilter : (H.powersetCard n).filter (fun S => node S ∈ rootSection R k) =
      (H.powersetCard n).filter (R ⊆ ·) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine and_congr_right fun ⟨_,hS⟩ => ⟨?_, ?_⟩
    · rintro ⟨p,_,hp⟩ a ha
      apply (eval_node_eq_zero S a).mp
      change node R * p = node S at hp
      rw [← hp, eval_mul, (eval_node_eq_zero R a).mpr ha,zero_mul]
    · intro hsub
      refine ⟨node (S \ R), ?_, ?_⟩
      · apply mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt (node_monic _).ne_zero).mp ?_)
        rw [node_natDegree,Finset.card_sdiff_of_subset hsub,hS]; omega
      · change node R * node (S \ R) = node S
        rw [mul_comm]
        exact Finset.prod_sdiff hsub
  rw [hfilter, Finset.card_filter_powersetCard_subset R H n hR (by omega),
      show n - R.card = k by omega]

end MO476756

open MO476756

theorem OMA.solution : type_of% @OMA.S_mo_476756.main := by
  intro K _ _ H n hn
  classical
  refine ⟨?_, fun k V _ hd => section_bound H n k hn V hd, ?_⟩
  · let A := H.powersetCard n
    let e : {t : Fin (n+1) ↪ ↥A // (sourceMatrix (fun j => (t j).val)).det = 0} ≃
        SingularTuples K (fun S : ↥A => node S.val) (n+1) :=
      Equiv.subtypeEquivRight (fun t => coefficient_det_zero_iff _ (fun j =>
        (Finset.mem_powersetCard.mp (t j).property).2))
    exact (Nat.card_congr e).le.trans (ordered_singular_bound H n hn)
  · intro R k hR hs
    exact ⟨rootSection R k, inferInstance, rootSection_dim R k, rootSection_size H R n k hR hs⟩

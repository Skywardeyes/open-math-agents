import OMAStatements.S_mo_478609
import Mathlib

/-!
# Convergence of rounded graph distances

Source: Mathematical-Semi_N00b, MathOverflow question 478609
https://mathoverflow.net/questions/478609

The statement is @marcusbuffett’s original contribution in upstream PR #152817.
Proof and additional formalization by @Skywardeyes with assistance from OpenAI Codex.
-/

-- GHBridge
section
open GromovHausdorff Filter Topology Set

namespace MO478609

theorem gh_approx {V X : Type*} [MetricSpace V] [CompactSpace V] [Nonempty V]
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    (i : V → X) {δ ε : ℝ} (hc : ∀ x, ∃ v, dist x (i v) ≤ δ)
    (hd : ∀ v w, dist (i v) (i w) ≤ dist v w ∧
      dist v w ≤ dist (i v) (i w) + ε) :
    ghDist V X ≤ δ + ε / 2 := by
  have h := ghDist_le_of_approx_subsets (s := (univ : Set V)) (fun v => i v)
    (ε₁ := 0) (ε₂ := ε) (ε₃ := δ)
    (fun v => ⟨v, mem_univ _, by simp⟩)
    (fun x => by
      obtain ⟨v,hv⟩ := hc x
      exact ⟨⟨v,mem_univ _⟩,hv⟩)
    (fun v w => by
      change |dist v.val w.val - dist (i v.val) (i w.val)| ≤ ε
      obtain ⟨hl,hu⟩ := hd v w
      rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith)
  linarith

theorem gh_nonneg (V X : Type*) [MetricSpace V] [CompactSpace V] [Nonempty V]
    [MetricSpace X] [CompactSpace X] [Nonempty X] : 0 ≤ ghDist V X := by
  obtain ⟨_,_,_,_,he⟩ := ghDist_eq_hausdorffDist V X
  rw [he]
  exact Metric.hausdorffDist_nonneg

theorem gh_converges {I : Type*} {l : Filter I}
    {V : I → Type*} [∀ n, MetricSpace (V n)] [∀ n, CompactSpace (V n)] [∀ n, Nonempty (V n)]
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (i : ∀ n, V n → X) {δ ε : I → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (hε : Tendsto ε l (𝓝 0))
    (hc : ∀ᶠ n in l, ∀ x, ∃ v, dist x (i n v) ≤ δ n)
    (hd : ∀ᶠ n in l, ∀ v w, dist (i n v) (i n w) ≤ dist v w ∧
      dist v w ≤ dist (i n v) (i n w) + ε n) :
    Tendsto (fun n => ghDist (V n) X) l (𝓝 0) := by
  have ht := hδ.add (hε.div_const 2)
  simp only [zero_div, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun n => gh_nonneg (V n) X) ?_
  filter_upwards [hc,hd] with n hc' hd'
  exact gh_approx (i n) hc' hd'

end MO478609
end

-- GHScale
section
open GromovHausdorff Filter Topology Set
namespace MO478609

theorem gh_scale {I : Type*} {l : Filter I}
    {V : I → Type*} [∀ n, MetricSpace (V n)] [∀ n, CompactSpace (V n)] [∀ n, Nonempty (V n)]
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (i : ∀ n, V n → X) {δ : I → ℝ} {k : I → ℕ}
    (hδ : Tendsto δ l (𝓝 0)) (hk : Tendsto k l atTop)
    (hc : ∀ᶠ n in l, ∀ x, ∃ v, dist x (i n v) ≤ δ n)
    (hd : ∀ᶠ n in l, ∀ v w, dist (i n v) (i n w) ≤ dist v w ∧
      dist v w ≤ dist (i n v) (i n w) +
        (2 * Metric.diam (Set.univ : Set X) / ((k n : ℝ)-2) + δ n)) :
    Tendsto (fun n => ghDist (V n) X) l (𝓝 0) := by
  apply gh_converges i hδ _ hc hd
  have h : Tendsto (fun n => (k n : ℝ) - 2) l atTop :=
    tendsto_atTop.2 fun r => by
      have hn : Tendsto (fun n => (k n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hk
      filter_upwards [hn.eventually (eventually_ge_atTop (r+2))] with n hr
      linarith
  simpa only [zero_add] using
    ((tendsto_const_nhds (x := 2 * Metric.diam (Set.univ : Set X))).div_atTop h).add hδ

end MO478609
end

-- GHRate
section
open Metric Set
namespace MO478609

theorem pair_error {V X : Type*} [MetricSpace V] [MetricSpace X] [CompactSpace X]
    (i : V → X) {δ : ℝ} {k : ℕ} (hk : 2 < k) (v w : V)
    (hb : dist (i v) (i w) ≤ dist v w ∧
      dist v w ≤ (k : ℝ) / ((k:ℝ)-2) * dist (i v) (i w) + δ) :
    dist (i v) (i w) ≤ dist v w ∧
      dist v w ≤ dist (i v) (i w) + (2 * diam (univ : Set X) / ((k:ℝ)-2) + δ) := by
  have hk' : (2:ℝ) < k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ)-2 := by linarith
  have hd : dist (i v) (i w) ≤ diam (univ : Set X) :=
    dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  refine ⟨hb.1, hb.2.trans ?_⟩
  field_simp
  linarith

end MO478609
end

-- Walk
section
namespace MO478609
variable {V X : Type*} [MetricSpace X]

def Splits (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ t : ℝ, 0 ≤ t → t ≤ dist x y →
    ∃ z : X, dist x z = t ∧ dist z y = dist x y - t

noncomputable def toll (δ d : ℝ) : ℝ := (⌈d/δ⌉₊ : ℝ)*δ

inductive Travel (i : V → X) (δ : ℝ) (k : ℕ) : V → V → ℝ → Prop
  | refl (x : V) : Travel i δ k x x 0
  | step {x y z : V} {c : ℝ} (p : Travel i δ k x y c)
      (he : dist (i y) (i z) ≤ (k:ℝ)*δ) :
      Travel i δ k x z (c + toll δ (dist (i y) (i z)))

noncomputable def graphDist (i : V → X) (δ : ℝ) (k : ℕ) (x y : V) : ℝ :=
  sInf {c | Travel i δ k x y c}

end MO478609
end

-- PathCost
section
namespace MO478609
variable {V X : Type*} [MetricSpace X] {i : V → X} {δ : ℝ} {k : ℕ}

theorem Travel.append {x y z : V} {a b : ℝ} (p : Travel i δ k x y a)
    (q : Travel i δ k y z b) : Travel i δ k x z (a+b) := by
  induction q with
  | refl => simpa using p
  | step _ he ih => rw [← add_assoc]; exact ih.step he

theorem Travel.single {x y : V} (he : dist (i x) (i y) ≤ (k:ℝ)*δ) :
    Travel i δ k x y (toll δ (dist (i x) (i y))) := by
  simpa only [zero_add] using (Travel.refl x : Travel i δ k x x 0).step he

theorem Travel.reverse {x y : V} {a : ℝ} (p : Travel i δ k x y a) : Travel i δ k y x a := by
  induction p with
  | refl => exact .refl _
  | step _ he ih =>
    rw [add_comm,dist_comm]
    exact (Travel.single ((dist_comm _ _).le.trans he)).append ih

theorem toll_lower (hd : 0<δ) (d : ℝ) : d ≤ toll δ d :=
  (div_le_iff₀ hd).mp (Nat.le_ceil _)

theorem toll_upper (hd : 0<δ) {d : ℝ} (hp : 0≤d) : toll δ d ≤ d+δ := by
  have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hp hd.le)).le hd.le
  rwa [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at h

theorem Travel.lower (hd : 0<δ) {x y : V} {a : ℝ} (p : Travel i δ k x y a) :
    dist (i x) (i y) ≤ a := by
  induction p with
  | refl => exact (dist_self _).le
  | step _ _ ih => exact (dist_triangle _ _ _).trans (add_le_add ih (toll_lower hd _))

theorem Travel.multiple {x y : V} {a : ℝ} (p : Travel i δ k x y a) :
    ∃ n : ℕ, a = (n:ℝ)*δ := by
  induction p with
  | refl => exact ⟨0,by simp⟩
  | @step y z _ _ _ ih =>
    obtain ⟨n,rfl⟩ := ih
    exact ⟨n+⌈dist (i y) (i z)/δ⌉₊,by simp [toll,add_mul]⟩

theorem Travel.graph_le (hd : 0<δ) {x y : V} {a : ℝ} (p : Travel i δ k x y a) :
    graphDist i δ k x y ≤ a :=
  csInf_le ⟨dist (i x) (i y),fun _ q => Travel.lower hd q⟩ p

theorem shortest (hd : 0<δ) {x y : V} (hp : ∃ a, Travel i δ k x y a) :
    Travel i δ k x y (graphDist i δ k x y) := by
  classical
  have hn : ∃ n : ℕ, Travel i δ k x y ((n:ℝ)*δ) := by
    obtain ⟨a,p⟩ := hp
    obtain ⟨n,rfl⟩ := p.multiple
    exact ⟨n,p⟩
  have p := Nat.find_spec hn
  suffices graphDist i δ k x y = (Nat.find hn:ℝ)*δ by rwa [this]
  refine le_antisymm (p.graph_le hd) (le_csInf hp ?_)
  intro a q
  obtain ⟨n,rfl⟩ := Travel.multiple q
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.find_min' hn q)) hd.le

end MO478609
end

-- Graph
section
namespace MO478609
variable {V X : Type*} [MetricSpace X]

/-- Advance at least (k−2)δ for each full-price hop. Only the final hop
needs an additive rounding allowance. -/
theorem bounded_path (i : V → X) {δ : ℝ} {k : ℕ}
    (hs : Splits X) (hd : 0<δ) (hk : 2<k) (hc : ∀ x, ∃ v, dist x (i v) ≤ δ)
    (x y : V) :
    ∃ c, Travel i δ k x y c ∧ c ≤ (k:ℝ)/((k:ℝ)-2)*dist (i x) (i y)+δ := by
  have hk' : (2:ℝ)<k := by exact_mod_cast hk
  have hp : 0 < ((k:ℝ)-2)*δ := mul_pos (by linarith) hd
  have hratio : 1 ≤ (k:ℝ)/((k:ℝ)-2) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (dist (i x) (i y) / (((k:ℝ)-2)*δ))
  replace hN := (div_lt_iff₀ hp).mp hN
  induction N generalizing x with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hN
    exact (hN.not_ge dist_nonneg).elim
  | succ N ih =>
    by_cases h : dist (i x) (i y) ≤ (k:ℝ)*δ
    · exact ⟨_,Travel.single h,(toll_upper hd dist_nonneg).trans
        (add_le_add_left (le_mul_of_one_le_left dist_nonneg hratio) _)⟩
    obtain ⟨z,hxz,hzy⟩ := hs (i x) (i y) (((k:ℝ)-1)*δ)
      (mul_nonneg (by linarith) hd.le) (by linarith)
    obtain ⟨v,hv⟩ := hc z
    have hxv : dist (i x) (i v) ≤ (k:ℝ)*δ := by
      linarith [dist_triangle (i x) z (i v)]
    have hvy : dist (i v) (i y) ≤ dist (i x) (i y) - ((k:ℝ)-2)*δ := by
      linarith [dist_triangle_left (i v) (i y) z]
    rw [Nat.cast_succ] at hN
    obtain ⟨c,p,hp'⟩ := ih v (by linarith)
    have hw : toll δ (dist (i x) (i v)) ≤ (k:ℝ)*δ := by
      apply mul_le_mul_of_nonneg_right _ hd.le
      exact Nat.cast_le.mpr (Nat.ceil_le.mpr ((div_le_iff₀ hd).mpr hxv))
    refine ⟨_,(Travel.single hxv).append p,?_⟩
    have hb := mul_le_mul_of_nonneg_left hvy (zero_le_one.trans hratio)
    have he : (k:ℝ)/((k:ℝ)-2)*((k:ℝ)-2) = k := div_mul_cancel₀ _ (by linarith)
    linarith only [hw,hp',hb,congrArg (fun r : ℝ => r*δ) he]

theorem path_exists (i : V → X) {δ : ℝ} {k : ℕ}
    (hs : Splits X) (hd : 0<δ) (hk : 2<k) (hc : ∀ x, ∃ v, dist x (i v) ≤ δ)
    (x y : V) : ∃ c, Travel i δ k x y c := by
  obtain ⟨c,p,_⟩ := bounded_path i hs hd hk hc x y
  exact ⟨c,p⟩

theorem graph_bounds (i : V → X) {δ : ℝ} {k : ℕ}
    (hs : Splits X) (hd : 0<δ) (hk : 2<k) (hc : ∀ x, ∃ v, dist x (i v) ≤ δ)
    (x y : V) :
    dist (i x) (i y) ≤ graphDist i δ k x y ∧
      graphDist i δ k x y ≤ (k:ℝ)/((k:ℝ)-2)*dist (i x) (i y)+δ := by
  obtain ⟨_,p,h⟩ := bounded_path i hs hd hk hc x y
  exact ⟨(shortest hd ⟨_,p⟩).lower hd,(p.graph_le hd).trans h⟩

noncomputable abbrev metricOfPaths (i : V → X) {δ : ℝ} {k : ℕ}
    (hd : 0<δ) (hp : ∀ x y, ∃ c, Travel i δ k x y c) (hi : Function.Injective i) :
    MetricSpace V where
  dist := graphDist i δ k
  dist_self x := le_antisymm ((Travel.refl x).graph_le hd)
    (dist_nonneg.trans ((shortest hd (hp x x)).lower hd))
  dist_comm x y := le_antisymm ((shortest hd (hp y x)).reverse.graph_le hd)
    ((shortest hd (hp x y)).reverse.graph_le hd)
  dist_triangle x y z := ((shortest hd (hp x y)).append (shortest hd (hp y z))).graph_le hd
  eq_of_dist_eq_zero := by
    intro x y h
    exact hi (dist_le_zero.mp (((shortest hd (hp x y)).lower hd).trans_eq h))

noncomputable abbrev graphMetric (i : V → X) {δ : ℝ} {k : ℕ}
    (hs : Splits X) (hd : 0<δ) (hk : 2<k) (hc : ∀ x, ∃ v, dist x (i v) ≤ δ)
    (hi : Function.Injective i) : MetricSpace V :=
  metricOfPaths i hd (path_exists i hs hd hk hc) hi

end MO478609
end

-- GHApplication
section
open Metric GromovHausdorff Filter Topology Set
namespace MO478609

theorem graph_gh {V X : Type*} [MetricSpace V] [CompactSpace V] [Nonempty V]
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    (hs : Splits X) (i : V → X) {δ : ℝ} {k : ℕ}
    (hp : 0 < δ) (hk : 2 < k) (hc : ∀ x, ∃ v, dist x (i v) ≤ δ)
    (he : ∀ v w, dist v w = graphDist i δ k v w) :
    ghDist V X ≤ δ + (2 * diam (univ : Set X) / ((k:ℝ)-2) + δ) / 2 := by
  apply gh_approx i hc
  intro v w
  apply pair_error i hk
  rw [he]
  exact graph_bounds i hs hp hk hc v w

theorem graph_converges {I : Type*} {l : Filter I}
    {V : I → Type*} [∀ n, MetricSpace (V n)] [∀ n, CompactSpace (V n)] [∀ n, Nonempty (V n)]
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (hs : Splits X) (i : ∀ n, V n → X) {δ : I → ℝ} {k : I → ℕ}
    (hδ : Tendsto δ l (𝓝 0)) (hk : Tendsto k l atTop)
    (hp : ∀ᶠ n in l, 0 < δ n)
    (hc : ∀ᶠ n in l, ∀ x, ∃ v, dist x (i n v) ≤ δ n)
    (he : ∀ᶠ n in l, ∀ v w, dist v w = graphDist (i n) (δ n) (k n) v w) :
    Tendsto (fun n => ghDist (V n) X) l (𝓝 0) := by
  apply gh_scale i hδ hk hc
  filter_upwards [hp,hc,he,hk.eventually (eventually_gt_atTop 2)] with n hp' hc' he' hk'
  intro v w
  apply pair_error (i n) hk'
  rw [he']
  exact graph_bounds (i n) hs hp' hk' hc' v w

end MO478609
end

-- Grid
section
open Set
noncomputable section
namespace MO478609

def grid (n : ℕ) : Set (Icc (0:ℝ) 1) :=
  {x | ∃ i : ℕ, i ≤ n ∧ (x:ℝ) = i / (n:ℝ)}

theorem grid_scale {K : ℕ} (hk : 1 ≤ K) {δ : ℝ} (hd : 0 < δ)
    (hsmall : δ < 1 / (2 * (K:ℝ) + 1)) :
    ∃ n : ℕ, 0 < n ∧ δ < 1/(n:ℝ) ∧ 1/(n:ℝ) ≤ (1+1/(2*(K:ℝ))) * δ := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  let s := (1+1/(2*(K:ℝ))) * δ
  have hs : 0 < s := by unfold s; positivity
  let n := ⌈1/s⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn' : (0:ℝ) < n := by positivity
  refine ⟨n,hn,?_,?_⟩
  · rw [lt_div_iff₀ hn']
    have hm : (n:ℝ) < 1/s+1 := Nat.ceil_lt_add_one (by positivity)
    apply lt_trans (mul_lt_mul_of_pos_left hm hd)
    have he : δ*(1/s+1) = 2*(K:ℝ)/(2*K+1)+δ := by
      unfold s
      field_simp
    rw [he]
    have hp : 0 < 2*(K:ℝ)+1 := by positivity
    rw [div_add' _ _ _ hp.ne',div_lt_iff₀ hp]
    nlinarith [(lt_div_iff₀ hp).mp hsmall]
  · change 1/(n:ℝ) ≤ s
    rw [div_le_iff₀ hn',mul_comm]
    exact (div_le_iff₀ hs).mp (Nat.le_ceil (1/s))

theorem grid_gap {n : ℕ} {x y : Icc (0:ℝ) 1} (hx : x ∈ grid n) (hy : y ∈ grid n) :
    ∃ m : ℕ, dist x y = m * (1/(n:ℝ)) := by
  obtain ⟨i,_,hi⟩ := hx
  obtain ⟨j,_,hj⟩ := hy
  rw [Subtype.dist_eq, Real.dist_eq,hi,hj,← sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
  rcases le_total i j with h|h
  · refine ⟨j-i,?_⟩
    rw [Nat.cast_sub h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    ring
  · refine ⟨i-j,?_⟩
    rw [Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    ring

theorem inflated_step {K m : ℕ} (hk : 1 ≤ K) {δ s : ℝ} (hd : 0 < δ)
    (hlo : δ < s) (hhi : s ≤ (1+1/(2*(K:ℝ))) * δ)
    (hstep : m*s ≤ K*δ) :
    (1 + 1/(4*(K:ℝ))) * (m*s) ≤ (⌈m*s/δ⌉₊:ℝ)*δ := by
  by_cases hm : m = 0
  · simp [hm]
  have hm' : (0:ℝ) < m := by positivity
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hmk : (m:ℝ) < K := lt_of_mul_lt_mul_right
    ((mul_lt_mul_of_pos_left hlo hm').trans_le hstep) hd.le
  have hceil : m < ⌈m*s/δ⌉₊ := Nat.lt_ceil.mpr ((lt_div_iff₀ hd).mpr
    (mul_lt_mul_of_pos_left hlo hm'))
  have hc : (m:ℝ)+1 ≤ (⌈m*s/δ⌉₊:ℝ) := by exact_mod_cast hceil
  have hb : (1+1/(4*(K:ℝ))) * (1+1/(2*(K:ℝ))) ≤ 1+1/(K:ℝ) := by
    field_simp
    nlinarith
  calc
    _ ≤ (1+1/(4*(K:ℝ))) * (m*((1+1/(2*(K:ℝ)))*δ)) := by gcongr
    _ = ((1+1/(4*(K:ℝ))) * (1+1/(2*(K:ℝ)))) * m * δ := by ring
    _ ≤ (1+1/(K:ℝ)) * m * δ := by gcongr
    _ = ((m:ℝ)+m/K)*δ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hd.le
      exact le_trans (add_le_add le_rfl ((div_le_one (by positivity)).mpr hmk.le)) hc
theorem grid_finite (n : ℕ) : (grid n).Finite := by
  apply Set.Finite.preimage (f := fun x : Icc (0:ℝ) 1 => (x:ℝ))
    (Subtype.val_injective.injOn) ((finite_Iic n).image (fun i : ℕ => (i:ℝ)/n)) |>.subset
  rintro x ⟨i,hi,hx⟩
  exact ⟨i,hi,hx.symm⟩

theorem grid_cover {n : ℕ} (hn : 0 < n) {δ : ℝ} (hs : 1/(n:ℝ) < 2*δ)
    (x : Icc (0:ℝ) 1) : ∃ y ∈ grid n, dist x y < δ := by
  have hn' : (0:ℝ) < n := by positivity
  let t := (x:ℝ) * n
  have ht : 0 ≤ t := mul_nonneg x.2.1 hn'.le
  have hu : t ≤ (n:ℝ) := by simpa [t] using mul_le_mul_of_nonneg_right x.2.2 hn'.le
  let i := ⌊t⌋₊
  have hi : (i:ℝ) ≤ t := Nat.floor_le ht
  have hj : t < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hi' : i ≤ n := Nat.floor_le_of_le hu
  have hgap := (div_lt_iff₀ hn').mp hs
  obtain ⟨m,hm,hd⟩ : ∃ m : ℕ, m ≤ n ∧ |t-m| < δ*n := by
    by_cases h : t-(i:ℝ) < δ*n
    · exact ⟨i,hi',by rwa [abs_of_nonneg (sub_nonneg.mpr hi)]⟩
    have hin : (i:ℝ) < n := by linarith
    refine ⟨i+1, Nat.succ_le_of_lt (by exact_mod_cast hin), ?_⟩
    rw [Nat.cast_add,Nat.cast_one,abs_lt]
    constructor <;> linarith
  let y : Icc (0:ℝ) 1 := ⟨m/(n:ℝ),by
    exact ⟨by positivity,(div_le_one hn').mpr (by exact_mod_cast hm)⟩⟩
  refine ⟨y,⟨m,hm,rfl⟩,?_⟩
  rw [Subtype.dist_eq,Real.dist_eq]
  change |(x:ℝ) - (m:ℝ)/n| < δ
  rw [sub_div' hn'.ne',abs_div,abs_of_pos hn',div_lt_iff₀ hn']
  exact hd

end MO478609
end
end

-- GridLower
section
open Set
namespace MO478609

theorem interval_obstruction {K : ℕ} (hk : 1 ≤ K) {δ : ℝ} (hd : 0 < δ)
    (hsmall : δ < 1 / (2 * (K:ℝ) + 1)) :
    ∃ S : Set (Icc (0:ℝ) 1), S.Finite ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < dist x y) ∧
      (∀ x, ∃ y ∈ S, dist x y < δ) ∧
      ∃ x y : S, ∀ k ≤ K, ∀ c, Travel (fun z : S => z.val) δ k x y c →
        1+1/(4*(K:ℝ)) ≤ c := by
  obtain ⟨n,hn,hl,hu⟩ := grid_scale hk hd hsmall
  have hn' : (0:ℝ) < n := by positivity
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hs : 1/(n:ℝ) < 2*δ := by
    apply hu.trans_lt
    apply mul_lt_mul_of_pos_right _ hd
    have h : 1/(2*(K:ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  refine ⟨grid n,grid_finite n,?_,grid_cover hn hs,?_⟩
  · intro x hx y hy hne
    obtain ⟨m,he⟩ := grid_gap hx hy
    have hm : m ≠ 0 := by
      intro h
      simp [h,hne] at he
    rw [he]
    exact hl.trans_le (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm))
  · let a : grid n := ⟨⟨0,by simp⟩,0,Nat.zero_le _,by simp⟩
    let b : grid n := ⟨⟨1,by simp⟩,n,le_rfl,(div_self hn'.ne').symm⟩
    let C := 1+1/(4*(K:ℝ))
    have hC : 0 ≤ C := by unfold C; positivity
    refine ⟨a,b,?_⟩
    intro k hK
    have aux {x y : grid n} {c : ℝ} (p : Travel (fun z : grid n => z.val) δ k x y c) :
        C * dist x.val y.val ≤ c := by
      induction p with
      | refl => simp
      | @step y z c _ he ih =>
        have hstep : dist y.val z.val ≤ (K:ℝ)*δ :=
          he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hd.le)
        have ht : C * dist y.val z.val ≤ toll δ (dist y.val z.val) := by
          obtain ⟨m,hm⟩ := grid_gap y.property z.property
          rw [hm] at hstep ⊢
          exact inflated_step hk hd hl hu hstep
        exact (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hC).trans
          (by rw [mul_add]; exact add_le_add ih ht)
    have hab : dist a.val b.val = 1 := by
      rw [Subtype.dist_eq,Real.dist_eq]
      change |(0:ℝ)-1| = 1
      norm_num
    intro c p
    simpa only [hab,mul_one] using aux p
end MO478609
end

-- GHDiameter
section
open GromovHausdorff Metric Set

namespace MO478609

theorem diam_le_twice_gh (V X : Type*) [MetricSpace V] [CompactSpace V] [Nonempty V]
    [MetricSpace X] [CompactSpace X] [Nonempty X] :
    diam (univ : Set V) ≤ diam (univ : Set X) + 2 * ghDist V X := by
  obtain ⟨f,g,hf,hg,he⟩ := ghDist_eq_hausdorffDist V X
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty f)
    (range_nonempty g) (isCompact_range hf.continuous).isBounded
    (isCompact_range hg.continuous).isBounded
  apply diam_le_of_forall_dist_le (add_nonneg diam_nonneg
    (mul_nonneg (by norm_num) (gh_nonneg V X)))
  intro v _ w _
  apply le_of_forall_pos_le_add
  intro ε hε
  have hne : hausdorffDist (range f) (range g) < ghDist V X + ε / 2 := by linarith
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self v) hne hfin
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self w) hne hfin
  have hab : dist a b ≤ diam (univ : Set X) :=
    dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  have hl := dist_triangle (f v) (g a) (f w)
  have hr := dist_triangle (g a) (g b) (f w)
  rw [hf.dist_eq] at hl
  rw [hg.dist_eq, dist_comm (g b) (f w)] at hr
  linarith

theorem interval_diam_le : diam (univ : Set (Set.Icc (0:ℝ) 1)) ≤ 1 := by
  apply diam_le_of_forall_dist_le zero_le_one
  intro x _ y _
  rw [Subtype.dist_eq, Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [x.2.1,y.2.2],by linarith [x.2.2,y.2.1]⟩

end MO478609
end

-- GridGH
section
open Set GromovHausdorff Metric
namespace MO478609

theorem obstruction_gh {K : ℕ} (hk : 1 ≤ K) {δ : ℝ} (hd : 0 < δ)
    (hsmall : δ < 1 / (2 * (K:ℝ) + 1)) :
    ∃ S : Set (Icc (0:ℝ) 1), S.Finite ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < dist x y) ∧
      (∀ x, ∃ y ∈ S, dist x y < δ) ∧ Nonempty S ∧
      ∀ k ≤ K, ∀ (V : Type) [MetricSpace V] [CompactSpace V] [Nonempty V] (f : S → V),
        (∀ x y : S, ∃ c, Travel (fun z : S => z.val) δ k x y c) →
        (∀ x y : S, dist (f x) (f y) = graphDist (fun z : S => z.val) δ k x y) →
        1/(8*(K:ℝ)) ≤ ghDist V (Icc (0:ℝ) 1) := by
  obtain ⟨S,hf,hsep,hcov,x,y,h⟩ := interval_obstruction hk hd hsmall
  refine ⟨S,hf,hsep,hcov,⟨x⟩,?_⟩
  intro k hK V _ _ _ f hpath hdist
  have hl : 1+1/(4*(K:ℝ)) ≤ dist (f x) (f y) := by
    rw [hdist]
    exact le_csInf (hpath x y) (fun c hc => h k hK c hc)
  have hu : dist (f x) (f y) ≤ diam (univ : Set V) :=
    dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  have ht := diam_le_twice_gh V (Icc (0:ℝ) 1)
  rw [show 1/(8*(K:ℝ)) = (1/(4*(K:ℝ)))/2 by ring]
  linarith only [hl,hu,ht,interval_diam_le]
end MO478609
end

-- Length
section
open Set
namespace MO478609

/-- Curves of length arbitrarily close to the endpoint distance.
Only the restriction of the curve to the unit interval matters. -/
def LengthSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ f : ℝ → X,
    ContinuousOn f (Icc 0 1) ∧ f 0 = x ∧ f 1 = y ∧
    eVariationOn f (Icc 0 1) ≤ ENNReal.ofReal (dist x y + ε)

private theorem almost_split {X : Type*} [MetricSpace X] (h : LengthSpace X)
    (x y : X) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ dist x y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z : X, dist x z = t ∧ dist z y ≤ dist x y - t + ε := by
  obtain ⟨f,hf,hx,hy,hv⟩ := h x y ε hε
  have hc : ContinuousOn (fun u => dist x (f u)) (Icc 0 1) := (show Continuous (fun z => dist x z) from continuous_const.dist continuous_id).comp_continuousOn hf
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc zero_le_one hc
    (show t ∈ Icc (dist x (f 0)) (dist x (f 1)) by simpa [hx,hy] using And.intro ht ht')
  change dist x (f u) = t at he
  have h1 := eVariationOn.edist_le f (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
  have h2 := eVariationOn.edist_le f (left_mem_Icc.mpr hu.2) (right_mem_Icc.mpr hu.2)
  have h3 := eVariationOn.Icc_add_Icc f hu.1 hu.2 (mem_univ u)
  simp only [univ_inter] at h3
  have hd := (add_le_add h1 h2).trans (h3.le.trans hv)
  rw [hx,hy,edist_dist,edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hd
  have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ dist x y + ε)).mp hd
  exact ⟨f u,he,by linarith⟩

theorem LengthSpace.splits {X : Type*} [MetricSpace X] [CompactSpace X]
    (h : LengthSpace X) : Splits X := by
  intro x y t ht ht'
  let S := {z | dist x z = t}
  have hc : IsCompact S :=
    (isClosed_eq (continuous_const.dist continuous_id) continuous_const).isCompact
  obtain ⟨w,hw,_⟩ := almost_split h x y t ht ht' 1 one_pos
  have hn : S.Nonempty := ⟨w,hw⟩
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn hn
    (show ContinuousOn (fun v => dist v y) S from (continuous_id.dist continuous_const).continuousOn)
  change dist x z = t at hz
  have hub : dist z y ≤ dist x y - t := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨v,hv,hv'⟩ := almost_split h x y t ht ht' ε hε
    exact (hmin (show v ∈ S from hv)).trans hv'
  exact ⟨z,hz,by linarith [dist_triangle x z y]⟩

end MO478609
end

-- Legacy
section
open Set
namespace MO478609
open OMA.S_mo_478609

private theorem legacy_weight {k N : ℕ} (hk : 2 ≤ k) (hn : 0 < N)
    {d δ : ℝ} (hd : d = 1+1/(4*(k:ℝ))) (hs : δ = d/(2*N))
    {i j : ℕ} (he : gridDist N i j ≤ k*δ) :
    (⌈gridDist N i j / δ⌉₊:ℝ)*δ = d * gridDist N i j := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (0:ℝ) < N := by positivity
  have hd' : 1 < d := by rw [hd]; exact lt_add_of_pos_right _ (by positivity)
  have hp : 0 < δ := by rw [hs]; positivity
  let r := gridDist N i j / δ
  have hr : 0 ≤ r := div_nonneg (by unfold gridDist; positivity) hp.le
  have hu : r ≤ k := (div_le_iff₀ hp).mpr he
  obtain ⟨m,hm⟩ : ∃ m : ℕ, |(i:ℝ)-j| = m := by
    rcases le_total i j with h|h
    · exact ⟨j-i, by rw [Nat.cast_sub h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]⟩
    · exact ⟨i-j, by rw [Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]⟩
  have ht : d*r = ((2*m:ℕ):ℝ) := by
    unfold r gridDist
    rw [hm,hs]
    push_cast
    field_simp
  have h1 : ⌈r⌉₊ ≤ 2*m := Nat.ceil_le.mpr (ht ▸ by nlinarith)
  have h2 : 2*m ≤ ⌈r⌉₊ := by
    have hq : d*r < (⌈r⌉₊:ℝ)+1 := by
      rw [hd,add_mul,one_mul,one_div,inv_mul_eq_div]
      have hh : r/(4*(k:ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith [Nat.le_ceil r]
    rw [ht] at hq
    have : 2*m < ⌈r⌉₊+1 := by exact_mod_cast hq
    omega
  change (⌈r⌉₊:ℝ)*δ = _
  rw [le_antisymm h1 h2, ← ht]
  unfold r
  field_simp

theorem legacy_solution : ∀ (k : ℕ), 2 ≤ k →
    ∃ d : ℝ, 1 < d ∧ ∀ (N : ℕ), 0 < N →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / (N : ℝ) ∧
        (∀ i j : ℕ, i ≤ N → j ≤ N → i ≠ j → δ < gridDist N i j) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, ∃ i : ℕ, i ≤ N ∧ dist x ((i : ℝ) / N) < δ) ∧
        Walk k N δ 0 N d ∧
        ∀ w, Walk k N δ 0 N w → d ≤ w := by
  intro k hk
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  let d := 1+1/(4*(k:ℝ))
  have hd : 1 < d := by unfold d; exact lt_add_of_pos_right _ (by positivity)
  have hu : d < 2 := by
    have h : 1/(4*(k:ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    unfold d
    linarith
  refine ⟨d,hd,?_⟩
  intro N hn
  have hn' : (0:ℝ) < N := by positivity
  let δ := d/(2*N)
  have hp : 0 < δ := by unfold δ; positivity
  have hs : δ < 1/(N:ℝ) := by unfold δ; field_simp; linarith
  have ht : 1/(N:ℝ) < 2*δ := by unfold δ; field_simp; linarith
  refine ⟨δ,hp,hs.le,?_,?_,?_,?_⟩
  · intro i j _ _ hij
    apply hs.trans_le
    apply div_le_div_of_nonneg_right _ hn'.le
    rcases lt_or_gt_of_ne hij with h|h
    · rw [abs_sub_comm,le_abs]
      exact Or.inl (by have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
                       linarith)
    · rw [le_abs]
      exact Or.inl (by have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
                       linarith)
  · intro x hx
    obtain ⟨y,⟨i,hi,he⟩,hb⟩ := grid_cover hn ht ⟨x,hx⟩
    exact ⟨i,hi,by rw [← he]; exact hb⟩
  · have hw (m : ℕ) (hm : m ≤ N) :
        Walk k N δ (N-m) N (d*(m:ℝ)/N) := by
      induction m with
      | zero => simpa using Walk.nil (k := k) (δ := δ) N le_rfl
      | succ m ih =>
        have he : gridDist N (N-(m+1)) (N-m) = 1/(N:ℝ) := by
          unfold gridDist
          rw [Nat.cast_sub hm,Nat.cast_sub (by omega : m ≤ N),Nat.cast_add,Nat.cast_one]
          ring_nf
          simp
        have hc : gridDist N (N-(m+1)) (N-m) ≤ k*δ := by
          rw [he]
          exact ht.le.trans (mul_le_mul_of_nonneg_right hk' hp.le)
        have hw := Walk.step (by omega : N-(m+1) ≤ N) (by omega : N-m ≤ N)
          (by omega) hc (ih (by omega))
        rw [legacy_weight hk hn rfl rfl hc,he] at hw
        convert hw using 1
        push_cast
        ring
    simpa [mul_div_cancel_right₀ _ hn'.ne'] using hw N le_rfl
  · have hl {i j : ℕ} {w : ℝ} (p : Walk k N δ i j w) : d * gridDist N i j ≤ w := by
      induction p with
      | nil => simp [gridDist]
      | @step i j l w _ _ _ hc _ ih =>
        rw [legacy_weight hk hn rfl rfl hc]
        have htri : gridDist N i l ≤ gridDist N i j + gridDist N j l := by
          unfold gridDist
          rw [← add_div]
          exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) hn'.le
        nlinarith
    intro w hw
    simpa [gridDist,abs_of_nonneg hn'.le,div_self hn'.ne'] using hl hw
end MO478609
end

-- Connector
section
open Set
namespace MO478609

/-- The threshold for connectivity alone is already two. A shortest
disconnected pair would have a strictly closer intermediate vertex. -/
theorem connected_two {V X : Type*} [Finite V] [MetricSpace X]
    (i : V → X) {δ : ℝ} {k : ℕ} (hs : Splits X)
    (hd : 0 ≤ δ) (hk : 2 ≤ k)
    (hc : ∀ x, ∃ v, dist x (i v) ≤ δ) (x y : V) :
    ∃ r, Travel i δ k x y r := by
  classical
  let := Fintype.ofFinite V
  by_contra h
  let bad := Finset.univ.filter (fun p : V × V => ¬∃ r, Travel i δ k p.1 p.2 r)
  have hbad : (x,y) ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  obtain ⟨⟨a,b⟩,hab,hmin⟩ := Finset.exists_min_image bad
    (fun p => dist (i p.1) (i p.2)) ⟨_,hbad⟩
  have hno : ¬∃ r, Travel i δ k a b r := (Finset.mem_filter.mp hab).2
  have hfar : 2 * δ < dist (i a) (i b) := by
    by_contra! hle
    exact hno ⟨_,Travel.single (hle.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd))⟩
  have short (u v : V) (hlt : dist (i u) (i v) < dist (i a) (i b)) :
      ∃ r, Travel i δ k u v r := by
    by_contra hn
    exact hlt.not_ge (hmin (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  obtain ⟨m,hm,hm'⟩ := hs (i a) (i b) (dist (i a) (i b)/2) (by positivity) (by linarith)
  obtain ⟨z,hz⟩ := hc m
  obtain ⟨_,ha⟩ := short a z (by linarith [dist_triangle (i a) m (i z)])
  obtain ⟨_,hb⟩ := short z b (by linarith [dist_triangle (i z) m (i b),dist_comm (i z) m])
  exact hno ⟨_,ha.append hb⟩

theorem disconnected_one {δ : ℝ} (hd : 0 < δ) (hsmall : δ < 1/3) :
    ∃ S : Set (Icc (0:ℝ) 1), S.Finite ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < dist x y) ∧
      (∀ x, ∃ y ∈ S, dist x y < δ) ∧
      ∃ x y : S, ¬∃ r, Travel (fun z : S => z.val) δ 1 x y r := by
  obtain ⟨S,hf,hsep,hcov,x,y,hxy⟩ := interval_obstruction (K:=1)
    le_rfl hd (by norm_num; linarith)
  refine ⟨S,hf,hsep,hcov,x,y,?_⟩
  have same {u v : S} {r : ℝ} (p : Travel (fun z : S => z.val) δ 1 u v r) : u = v := by
    induction p with
    | refl => rfl
    | @step b c _ _ he ih =>
      apply ih.trans
      apply Subtype.ext
      by_contra hn
      have hlt := hsep _ b.property _ c.property hn
      exact hlt.not_ge (by simpa using he)
  rintro ⟨_,p⟩
  have h := same p
  subst y
  have he := hxy 1 le_rfl 0 (.refl x)
  norm_num at he

end MO478609
end

-- CombTree
section
open Set
noncomputable section
namespace MO478609.Comb

structure Tree (N : ℕ) (h : ℝ) where
  x : ℝ
  y : ℝ
  hx : x ∈ Icc (0:ℝ) 1
  hy : y ∈ Icc (0:ℝ) h
  tooth : y = 0 ∨ ∃ i : Fin (N+1), x = (i.val : ℝ)/N

variable {N : ℕ} {h : ℝ}

def D (a b : Tree N h) : ℝ :=
  |a.x-b.x| + if a.x=b.x then |a.y-b.y| else a.y+b.y

theorem D_comm (a b : Tree N h) : D a b = D b a := by
  unfold D
  rw [abs_sub_comm a.x,abs_sub_comm a.y,add_comm a.y]
  by_cases h : a.x=b.x
  · simp [h]
  · simp [h,Ne.symm h]

theorem D_triangle (a b c : Tree N h) : D a c ≤ D a b + D b c := by
  unfold D
  have hx := abs_sub_le a.x b.x c.x
  have hy := abs_sub_le a.y b.y c.y
  have ha := a.hy.1
  have hb := b.hy.1
  have hc := c.hy.1
  split_ifs <;> grind

instance : MetricSpace (Tree N h) where
  dist := D
  dist_self a := by simp [D]
  dist_comm := D_comm
  dist_triangle := D_triangle
  eq_of_dist_eq_zero := by
    intro a b he
    change D a b = 0 at he
    unfold D at he
    have hx : a.x=b.x := by
      by_contra hn
      rw [if_neg hn] at he
      linarith [abs_pos.mpr (sub_ne_zero.mpr hn),a.hy.1,b.hy.1]
    rw [if_pos hx,hx,sub_self,abs_zero,zero_add,abs_eq_zero,sub_eq_zero] at he
    cases a
    cases b
    congr

def ground (hh : 0≤h) (x : Icc (0:ℝ) 1) : Tree N h :=
  ⟨x,0,x.property,⟨le_rfl,hh⟩,.inl rfl⟩

def vertical (a : Tree N h) (y : ℝ) (hy : y ∈ Icc 0 h) (hz : y ≠ 0 → a.y ≠ 0) :
    Tree N h :=
  ⟨a.x,y,a.hx,hy,by rcases a.tooth with e|e; exact .inl (by_contra fun h => hz h e); exact .inr e⟩

private theorem split_le (a b : Tree N h) (t : ℝ) (ht : 0≤t) (hd : t≤D a b) :
    ∃ z, D a z ≤ t ∧ D z b ≤ D a b-t := by
  obtain ⟨ay,ah⟩ := a.hy
  obtain ⟨by0,bh⟩ := b.hy
  by_cases he : a.x=b.x
  · simp only [D,he,if_true,sub_self,abs_zero,zero_add] at hd
    by_cases ho : a.y≤b.y
    · rw [abs_of_nonpos (by linarith)] at hd
      refine ⟨vertical b (a.y+t) ⟨by linarith,by linarith⟩
        (by intro hn hz; apply hn; linarith),?_⟩
      simp only [D,vertical,he,if_true,sub_self,abs_zero,zero_add]
      rw [abs_of_nonpos (by linarith : a.y-b.y≤0)]
      exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · rw [abs_of_nonneg (by linarith)] at hd
      refine ⟨vertical a (a.y-t) ⟨by linarith,by linarith⟩
        (by intro hn hz; apply hn; linarith),?_⟩
      simp only [D,vertical,he,if_true,sub_self,abs_zero,zero_add]
      rw [abs_of_nonneg (by linarith : 0≤a.y-b.y)]
      exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  simp only [D,if_neg he] at hd
  by_cases ha : t ≤ a.y
  · refine ⟨vertical a (a.y-t) ⟨by linarith,by linarith⟩
      (by intro hn hz; apply hn; linarith),?_⟩
    simp only [D,vertical,if_true,he,if_false,sub_self,abs_zero,zero_add]
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩
  by_cases hb : a.y+|a.x-b.x| ≤ t
  · refine ⟨vertical b (t-a.y-|a.x-b.x|) ⟨by linarith,by linarith⟩
      (by intro hn hz; apply hn; linarith),?_⟩
    simp only [D,vertical,if_true,he,if_false,sub_self,abs_zero,zero_add]
    exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hmid : ∃ x : Icc (0:ℝ) 1, |a.x-x| ≤ t-a.y ∧ |x.val-b.x| ≤ |a.x-b.x|-(t-a.y) := by
    obtain ⟨ax,ax'⟩ := a.hx
    obtain ⟨bx,bx'⟩ := b.hx
    rcases le_total a.x b.x with hl|hl
    · rw [abs_of_nonpos (by linarith)] at hb ⊢
      exact ⟨⟨a.x+(t-a.y),by constructor <;> linarith⟩,
        abs_le.mpr ⟨by dsimp; linarith,by dsimp; linarith⟩,
        abs_le.mpr ⟨by dsimp; linarith,by dsimp; linarith⟩⟩
    · rw [abs_of_nonneg (by linarith)] at hb ⊢
      exact ⟨⟨a.x-(t-a.y),by constructor <;> linarith⟩,
        abs_le.mpr ⟨by dsimp; linarith,by dsimp; linarith⟩,
        abs_le.mpr ⟨by dsimp; linarith,by dsimp; linarith⟩⟩
  obtain ⟨x,hx,hy⟩ := hmid
  refine ⟨ground (ay.trans ah) x,?_⟩
  simp [D,ground,he,abs_of_nonneg ay,abs_of_nonneg by0]
  constructor <;> linarith

theorem splits : Splits (Tree N h) := by
  intro a b t ht hd
  obtain ⟨z,hz,hz'⟩ := split_le a b t ht hd
  have htri := D_triangle a z b
  exact ⟨z,show D a z=t by linarith,show D z b=D a b-t by linarith⟩

end MO478609.Comb
end
end

-- CombNet
section
open Set
noncomputable section
namespace MO478609.Comb
variable {N : ℕ} {h δ : ℝ}

def rod (i : Fin (N+1)) (y : Icc (0:ℝ) h) : Tree N h :=
  ⟨i.val/(N:ℝ),y,⟨by positivity,by
    by_cases hn : N=0
    · simp [hn]
    · exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩,
    y.property,.inr ⟨i,rfl⟩⟩

theorem compact (hh : 0≤h) : CompactSpace (Tree N h) := by
  have hg : Isometry (ground (N:=N) hh) := Isometry.of_dist_eq fun x y => by
    change D _ _ = dist x.val y.val
    simp [D,ground,Real.dist_eq]
  have hr (i : Fin (N+1)) : Isometry (rod (h:=h) i) := Isometry.of_dist_eq fun x y => by
    change D _ _ = dist x.val y.val
    simp [D,rod,Real.dist_eq]
  have hk := (isCompact_range hg.continuous).union
    (isCompact_iUnion fun i => isCompact_range (hr i).continuous)
  have he : univ ⊆ range (ground (N:=N) hh) ∪ ⋃ i, range (rod (h:=h) i) := by
    rintro ⟨x,y,hx,hy,hy'⟩ _
    rcases hy' with rfl|⟨i,rfl⟩
    · exact .inl ⟨⟨x,hx⟩,rfl⟩
    · exact .inr (mem_iUnion.mpr ⟨i,⟨y,hy⟩,rfl⟩)
  exact ⟨hk.of_isClosed_subset isClosed_univ he⟩

def tip (hh : 0≤h) (i : Fin (N+1)) : Tree N h := rod i ⟨h,hh,le_rfl⟩

theorem tip_cover (hn : 0<N) (hh : 0≤h) (hc : 1/(N:ℝ)+h<δ) (a : Tree N h) :
    ∃ i, dist a (tip hh i) < δ := by
  have hn' : 0 < (N:ℝ) := by positivity
  have hx := a.hx
  have hy := a.hy
  have hi : ⌊a.x*N⌋₊ ≤ N := Nat.floor_le_of_le (by nlinarith [hx.2])
  let i : Fin (N+1) := ⟨_,Nat.lt_succ_of_le hi⟩
  have hi' : a.x-i.val/(N:ℝ) < 1/N := by
    change a.x-(⌊a.x*N⌋₊:ℝ)/N < 1/N
    rw [sub_lt_iff_lt_add,← add_div,lt_div_iff₀ hn']
    linarith [Nat.lt_floor_add_one (a.x*N)]
  have hl : i.val/(N:ℝ) ≤ a.x := (div_le_iff₀ hn').mpr
    (Nat.floor_le (mul_nonneg hx.1 hn'.le))
  have hg : 0 < 1/(N:ℝ) := by positivity
  rcases a.tooth with hz|⟨j,hj⟩
  · refine ⟨i,?_⟩
    change D _ _ < _
    simp only [D,tip,rod,hz,zero_add,zero_sub,abs_neg,abs_of_nonneg hh,
      abs_of_nonneg (sub_nonneg.mpr hl),ite_self]
    linarith
  · refine ⟨j,?_⟩
    change D _ _ < _
    simp only [D,tip,rod,hj,if_true,sub_self,abs_zero,zero_add,abs_of_nonpos (sub_nonpos.mpr hy.2)]
    linarith [hy.1]

theorem tip_dist (hn : 0<N) (hh : 0≤h) {i j : Fin (N+1)} (hne : i≠j) :
    dist (tip hh i) (tip hh j) = |(tip hh i).x-(tip hh j).x| + 2*h := by
  have he : (i.val:ℝ)/N ≠ (j.val:ℝ)/N := by
    intro eq
    exact hne (Fin.ext (by exact_mod_cast (div_left_inj' (by positivity : (N:ℝ)≠0)).mp eq))
  change D _ _ = _
  simp [D,tip,rod,he,two_mul]

end MO478609.Comb
end
end

-- Comb
section
open Set
namespace MO478609.Comb

private theorem paid {N k : ℕ} {h δ : ℝ} (hn : 0<N) (hh : 0≤h)
    (hd : 0<δ) (hk : 2*h < k*δ) {i j : Fin (N+1)} {c : ℝ}
    (p : Travel (tip hh) δ k i j c) :
    (k:ℝ)*δ * |(tip hh i).x-(tip hh j).x| ≤ (k*δ-2*h)*c := by
  induction p with
  | refl => simp
  | @step j l c _ he ih =>
    have hedge : (k:ℝ)*δ * |(tip hh j).x-(tip hh l).x| ≤
        (k*δ-2*h)*toll δ (dist (tip hh j) (tip hh l)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (toll_lower hd _) (sub_nonneg.mpr hk.le))
      by_cases eq : j=l
      · simp [eq]
      rw [tip_dist hn hh eq] at he ⊢
      nlinarith [mul_nonneg hh (sub_nonneg.mpr he)]
    rw [mul_add]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity :
      0 ≤ (k:ℝ)*δ)).trans ((mul_add _ _ _).le.trans (add_le_add ih hedge))

theorem obstruction (N k : ℕ) (h δ : ℝ) (hn : 0<N) (hk : 2<k)
    (hh : 0≤h) (hc : 1/(N:ℝ)+h<δ) (hs : δ<2*h) :
    CompactSpace (Tree N h) ∧ Splits (Tree N h) ∧
    (∀ x : Tree N h, ∃ j, dist x (tip hh j)<δ) ∧
    (∀ i j : Fin (N+1), i≠j → δ < dist (tip hh i) (tip hh j)) ∧
    dist (tip hh (0 : Fin (N+1))) (tip hh (Fin.last N)) = 1+2*h ∧
    (k:ℝ)*δ/(k*δ-2*h) ≤ graphDist (tip hh) δ k 0 (Fin.last N) := by
  have hN : (0:ℝ)<N := by positivity
  have hl : h<δ := by linarith [show 0 < 1/(N:ℝ) by positivity]
  have hd : 0<δ := hh.trans_lt hl
  have hp : 2*h < k*δ := by nlinarith [show (2:ℝ)<k by exact_mod_cast hk]
  have hsep (i j : Fin (N+1)) (hne : i≠j) : δ < dist (tip hh i) (tip hh j) := by
    rw [tip_dist hn hh hne]
    exact hs.trans_le (le_add_of_nonneg_left (abs_nonneg _))
  have hne : (0 : Fin (N+1)) ≠ Fin.last N := by
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  have hw : |(tip hh (0 : Fin (N+1))).x-(tip hh (Fin.last N)).x| = 1 := by
    simp [tip,rod,hN.ne']
  refine ⟨compact hh,splits,tip_cover hn hh hc,hsep,by rw [tip_dist hn hh hne,hw],?_⟩
  have hcov (x : Tree N h) : ∃ i, dist x (tip hh i) ≤ δ :=
    (tip_cover hn hh hc x).imp fun _ he => he.le
  have hb := paid hn hh hd hp (shortest hd
    (path_exists (tip hh) splits hd hk hcov 0 (Fin.last N)))
  rw [hw,mul_one,mul_comm ((k:ℝ)*δ-2*h)] at hb
  exact (div_le_iff₀ (sub_pos.mpr hp)).mpr hb

end MO478609.Comb
end

-- CombSharp
section
open Filter Topology
namespace MO478609.Comb

private theorem small_parameter {f : ℝ → ℝ} {b c : ℝ} (hc : 0<c)
    (hf : ContinuousAt f 0) (hb : b < f 0) :
    ∃ t : ℝ, 0<t ∧ t<c ∧ b < f t := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), b < f t :=
    (hf.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hb)
  exact ((eventually_mem_nhdsWithin).and
    (((gt_mem_nhds hc).filter_mono nhdsWithin_le_nhds).and he)).exists

/-- No smaller universal coefficient works, even with arbitrary fixed
additive O(δ) slack, on finite metric trees sampled by maximal nets. -/
theorem sharp (k : ℕ) (hk : 2<k) (a C ε : ℝ)
    (ha : a < (k:ℝ)/(k-2)) (hε : 0<ε) :
    ∃ (X : Type) (_ : MetricSpace X) (N : ℕ) (i : Fin (N+1) → X) (δ : ℝ),
      CompactSpace X ∧ Splits X ∧ 0<δ ∧ δ<ε ∧
      (∀ x, ∃ j, dist x (i j)<δ) ∧ (∀ u v, u≠v → δ < dist (i u) (i v)) ∧
      a * dist (i 0) (i (Fin.last N)) + C*δ < graphDist i δ k 0 (Fin.last N) := by
  have hk' : (2:ℝ)<k := by exact_mod_cast hk
  obtain ⟨η,hη,hη',h₁⟩ := small_parameter (f:=fun t => (k:ℝ)/(k-2*(1-t)))
    (b:=a) (by norm_num : (0:ℝ)<1/2)
    (continuousAt_const.div (by fun_prop) (by dsimp; linarith)) (by simpa using ha)
  let r := (k:ℝ)/(k-2*(1-η))
  obtain ⟨δ,hd,hδε,h₂⟩ := small_parameter (f:=fun t => r-(a*(1+2*((1-η)*t))+C*t))
    (b:=0) hε (by unfold r; fun_prop) (by simpa [r] using sub_pos.mpr h₁)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(η*δ))
  have hn : 0<N := by
    exact_mod_cast lt_trans (by positivity : (0:ℝ)<1/(η*δ)) hN
  let H := (1-η)*δ
  have hh : 0≤H := mul_nonneg (by linarith) hd.le
  have hc : 1/(N:ℝ)+H<δ := by
    have h₃ := (div_lt_iff₀ (by positivity : 0<η*δ)).mp hN
    have h₄ : 1/(N:ℝ)<η*δ := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    unfold H
    linarith
  obtain ⟨hcomp,hsp,hcov,hsep,hdist,hg⟩ := obstruction N k H δ hn hk hh hc
    (by unfold H; nlinarith)
  refine ⟨Tree N H,inferInstance,N,tip hh,δ,hcomp,hsp,hd,hδε,hcov,hsep,?_⟩
  rw [hdist]
  have he : (k:ℝ)*δ/(k*δ-2*H) = r := by
    unfold H r
    rw [show (k:ℝ)*δ-2*((1-η)*δ)=(k-2*(1-η))*δ by ring]
    exact mul_div_mul_right _ _ hd.ne'
  rw [he] at hg
  exact lt_of_lt_of_le (sub_pos.mp h₂) hg

end MO478609.Comb
end

theorem OMA.solution : type_of% @OMA.S_mo_478609.main := MO478609.legacy_solution

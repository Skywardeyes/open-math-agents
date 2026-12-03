import Mathlib

/-!
# Reconstructing planar convex hull edges from labelled sums of distances

Source: https://mathoverflow.net/questions/235776
Credit: @Skywardeyes

Manfred Weis asks for bounds on surviving edges, further four-point deletion criteria, and
whether quartet length-sum comparisons recover the hull of all sufficiently large point sets.
A comparison uses two subsets of labelled edges, as in the source. Choose one maximizing
triangle and one maximizing matching for each quartet, with ties broken consistently.
We use perimeter for the size of a triangle. A point of the plane is represented by a complex
number. In general position a supporting line through two labels defines a hull edge.
-/

namespace OMA.S_mo_235776

open Set
noncomputable section

inductive Pairing | ab_cd | ac_bd | ad_bc
  deriving DecidableEq

def Pairing.first : Pairing → Fin 4 × Fin 4
  | .ab_cd => (0,1)
  | .ac_bd => (0,2)
  | .ad_bc => (0,3)

def Pairing.second : Pairing → Fin 4 × Fin 4
  | .ab_cd => (2,3)
  | .ac_bd => (1,3)
  | .ad_bc => (1,2)

def Pairing.weight (m : Pairing) (q : Fin 4 → ℂ) : ℝ :=
  dist (q m.first.1) (q m.first.2) + dist (q m.second.1) (q m.second.2)

def Pairing.cut (m : Pairing) (omitted : Fin 4) : Fin 4 × Fin 4 :=
  if omitted = m.first.1 ∨ omitted = m.first.2 then m.first else m.second

def perimeterWithout (q : Fin 4 → ℂ) (i : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, if a ≠ i ∧ b ≠ i ∧ a < b then dist (q a) (q b) else 0

def sameEdge {V : Type*} (a b c d : V) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

structure Rule {n : ℕ} (q : Fin n → ℂ) where
  pairing : (Fin 4 ↪ Fin n) → Pairing
  omitted : (Fin 4 ↪ Fin n) → Fin 4
  maximal : ∀ (f : Fin 4 ↪ Fin n) (k : Pairing), k.weight (q ∘ f) ≤ (pairing f).weight (q ∘ f)
  largest : ∀ (f : Fin 4 ↪ Fin n) (i : Fin 4),
    perimeterWithout (q ∘ f) i ≤ perimeterWithout (q ∘ f) (omitted f)
  consistent : ∀ f g : Fin 4 ↪ Fin n, Set.range f = Set.range g →
    let u := (pairing f).cut (omitted f)
    let v := (pairing g).cut (omitted g)
    sameEdge (f u.1) (f u.2) (g v.1) (g v.2)

def Rule.graph {n : ℕ} {q : Fin n → ℂ} (r : Rule q) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ∀ f : Fin 4 ↪ Fin n,
    let v := (r.pairing f).cut (r.omitted f)
    ¬sameEdge a b (f v.1) (f v.2)
  symm := ⟨by
    intro a b hab
    refine ⟨hab.1.symm, fun f h => hab.2 f ?_⟩
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inr ⟨h₂,h₁⟩
    · exact Or.inl ⟨h₂,h₁⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact G.edgeFinset.card

def generalPosition {n : ℕ} (q : Fin n → ℂ) : Prop :=
  ∀ a b c, a < b → b < c → ¬Collinear ℝ ({q a,q b,q c} : Set ℂ)

def supportingEdge {n : ℕ} (q : Fin n → ℂ) (a b : Fin n) : Prop :=
  ∃ L : ℂ →ₗ[ℝ] ℝ, L (q a) = L (q b) ∧ ∀ i, i ≠ a → i ≠ b → L (q a) < L (q i)

def certified (q : Fin 4 → ℂ) : Prop :=
  ∀ i, ∀ j ∈ Finset.univ.erase i,
    (∑ k ∈ Finset.univ.erase i, dist (q j) (q k)) <
    ∑ k ∈ Finset.univ.erase i, dist (q i) (q k)

def rhombus : Fin 4 → ℂ := ![2,-2,Complex.I,-Complex.I]

abbrev LabelledEdge (n : ℕ) := {e : Fin n × Fin n // e.2 < e.1}

def subsetLength {n : ℕ} (q : Fin n → ℂ) (S : Finset (LabelledEdge n)) : ℝ :=
  ∑ e ∈ S, dist (q e.val.1) (q e.val.2)

def supportAxis {n : ℕ} (q : Fin n → ℂ) : Prop :=
  (∀ i, 0 ≤ (q i).im) ∨ (∀ i, (q i).im ≤ 0)

/-- The original deletion rule gives an edge bound and removes at least one of each pair of
properly crossing edges. The displayed certificate makes both maximum-matching edges safe
to delete. The last conclusion compares every subset sum of the whole labelled graph and
changes whether the horizontal line through the same two specified vertices supports it. -/
theorem main :
    (∀ (n : ℕ) (q : Fin n → ℂ) (r : Rule q),
      edgeCount r.graph ≤ n^2 / 3 ∧
      ∀ (f : Fin 4 ↪ Fin n) (z : ℂ), Sbtw ℝ (q (f 0)) z (q (f 1)) →
        Sbtw ℝ (q (f 2)) z (q (f 3)) →
        ¬Collinear ℝ ({q (f 0), q (f 1), q (f 2)} : Set ℂ) →
        ¬(r.graph.Adj (f 0) (f 1) ∧ r.graph.Adj (f 2) (f 3))) ∧
    (∀ (n : ℕ) (q : Fin n → ℂ) (f : Fin 4 ↪ Fin n),
      certified (q ∘ f) →
      (∀ m : Pairing, ¬Collinear ℝ
        ({q (f m.first.1),q (f m.first.2),q (f m.second.1)} : Set ℂ)) →
      ∀ m : Pairing, (∀ k : Pairing, k.weight (q ∘ f) ≤ m.weight (q ∘ f)) →
        ¬supportingEdge q (f m.first.1) (f m.first.2) ∧
        ¬supportingEdge q (f m.second.1) (f m.second.2)) ∧
    (certified rhombus ∧
      (∀ m : Pairing, m ≠ .ab_cd → m.weight rhombus < Pairing.ab_cd.weight rhombus) ∧
      dist (rhombus 2) (rhombus 3) < dist (rhombus 0) (rhombus 2)) ∧
    (∀ m : ℕ, ∃ q r : Fin (m+4) → ℂ, Function.Injective q ∧ Function.Injective r ∧
      generalPosition q ∧ generalPosition r ∧
      (q ⟨0,by omega⟩ = -1 ∧ r ⟨0,by omega⟩ = -1) ∧
      (q ⟨1,by omega⟩ = 1 ∧ r ⟨1,by omega⟩ = 1) ∧
      supportAxis q ∧ ¬supportAxis r ∧
      supportingEdge q ⟨0,by omega⟩ ⟨1,by omega⟩ ∧
      ¬supportingEdge r ⟨0,by omega⟩ ⟨1,by omega⟩ ∧
      ∀ S T : Finset (LabelledEdge (m+4)), subsetLength q S ≤ subsetLength q T ↔
        subsetLength r S ≤ subsetLength r T) := by
  sorry

end
end OMA.S_mo_235776

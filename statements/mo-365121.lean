import Mathlib

/-!
# Two proposed Jacobi-style identities with the activity printed on MathOverflow

Source: Dan Fretwell, https://mathoverflow.net/questions/365121 (2020).
Formalization: @Skywardeyes with OpenAI Codex.

The source asks whether either of two three-variable identities is valid and whether
their normalizing sums have products. This target tests both complete proposed
identities coefficient by coefficient. The later Balázs–Fretwell–Jay theorem uses
a different activity, subtracting the number of missing background particles.

For the literal plus sign, q-degree is physical energy, t-degree counts changes
of occupancy (twice each), and z-degree is charge. A product selection uses 0, 1,
or 2 copies of the charge at every site. Exactly one copy produces a t. Thus
the parity of t-degree equals that of charge. Adding or subtracting the two
signed products doubles precisely the even or odd slice respectively. The
definitions cancel this common factor two. The extended cardinality counts
the actual coefficient-indexing configurations without assuming finiteness.
-/

open Finset Classical
noncomputable section
namespace MO365121

/-- Indices are zero-based here. Physical site i+1 has background occupancy zero or one. -/
def ground (s i : ℕ) : ℕ := (i+s)%2

/-- Actual half-line configurations in the original question. Phase zero starts with zero,
and phase one starts with one. -/
def Config (s : ℕ) := {w : ℕ → ℕ //
  (∀ i, 0 < w i ∨ 0 < w (i+1)) ∧ ∃ k, ∀ i, k ≤ i → w i = ground s i}

def cutoff {s : ℕ} (w : Config s) : ℕ := Nat.find w.property.2

def localEnergy (s : ℕ) (w : ℕ → ℕ) (i : ℕ) : ℤ :=
  ((i+1:ℕ):ℤ) * ((w i:ℤ)-(ground s i:ℤ))

def localMarks (s : ℕ) (w : ℕ → ℕ) (i : ℕ) : ℕ :=
  if ground s i = 0 then (if 0 < w i then 1 else 0) else (if w i = 0 then 1 else 0)

def energy {s : ℕ} (w : Config s) : ℤ :=
  ∑ i ∈ range (cutoff w), localEnergy s w.val i

def marks {s : ℕ} (w : Config s) : ℕ :=
  ∑ i ∈ range (cutoff w), localMarks s w.val i

namespace ProductSupport

/-- A selection records which of the three terms of each factor was taken. -/
abbrev Mode := ℕ →₀ ℕ

def Allowed (a b : Mode) : Prop := (∀ i, a i ≤ 2) ∧ (∀ i, b i ≤ 2)

def degree (a b : Mode) : ℕ :=
  (∑ i ∈ a.support, (i+1)*a i) + ∑ i ∈ b.support, i*b i

def marks (a b : Mode) : ℕ :=
  (∑ i ∈ a.support, if a i=1 then 1 else 0) +
    ∑ i ∈ b.support, if b i=1 then 1 else 0

def charge (a b : Mode) : ℤ :=
  ((∑ i ∈ a.support, a i : ℕ):ℤ) - ((∑ i ∈ b.support, b i : ℕ):ℤ)

/-- Index set of the coefficient of q^n t^k z^z in the positive ternary-mode product. -/
def Selections (n k : ℕ) (z : ℤ) : Set (Mode × Mode) := {p |
  Allowed p.1 p.2 ∧ degree p.1 p.2 = n ∧ marks p.1 p.2 = k ∧ charge p.1 p.2 = z}

end ProductSupport

/-- The even z^(2m) coefficient, after cancelling the common factor two. -/
def EvenIdentity : Prop := ∀ (m : ℤ) (n k : ℕ),
  ({w : Config 0 | energy w + m*(m+1) = (n:ℤ) ∧ 2*marks w=k} : Set (Config 0)).encard =
    (ProductSupport.Selections n k (2*m)).encard

/-- The odd z^(2m+1) coefficient. The additional factor t in the question contributes one mark. -/
def OddIdentity : Prop := ∀ (m : ℤ) (n k : ℕ),
  ({w : Config 1 | energy w + (m+1)^2 = (n:ℤ) ∧ 2*marks w+1=k} : Set (Config 1)).encard =
    (ProductSupport.Selections n k (2*m+1)).encard

end MO365121

namespace OMA.S_mo_365121

/-- At least one of the two identities with the original plus sign holds. A disproof
of this disjunction refutes each identity for its full family of coefficients. -/
theorem main : MO365121.EvenIdentity ∨ MO365121.OddIdentity := by
  sorry

end OMA.S_mo_365121

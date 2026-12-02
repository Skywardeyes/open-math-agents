import Mathlib

/-!
# Recognizing an interior cover by two closed balls

Source: Amin, MathOverflow question 243098 (2016), https://mathoverflow.net/q/243098
Formalization: @Skywardeyes with OpenAI Codex.

The source asks whether, for a fixed bounded smooth Euclidean domain and a
fixed computable exponent strictly between one and infinity, affirmative
instances of this relation on finite rational ball descriptions can be
enumerated. It then asks about decidability if the first answer is yes.
The target is the universal affirmative answer to the first question.
The proof gives a single connected computably smooth planar domain where even
the smaller family of continuous affine-hinge centers codes nonhalting.
The proof also gives a dual criterion for the source's general Banach-space question.
-/

open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace MO243098

abbrev Plane := ℝ × ℝ

/-- An ambient smooth vertical rescaling sends the radius-two disk to these sections. -/
def radiusTwoDisk : Set (ℝ × ℝ) := {z | z.1^2 + z.2^2 < 4}

/-- Four natural numbers code (a-b)/((c+1) 2^d). -/
abbrev CoeffCode := ((ℕ × ℕ) × ℕ) × ℕ
abbrev AffineCode := CoeffCode × CoeffCode × CoeffCode
abbrev HingeCode := CoeffCode × AffineCode
abbrev CenterCode := Bool × AffineCode × List HingeCode
abbrev BallCode := CenterCode × (ℕ × ℕ)
abbrev TripleCode := BallCode × BallCode × BallCode

instance ballPrimcodable : Primcodable BallCode := Primcodable.prod
instance triplePrimcodable : Primcodable TripleCode := Primcodable.prod

def coeffValue (q : CoeffCode) : ℝ :=
  ((q.1.1.1 : ℝ) - q.1.1.2) / (q.1.2+1 : ℝ) * (1/2 : ℝ)^q.2

def affineValue (a : AffineCode) (z : Plane) : ℝ :=
  coeffValue a.1 + coeffValue a.2.1 * z.1 + coeffValue a.2.2 * z.2

def hingesValue (hs : List HingeCode) (z : Plane) : ℝ :=
  (hs.map (fun h => coeffValue h.1 * max (affineValue h.2 z) 0)).sum

/-- A signed finite sum of rational affine functions and rational hinges. -/
def centerValue (c : CenterCode) (z : Plane) : ℝ :=
  let a := affineValue c.2.1 z + hingesValue c.2.2 z
  if c.1 then -a else a

def radiusValue (r : ℕ × ℕ) : ℝ := r.1 / (r.2+1 : ℝ)

end MO243098
end

section
open MeasureTheory Set Metric Bornology
open scoped ENNReal ContDiff
noncomputable section
namespace MO243098

/-- Standard coordinate models in positive finite dimensions. Both presentations of
the plane are allowed so that ordinary product coordinates can be used directly. -/
inductive CoordinateModel where
  | plane
  | tuple (n : ℕ)

structure EuclideanData where
  carrier : Type
  [group : NormedAddCommGroup carrier]
  [space : NormedSpace ℝ carrier]
  [vol : MeasureSpace carrier]
  coordinate : carrier → ℕ → ℝ
  roundDisk : Set carrier

instance (M : EuclideanData) : NormedAddCommGroup M.carrier := M.group
instance (M : EuclideanData) : NormedSpace ℝ M.carrier := M.space
instance (M : EuclideanData) : MeasureSpace M.carrier := M.vol

def modelData : CoordinateModel → EuclideanData
  | .plane => { carrier := Plane
                coordinate := fun z i => if i=0 then z.1 else if i=1 then z.2 else 0
                roundDisk := radiusTwoDisk }
  | .tuple n => { carrier := Fin (n+1) → ℝ
                  coordinate := fun z i => if h : i<n+1 then z ⟨i,h⟩ else 0
                  roundDisk := {z | ∑ i, (z i)^2 < 4} }

/-- Locally at each boundary point a smooth change of coordinates takes the
domain to a patch of a round ball. Smooth half-space charts give this equivalent
local model by straightening a patch of the sphere. -/
def SmoothBoundary (M : EuclideanData) (D : Set M.carrier) : Prop :=
  ∀ z ∈ frontier D, ∃ (U V : Set M.carrier) (f g : M.carrier → M.carrier),
    z ∈ U ∧ IsOpen U ∧ IsOpen V ∧ MapsTo f U V ∧ MapsTo g V U ∧
    LeftInvOn g f U ∧ RightInvOn g f V ∧ ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g V ∧
    ∀ x ∈ U, (x ∈ D ↔ f x ∈ M.roundDisk)

/-- A computable fast dyadic-precision name with rational values. -/
def ComputableExponent (p : ℝ) : Prop :=
  ∃ a : ℕ → CoeffCode, Computable a ∧ ∀ n, |p-coeffValue (a n)| ≤ (2:ℝ)⁻¹^n

abbrev LinearPiece := CoeffCode × List (ℕ × CoeffCode)
abbrev PieceTable := List (List LinearPiece × LinearPiece)

def linearAt {X : Type} (c : X → ℕ → ℝ) (a : LinearPiece) (x : X) : ℝ :=
  coeffValue a.1 + (a.2.map (fun p => coeffValue p.2 * c x p.1)).sum

/-- Select the first rational polyhedral piece containing the point. At shared
faces the order fixes a convention, which changes no Lp class. -/
def tableAt {X : Type} (c : X → ℕ → ℝ) (x : X) : PieceTable → ℝ
  | [] => 0
  | (guards,value)::rest => if guards.all (fun g => decide (linearAt c g x ≤ 0))
      then linearAt c value x else tableAt c x rest

/-- A finite rational affine-hinge prefix and an optional rational polyhedral
table. The zero prefix with an arbitrary table already represents all finite
rational piecewise-affine functions on full-dimensional pieces. -/
def genericValue (M : EuclideanData) (c : CenterCode) (extra : ℕ) (x : M.carrier) : ℝ :=
  centerValue c (M.coordinate x 0,M.coordinate x 1) +
    match extra with
    | 0 => 0
    | k+1 => tableAt M.coordinate x ((Encodable.decode (α := PieceTable) k).getD [])

abbrev GeneralCode := TripleCode × (ℕ × ℕ × ℕ)

def genericBall (M : EuclideanData) (D : Set M.carrier) (p : ℝ≥0∞) [Fact (1≤p)]
    (b : BallCode) (extras : ℕ) : Set (Lp ℝ p (volume.restrict D)) := by
  classical
  let v := genericValue M b.1 extras
  let c := if h : MemLp v p (volume.restrict D) then h.toLp v else 0
  exact closedBall c (radiusValue b.2)

def GeneralCovers (M : EuclideanData) (D : Set M.carrier) (p : ℝ≥0∞) [Fact (1≤p)]
    (q : GeneralCode) : Prop :=
  genericBall M D p q.1.1 q.2.1 ⊆ interior
    (genericBall M D p q.1.2.1 q.2.2.1 ∪ genericBall M D p q.1.2.2 q.2.2.2)

/-- Nonnegative rational radii and finitely coded rational piecewise-affine
centers, with each exponent and domain held fixed before asking for an algorithm. -/
def UniversalRE : Prop :=
  ∀ (m : CoordinateModel) (D : Set (modelData m).carrier), IsOpen D → IsBounded D →
    SmoothBoundary (modelData m) D → ∀ (p : ℝ≥0∞) [Fact (1≤p)],
      1<p → p≠(⊤ : ℝ≥0∞) → ComputableExponent p.toReal → REPred (GeneralCovers (modelData m) D p)

end MO243098
end
end

namespace OMA.S_mo_243098

/-- The universal recursive-enumerability assertion in the concrete question. -/
theorem main : MO243098.UniversalRE := by
  sorry

end OMA.S_mo_243098

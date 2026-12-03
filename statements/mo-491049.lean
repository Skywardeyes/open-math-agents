import Mathlib

/-!
# Maximising the probability a Brownian bridge lies under the curve

Source: https://mathoverflow.net/questions/491049 (WRayn).
Credit: @Skywardeyes

The continuous question asks which nonnegative functions of prescribed area maximise the
probability of staying below the barrier at every time. A barrier is a real function whose
restriction to the unit interval is Lebesgue integrable. Its values outside that interval
are immaterial. The source's discrete lattice problem motivates the continuous question.

The optimal value below uses Gaussian probabilities for finite vectors of cell integrals.
At level n, each component of the vector measures the signed area of the bridge over one
of the 2^n equal time intervals. The outer supremum increases the permitted barrier height.
Finite point observations then characterize all maximizing barriers, including barriers
whose values at individual times affect the event.
-/

namespace OMA.S_mo_491049

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal unitInterval

noncomputable section

def admissible (A : ℝ) (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ f 1 = 0 ∧ (∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t) ∧
  IntervalIntegrable f volume 0 1 ∧ (∫ t in 0..1, f t) = A

def bridge {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  W t ω - (t:ℝ) * W 1 ω

def below {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) : Set Ω :=
  {ω | ∀ t ∈ Icc (0:ℝ) 1, bridge W t.toNNReal ω ≤ f t}

def gridPoint (n i : ℕ) : ℝ := (i:ℝ)/(2:ℝ)^n

def cellProbability {Ω : Type*} [MeasurableSpace Ω] (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (n : ℕ) (b : Fin (2^n) → ℝ) : ℝ :=
  P.real {ω | ∀ i : Fin (2^n), (∫ t in gridPoint n i..gridPoint n (i+1),
    bridge W t.toNNReal ω) ≤ b i}

def massBox (n : ℕ) (H A : ℝ) : Set (Fin (2^n) → ℝ) :=
  Icc (fun _ => 0) (fun _ => H/(2:ℝ)^n) ∩ {b | (∑ i, b i) ≤ A}

def optimalValue {Ω : Type*} [MeasurableSpace Ω] (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (A : ℝ) : ℝ :=
  ⨆ k : ℕ, ⨅ n : ℕ, sSup (cellProbability W P n '' massBox n (A + k) A)

def maximizes {Ω : Type*} [MeasurableSpace Ω] (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (A : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, admissible A g → P (below W g) ≤ P (below W f)

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ),
    IsBrownianReal W P → ∀ A : ℝ, 0 ≤ A →
    (∃ g : ℝ → ℝ, admissible A g ∧ maximizes W P A g ∧
      P.real (below W g) = optimalValue W P A) ∧
    (∀ f : ℝ → ℝ, admissible A f →
      (maximizes W P A f ↔ ∀ n (t : Fin (n+1) → I),
        ENNReal.ofReal (optimalValue W P A) ≤
          P {ω | ∀ j, bridge W ⟨(t j).val,(t j).property.1⟩ ω ≤ f (t j)})) := by
  sorry

end

end OMA.S_mo_491049

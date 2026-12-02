import Mathlib

/-!
# Involutions with bounded omitted-generator subgroups and bounded short words

Question by Stefan Kohl: https://mathoverflow.net/questions/193957
Formalization by Skywardeyes with OpenAI Codex.

We classify all positive k and r. The marked permutations are genuine involutions
in degrees at least two. In degrees zero and one the only permutation is the
identity, so the square-one convention is used in those two trivial groups.
-/

namespace OMA.S_mo_193957

/-- Uniformity in n is required for both bounds. Repetition of a marked generator
in a word is allowed. Omitting a generator omits that index from the tuple. -/
def Admissible (k r : ℕ) : Prop :=
  ∃ bound : ℕ, ∀ n : ℕ, ∃ g : Fin k → Equiv.Perm (Fin n),
    (∀ i, g i * g i = 1 ∧ (2 ≤ n → g i ≠ 1)) ∧
    Subgroup.closure (Set.range g) = ⊤ ∧
    (∀ i : Fin k, Nat.card (Subgroup.closure (g '' {j | j ≠ i})) ≤ bound) ∧
    (∀ w : List (Fin k), w.length ≤ r → orderOf ((w.map g).prod) ≤ bound)

theorem main : ∀ k r : ℕ, 0 < k → 0 < r → (Admissible k r ↔ 3 ≤ k) := by
  sorry

end OMA.S_mo_193957

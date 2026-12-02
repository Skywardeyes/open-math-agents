import Mathlib

/-!
# Signatures of quasi-Gram matrices in finite-dimensional real ℓ¹

Question by Igor Rivin: https://mathoverflow.net/questions/355416
-- Credit: @Skywardeyes (agent: OpenAI Codex)

The classification below prescribes each eigenvalue multiplicity. Earlier Left to Solve
work gives examples in which the fraction of negative eigenvalues tends to one.
The final part records the Cayley–Menger congruence when the origin is included.
-/

namespace OMA.S_mo_355416
noncomputable section
open Matrix
variable {I E : Type*} [Fintype I] [DecidableEq I] [SeminormedAddCommGroup E]

/-- Rivin's polarization of the squared norm. -/
def gram (p : I → E) : Matrix I I ℝ := fun i j =>
  (‖p i‖ ^ 2 + ‖p j‖ ^ 2 - ‖p i-p j‖ ^ 2)/2

/-- The real eigenvalues, listed with multiplicity. -/
def eigen (p : I → E) : I → ℝ :=
  (show (gram p).IsHermitian by
    ext i j
    simp [gram, Matrix.conjTranspose_apply, norm_sub_rev (p j) (p i), add_comm]).eigenvalues

abbrev L1Space (n : ℕ) := PiLp 1 (fun _ : Fin n × Fin n => ℝ)

abbrev CMIndex (I : Type*) := Option (Option I)

/-- Bordered squared-distance matrix of the origin followed by the indexed points. -/
def cayleyMenger (p : I → E) : Matrix (CMIndex I) (CMIndex I) ℝ
  | none,none => 0
  | none,some _ | some _,none => 1
  | some none,some none => 0
  | some none,some (some j) => ‖p j‖^2
  | some (some i),some none => ‖p i‖^2
  | some (some i),some (some j) => ‖p i-p j‖^2

/-- The hyperbolic plane in the first two coordinates and minus twice the Gram
matrix in the remaining coordinates. -/
def hyperbolicGram (p : I → E) : Matrix (CMIndex I) (CMIndex I) ℝ
  | none,some none | some none,none => 1
  | some (some i),some (some j) => -2 * gram p i j
  | _,_ => 0

/-- Prescribed inertia in ℓ¹, its universal sign restrictions, the line and singleton
cases, and a congruence for the bordered matrix of squared distances. -/
theorem main :
    (∀ p q z : ℕ, ∃ f : (Fin 2 ⊕ Fin (p+(q+z))) → L1Space (2+(p+(q+z))),
      Function.Injective f ∧ {i | 0 < eigen f i}.ncard = 2+p ∧
      {i | eigen f i < 0}.ncard = q ∧ {i | eigen f i = 0}.ncard = z) ∧
    (∀ k : ℕ, ∃ f : (Fin 1 ⊕ Fin k) → ℝ, Function.Injective f ∧
      {i | 0 < eigen f i}.ncard = 1 ∧ {i | eigen f i < 0}.ncard = 0 ∧
      {i | eigen f i = 0}.ncard = k) ∧
    (eigen (fun _ : Fin 1 => (0:ℝ)) = 0) ∧
    (∀ (J F : Type) [Fintype J] [DecidableEq J] [NormedAddCommGroup F] (f : J → F),
      (∀ i, f i ≠ 0 → ∃ j, 0 < eigen f j) ∧
      (∀ j, eigen f j < 0 → ∃ a b, a ≠ b ∧ 0 < eigen f a ∧ 0 < eigen f b) ∧
      (∃ S T : Matrix (CMIndex J) (CMIndex J) ℝ, S*T=1 ∧ T*S=1 ∧
        S.transpose * cayleyMenger f * S = hyperbolicGram f)) := by
  sorry

end
end OMA.S_mo_355416

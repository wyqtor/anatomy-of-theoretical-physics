import Game.Metadata

World "Continuity"
Level 6
Title "Pairing the open sets"

Introduction "A *homeomorphism* is a bijection `φ` such that `φ` and its inverse `ψ` are both continuous. The notes say that it provides a one-to-one pairing of the open sets of `M` with the open sets of `N`.

The pairing is `U ↦ ψ ⁻¹' U` in one direction and `S ↦ φ ⁻¹' S` in the other. Show that both send open sets to open sets, and that they undo each other."

open Schuller Set

/-- A homeomorphism gives a one-to-one pairing of the open sets. -/
Statement pairing {M N : Type} {OM : Set (Set M)} {ON : Set (Set N)} (φ : M → N) (ψ : N → M)
    (h : ψ ∘ φ = id) (k : φ ∘ ψ = id) (hφ : IsCont OM ON φ) (hψ : IsCont ON OM ψ) :
    (∀ U ∈ OM, ψ ⁻¹' U ∈ ON ∧ φ ⁻¹' (ψ ⁻¹' U) = U) ∧
    (∀ S ∈ ON, φ ⁻¹' S ∈ OM ∧ ψ ⁻¹' (φ ⁻¹' S) = S) := by
  constructor
  · intro U hU
    refine ⟨hψ U hU, ?_⟩
    Hint "Two pre-images in a row are the pre-image under the composition: `preimage_comp`, from right to left."
    rw [← preimage_comp, h, preimage_id]
  · intro S hS
    refine ⟨hφ S hS, ?_⟩
    rw [← preimage_comp, k, preimage_id]

NewTheorem Set.preimage_comp Set.preimage_id

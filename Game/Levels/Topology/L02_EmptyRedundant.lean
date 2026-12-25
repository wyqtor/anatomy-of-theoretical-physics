import Game.Metadata

open Set

World "Topology"
Level 2
Title "Half of axiom (i) is redundant"

Introduction "Mathlib's `TopologicalSpace` does not list `∅` as open. Why can it afford not to?"

variable {M : Type}

/-- If $\mathcal O$ is closed under arbitrary unions, then $\emptyset \in \mathcal O$. -/
Statement empty_mem_of_sUnion (O : Set (Set M)) (h : ∀ C ⊆ O, ⋃₀ C ∈ O) : ∅ ∈ O := by
  Hint "Which family `C ⊆ O` has union `∅`, and is guaranteed to be a subfamily of `{O}`?"
  have h0 := h ∅ (empty_subset O)
  Hint (hidden := true) "`sUnion_empty : ⋃₀ ∅ = ∅`."
  rw [sUnion_empty] at h0
  exact h0

Conclusion "The union of the *empty family* is empty. Schuller's axiom (i) asks for `∅ ∈ O` anyway:
it is harmless, and Mathlib omits it."

NewTactic rw
NewTheorem Set.empty_subset Set.sUnion_empty

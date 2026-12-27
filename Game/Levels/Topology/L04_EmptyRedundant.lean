import Game.Metadata

World "Topology"
Level 4
Title "Half of axiom (i) is redundant"

Introduction "Mathlib's own definition of a topological space does not list `∅` as open. Why can it afford not to?"

open Set

variable {M : Type}

/-- If $\mathcal O$ is closed under arbitrary unions, then $\emptyset \in \mathcal O$. -/
Statement empty_mem_of_sUnion (O : Set (Set M)) (h : ∀ C ⊆ O, ⋃₀ C ∈ O) : ∅ ∈ O := by
  Hint "Which family `C ⊆ O` has union `∅`, and is guaranteed to be a subfamily of `{O}`?"
  Branch
    exfalso
    Hint (strict := true) "The discrete topology satisfies the union axiom. Retry `exfalso`. What family is a subfamily of every collection and has empty union?"
  have h0 := h ∅ (empty_subset O)
  Hint (hidden := true) "`sUnion_empty : ⋃₀ ∅ = ∅`."
  rw [sUnion_empty] at h0
  exact h0

Conclusion "The union of the *empty family* is empty. Schuller's axiom (i) asks for `∅ ∈ O` anyway:
it is harmless, and Mathlib omits it."

NewTheorem Set.empty_subset Set.sUnion_empty

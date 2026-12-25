import Game.Metadata

World "Topology"
Level 2
Title "The discrete topology"

Introduction "The other extreme: *every* subset of `M` is open. The set of all subsets is `univ : Set (Set M)`, Schuller's `P(M)`."

open Set

/-- $\mathcal P(M)$ is a topology on any set $M$. -/
Statement discrete {M : Type} : IsTopology (univ : Set (Set M)) := by
  Hint "Four goals again, each of the form *something is an element of everything*. `trivial` proves that."
  refine ⟨trivial, trivial, ?_, ?_⟩
  · intro U hU V hV
    exact trivial
  · intro C hC
    exact trivial

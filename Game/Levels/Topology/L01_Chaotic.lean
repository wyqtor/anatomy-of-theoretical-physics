import Game.Metadata

open Set

World "Topology"
Level 1
Title "The chaotic topology"

variable {M : Type}

/-- $\{\emptyset, M\}$ is a topology on any set $M$. -/
Statement chaotic : IsTopology ({∅, univ} : Set (Set M)) := by
  Hint "`IsTopology` is a conjunction of four axioms. `refine ⟨?_, ?_, ?_, ?_⟩` gives you four goals."
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · Hint "Two members of `\{∅, M}`, each of which is `∅` or `M`. `rintro U (rfl | rfl) V (rfl | rfl)` checks all four combinations at once."
    rintro U (rfl | rfl) V (rfl | rfl) <;> simp
  · Hint "Schuller splits on whether `M ∈ C`. Do the same with `by_cases`."
    intro C hC
    by_cases h : (univ : Set M) ∈ C
    · Hint "If `M ∈ C`, then `⋃ C` contains `M`. Which of the two allowed answers is it?"
      right
      exact eq_univ_of_univ_subset (subset_sUnion_of_mem h)
    · Hint "Otherwise every member of `C` is `∅`."
      left
      apply sUnion_eq_empty.2
      intro t ht
      rcases hC ht with rfl | rfl
      · rfl
      · exact absurd ht h

NewTactic left right
NewTheorem Set.eq_univ_of_univ_subset Set.subset_sUnion_of_mem Set.sUnion_eq_empty
NewDefinition IsTopology Set Set.univ

import Game.Metadata

World "Topology"
Level 1
Title "The chaotic topology"

Introduction "A topology on `M` is a set `O` of subsets of `M` with

1. `∅ ∈ O` and `M ∈ O`,
2. `U ∩ V ∈ O` for all `U`, `V` in `O`,
3. `⋃₀ C ∈ O` for every subfamily `C ⊆ O`.

In Lean, `M` as a subset of itself is called `univ`."

open Set

variable {M : Type}

/-- $\{\emptyset, M\}$ is a topology on any set $M$. -/
Statement chaotic : IsTopology ({∅, univ} : Set (Set M)) := by
  Hint "`IsTopology` lists four conditions. `refine ⟨?_, ?_, ?_, ?_⟩` gives you four goals."
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · Hint "Two members of `\{∅, M}`, each of which is `∅` or `M`. `rintro U (rfl | rfl) V (rfl | rfl)` gives you all four combinations, and
    `<;> simp` after it closes each of them."
    Branch
      intro U hU
      Hint (strict := true) "Use `{hU}` to split the first open set into cases. Repeat the split for the other set in each case."
      Hint (strict := true) (hidden := true) "`rcases {hU} with rfl | rfl`"
      intro V hV
      Hint (strict := true) "Both open sets are named. Split on the first membership, then split on the second in each case."
      Hint (strict := true) (hidden := true) "`rcases {hU} with rfl | rfl <;> rcases {hV} with rfl | rfl <;> simp`"
      rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;> simp
    rintro U (rfl | rfl) V (rfl | rfl) <;> simp
  · Hint "Schuller splits on whether `M ∈ C`. Do the same with `by_cases`."
    intro C hC
    Branch
      left
      Hint (strict := true) "The family could contain the whole space, so its union may be nonempty. Undo `left` and test for the whole space first."
    Branch
      right
      Hint (strict := true) "The family itself could be empty, with empty union. Undo `right` and ask whether the whole space occurs in the family."
    by_cases h : (univ : Set M) ∈ C
    · Hint "If `M ∈ C`, then `⋃₀ C` contains `M`. Which of the two allowed answers is it?"
      right
      exact eq_univ_of_univ_subset (subset_sUnion_of_mem h)
    · Hint "Otherwise every member of `C` is `∅`."
      left
      apply sUnion_eq_empty.2
      intro t ht
      rcases hC ht with rfl | rfl
      · rfl
      · exact absurd ht h

NewTheorem Set.eq_univ_of_univ_subset Set.subset_sUnion_of_mem Set.sUnion_eq_empty
NewDefinition IsTopology

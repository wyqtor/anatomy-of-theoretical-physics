import Game.Metadata

World "Topology"
Level 7
Title "Sheet: is it a topology? (1)"

Introduction "From exercise 2 of the topology sheet: does `{∅, {1}, {1, 2, 3, 4}}` constitute a topology on `{1, 2, 3, 4}`?

It does, and neither the four points nor the choice of `{1}` matters. Any single set `A` between `∅` and `M` will do."

open Set

/-- $\{\emptyset, A, M\}$ is a topology on $M$, for any $A \subseteq M$. -/
Statement one_set {M : Type} (A : Set M) : IsTopology ({∅, A, univ} : Set (Set M)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · Hint "Nine combinations this time, but the pattern from the chaotic topology still works."
    Branch
      intro U hU
      Hint (strict := true) "Use `{hU}` to split the first open set into cases. Repeat the split for the other set in each case."
      Hint (strict := true) (hidden := true) "`rcases {hU} with rfl | rfl | rfl`"
      intro V hV
      Hint (strict := true) "Both open sets are named. Split on the first membership, then split on the second in each case."
      Hint (strict := true) (hidden := true) "`rcases {hU} with rfl | rfl | rfl <;> rcases {hV} with rfl | rfl | rfl <;> simp`"
      rcases hU with rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl <;> simp
    rintro U (rfl | rfl | rfl) V (rfl | rfl | rfl) <;> simp
  · intro C hC
    Hint "Who decides what the union is? First ask for `M`, then for `A`."
    Branch
      left
      Hint (strict := true) "The family could contain the whole space, so its union may be nonempty. Undo `left` and test for the whole space first."
    Branch
      right
      Hint (strict := true) "The family itself could be empty, with empty union. Undo `right` and ask whether the whole space occurs in the family."
    by_cases h1 : (univ : Set M) ∈ C
    · right
      right
      exact eq_univ_of_univ_subset (subset_sUnion_of_mem h1)
    · by_cases h2 : A ∈ C
      · right
        left
        Hint "The union is `{A}`: everything in it comes from a member of `{C}`, and each member is `∅` or `{A}`."
        ext x
        constructor
        · Branch
            intro packed
            Hint (strict := true) "Unpack `{packed}` to find a member of the family that contains the point. Which of the three sets can it be?"
            Hint (strict := true) (hidden := true) "`obtain ⟨U, hU, hx⟩ := {packed}`"
            obtain ⟨U, hU, hx⟩ := packed
          rintro ⟨U, hU, hx⟩
          rcases hC hU with rfl | rfl | rfl
          · exact hx.elim
          · exact hx
          · exact absurd hU h1
        · intro hx
          exact ⟨A, h2, hx⟩
      · left
        apply sUnion_eq_empty.2
        intro t ht
        rcases hC ht with rfl | rfl | rfl
        · rfl
        · exact absurd ht h2
        · exact absurd ht h1

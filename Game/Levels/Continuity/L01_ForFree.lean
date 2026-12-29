import Game.Metadata

World "Continuity"
Level 1
Title "Continuity for free"

Introduction "A map `φ : M → N` is *continuous* if pre-images of open sets are open: `∀ S ∈ ON, φ ⁻¹' S ∈ OM`. This is `IsCont OM ON φ`.

With enough open sets on the left, or few enough on the right, every map is continuous."

open Schuller Set

/-- Every map from a discrete space is continuous, and so is every map to a chaotic space. -/
Statement for_free {M N : Type} (OM : Set (Set M)) (ON : Set (Set N)) (hM : IsTopology OM) (φ : M → N) :
    IsCont (univ : Set (Set M)) ON φ ∧ IsCont OM ({∅, univ} : Set (Set N)) φ := by
  Branch
    unfold IsCont
    Hint (strict := true) "Take an open set in the target and follow it backwards. You can continue with `constructor` or undo `unfold` to keep the two continuity goals short."
  constructor
  · intro S hS
    exact trivial
  · Hint "Only two sets to check. What are their pre-images?"
    Branch
      intro S hS
      Hint (strict := true) "Split `{hS}` into the two possible open sets. What is the pre-image in each case?"
      Hint (strict := true) (hidden := true) "`rcases {hS} with rfl | rfl`"
      exfalso
      Hint (strict := true) "The target has two perfectly good open sets. Undo `exfalso` and split `{hS}`. Which two pre-images must every topology contain?"
    rintro S (rfl | rfl)
    · exact hM.1
    · exact hM.2.1

NewTactic unfold
NewDefinition Schuller.IsCont

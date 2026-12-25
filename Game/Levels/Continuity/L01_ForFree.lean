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
  constructor
  · intro S hS
    exact trivial
  · Hint "Only two sets to check. What are their pre-images?"
    rintro S (rfl | rfl)
    · exact hM.1
    · exact hM.2.1

NewDefinition Schuller.IsCont

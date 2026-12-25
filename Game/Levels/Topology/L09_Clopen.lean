import Game.Metadata

World "Topology"
Level 9
Title "Open and closed"

Introduction "`S` is *open* if `S ∈ O`. It is *closed* if its complement is open, `Sᶜ ∈ O`. Unlike a door, a set can be both."

open Set

/-- $\emptyset$ and $M$ are both open and closed. -/
Statement clopen {M : Type} (O : Set (Set M)) (hO : IsTopology O) :
    (∅ ∈ O ∧ ∅ᶜ ∈ O) ∧ (univ ∈ O ∧ univᶜ ∈ O) := by
  Hint "`compl_empty` and `compl_univ` tell you what the complements are."
  rw [compl_empty, compl_univ]
  exact ⟨⟨hO.1, hO.2.1⟩, ⟨hO.2.1, hO.1⟩⟩

NewTheorem Set.compl_empty Set.compl_univ

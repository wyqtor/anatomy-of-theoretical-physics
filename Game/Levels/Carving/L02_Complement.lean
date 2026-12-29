import Game.Metadata
import Game.Levels.Carving.L01_BinaryIntersection

World "Carving"
Level 2
Title "The complement"

Introduction "For `u ⊆ m`, the notes define `m \\ u := {x ∈ m | x ∉ u}` and add that this is a set. Say why."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $m \setminus u$ is a set. -/
Statement complement (m u : V) : ∃ c : V, ∀ z : V, z ∈ c ↔ z ∈ m ∧ z ∉ u := by
  Hint "Which property, and which set to carve from?"
  Hint (hidden := true) "`exact comprehension (fun z => z ∉ {u}) {m}`"
  Branch
    refine ⟨m, ?_⟩
    Hint (strict := true) "`{m}` also contains the elements of `{u}` that lie in `{m}`. Press *Retry* and carve them out."
  Branch
    obtain ⟨c, hc⟩ := comprehension (fun z => z ∉ u) m
    Hint (hidden := true) "`exact ⟨{c}, {hc}⟩`"
    exact ⟨c, hc⟩
  exact comprehension (fun z => z ∉ u) m

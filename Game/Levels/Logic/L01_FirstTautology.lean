import Game.Metadata

World "Logic"
Level 1
Title "A first tautology"

Introduction "A *tautology* is a proposition that is true in every row of its truth table. The table for `p → p`
has two rows, and both say `T`.

Lean does not fill in tables. It asks you for an argument: *assume* what stands left of the arrow, then
produce what stands right of it. The tactic `intro h` does the assuming, and `exact h` hands in the answer."

/-- $p \Rightarrow p$ is a tautology. -/
Statement tautology_id (p : Prop) : p → p := by
  Hint "The goal is an implication. Assume its left side and give the assumption a name: `intro h`."
  intro h
  Hint "`{h}` is a proof of `{p}`, and a proof of `{p}` is what is asked for. Hand it in with `exact {h}`."
  exact h

Conclusion "Two steps: assume, conclude. Every proof of an implication starts like this."

NewTactic intro exact

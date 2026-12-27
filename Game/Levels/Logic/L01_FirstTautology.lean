import Game.Metadata

World "Logic"
Level 1
Title "A first tautology"

Introduction "Imagine a detector that may or may not have fired. If it fired, then it fired. You can prove that without seeing a single reading.

`p : Prop` names a proposition. An assumption `h : p` gives you evidence for it. The goal (often written after `⊢`) says what you still have to prove.

For a goal `p → p`, type `intro h` and press Enter. Watch which part moves to Assumptions."

/-- $p \Rightarrow p$ holds in both rows of its truth table. -/
Statement tautology_id (p : Prop) : p → p := by
  Hint "You can pick any fresh name for the assumption. Try `intro h`."
  intro h
  Hint "The goal is now `{p}`. You already have a proof named `{h}`. Submit it with `exact {h}`."
  exact h

Conclusion "The whole implication is true even in the row where `p` is false. That makes it a *tautology*. You never had to prove that the detector actually fired.

In Lean a proposition is a type, and its proofs are values of that type. This is the starting point of the Curry–Howard correspondence."

NewTactic intro exact

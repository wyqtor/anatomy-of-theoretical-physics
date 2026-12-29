import Game.Metadata
import Game.Levels.Contraposition.L03_DoubleNegation
import Game.Levels.Contraposition.L05_NandNot

open Schuller

World "Contraposition"
Level 6
Title "Inverting the output"

Introduction "Feed the output of one NAND gate into both inputs of another. Find the repeated expression before expanding anything.

`rw [rule]` rewrites from left to right with an equality or equivalence. `rw [← rule]` goes backwards. Type `\\l` followed by a space for `←`, or copy it."

/-- $p \wedge q \Leftrightarrow (p \uparrow q) \uparrow (p \uparrow q)$. -/
Statement nand_and (p q : Prop) : (p ∧ q) ↔ Nand (Nand p q) (Nand p q) := by
  Hint "Which side of `nand_not` matches the outside gate?"
  Hint (hidden := true) "`rw [← nand_not]`"
  rw [← nand_not]
  Hint "Expand the one remaining gate. How many negations do you expect?"
  Hint (hidden := true) "`unfold Nand`"
  unfold Nand
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro h hn`"
    intro h hn
    Hint "What does the denial reject?"
    Hint (hidden := true) "`exact {hn} {h}`"
    exact hn h
  · Hint "This direction is double negation elimination. You already proved it for an arbitrary proposition."
    Hint (hidden := true) "`intro h` and then `by_contra hn`. Or use `exact logic_double_neg ({p} ∧ {q})` before introducing anything."
    intro h
    Hint (hidden := true) "`by_contra hn`"
    by_contra hn
    Hint (hidden := true) "`exact {h} {hn}`"
    exact h hn

Conclusion "Here `p ∧ q` played the role of a single proposition. A theorem about arbitrary propositions also works on a whole subcircuit."

NewTactic rw

import Game.Metadata
import Game.Levels.Logic.L06_NandNot

World "Logic"
Level 7
Title "And from nand"

open Schuller

/-- $p \wedge q \Leftrightarrow (p \uparrow q) \uparrow (p \uparrow q)$. -/
Statement nand_and (p q : Prop) : (p ∧ q) ↔ Nand (Nand p q) (Nand p q) := by
  Hint "Look at the right side: something is nanded with itself. You proved last level what that does.
  `rw [← nand_not]` uses the equivalence `nand_not` from right to left."
  rw [← nand_not]
  Hint "What is left is `¬ (Nand {p} {q})`. How many negations is that in total?"
  unfold Nand
  constructor
  · intro h hn
    Hint (hidden := true) "`{hn}` turns a proof of `{p} ∧ {q}` into `False`, and `{h}` is such a proof: `exact {hn} {h}`."
    exact hn h
  · intro h
    Hint "Getting rid of a double negation is where `by_contra` is needed."
    by_contra hn
    Hint (hidden := true) "`{h}` is a function from proofs of `¬ ({p} ∧ {q})` to `False`, and `{hn}` is such a proof: `exact {h} {hn}`."
    exact h hn

NewTactic rw

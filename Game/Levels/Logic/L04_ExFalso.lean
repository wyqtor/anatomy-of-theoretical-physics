import Game.Metadata

World "Logic"
Level 4
Title "From a false assumption, anything"

Introduction "In the truth table of `⇒`, the two rows with a false left side both say `T`. That is the principle
*ex falso quodlibet*. Here is what it means for proofs.

In Lean, `¬ p` is an abbreviation for `p → False`."

/-- $(p \wedge \neg p) \Rightarrow q$. -/
Statement ex_falso (p q : Prop) (h : p ∧ ¬ p) : q := by
  obtain ⟨hp, hnp⟩ := h
  Hint "Nothing here mentions `{q}`, so do not try to prove it. What is wrong with your two hypotheses?"
  Hint (hidden := true) "`exfalso` replaces the goal by `False`. Then remember that `{hnp}` is a function from proofs of `{p}` to `False`."
  exfalso
  Hint (hidden := true) "Write the function first, then its input: `exact {hnp} {hp}`."
  exact hnp hp

Conclusion "`absurd hp hnp` does both steps at once. Remember this level: it is the reason why one contradiction
ruins an entire axiomatic system."

NewTactic exfalso
NewTheorem absurd

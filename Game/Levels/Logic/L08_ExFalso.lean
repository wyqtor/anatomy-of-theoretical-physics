import Game.Metadata

World "Logic"
Level 8
Title "From a contradiction, anything"

Introduction "The log says the detector fired and that it did not fire. Can such a log rule out *any* conclusion?

In Lean, `¬ p` means `p → False`. A proof of `¬ p` is a function that turns evidence for `p` into a contradiction. `False` is the proposition with no constructors."

/-- $(p \wedge \neg p) \Rightarrow q$ for arbitrary $q$. -/
Statement ex_falso (p q : Prop) (h : p ∧ ¬ p) : q := by
  Hint (hidden := true) "`obtain ⟨hp, hnp⟩ := {h}`"
  Branch
    exfalso
    Hint "The contradiction is still packed inside `{h}`."
    Hint (hidden := true) "`obtain ⟨hp, hnp⟩ := {h}`"
  obtain ⟨hp, hnp⟩ := h
  Hint "Nothing mentions `{q}`. What is wrong with these two assumptions?"
  Hint (hidden := true) "`exfalso` changes the goal to `False`. A contradiction suffices for any conclusion."
  exfalso
  Hint "Treat the negation as an implication. What input does it need?"
  Hint (hidden := true) "`exact {hnp} {hp}`. Alternatively, `apply {hnp}` and then `exact {hp}`."
  exact hnp hp

Conclusion "The last step was modus ponens again, with output `False`. From there, *explosion* gives any `q`. Lean packages the argument as `absurd hp hnp`.

In Schuller’s truth table the premise `p ∧ ¬p` is false in every row. That explains why the implication is always true, even when `q` is false."

NewTactic exfalso
NewTheorem absurd

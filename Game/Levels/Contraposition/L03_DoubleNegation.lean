import Game.Metadata

World "Contraposition"
Level 3
Title "A classical step"

Introduction "If denying `p` leads to a contradiction, can we conclude `p`? Schuller works in classical logic, where we can.

`by_contra hn` assumes the negation of the current goal and asks for `False`. Compare the assumptions you get with those after `exfalso`."

/-- $\neg\neg p \Rightarrow p$ by classical contradiction. -/
Statement logic_double_neg (p : Prop) (h : ¬ ¬ p) : p := by
  Hint "You have a way to refute a denial. Where could the denial come from?"
  Hint (hidden := true) "`by_contra hn`"
  Branch
    exfalso
    Hint (strict := true) "You have to prove `False`, but have no denial of `{p}`. Retry with a tactic that also adds an assumption."
    Hint (strict := true) (hidden := true) "Undo `exfalso` and use `by_contra hn`."
  by_contra hn
  Hint "What input does your double negation expect?"
  Hint (hidden := true) "`exact {h} {hn}`"
  exact h hn

Conclusion "`exfalso` asks for a contradiction from what you already have. `by_contra` lets you use one more assumption, the denial of your goal. For arbitrary propositions this second move is classical."

NewTactic by_contra

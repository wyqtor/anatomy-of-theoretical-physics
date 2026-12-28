import Game.Metadata

World "Contraposition"
Level 2
Title "The missing log entry"

Introduction "Whenever the detector fires, a log entry appears. The log is empty. Show that the detector never fired.

Remember what Lean means by `¬ p`. What could you assume, and where would that leave you?"

/-- $(p \Rightarrow q) \Rightarrow (\neg q \Rightarrow \neg p)$. -/
Statement logic_contra_forward (p q : Prop) (f : p → q) : ¬ q → ¬ p := by
  Hint (hidden := true) "`intro hnq`"
  intro hnq
  Hint "Read `¬ {p}` as `{p} → False`."
  Hint (hidden := true) "`intro hp`"
  intro hp
  Hint (strict := true) "Which two facts about `{q}` would clash?"
  Hint (strict := true) (hidden := true) "`apply {hnq}`. Or work forwards with `have hq := {f} {hp}`."
  Branch
    have hq := f hp
    Hint (hidden := true) "`exact {hnq} {hq}`"
    exact hnq hq
  apply hnq
  Hint (hidden := true) "`exact {f} {hp}`"
  exact f hp

Conclusion "This is the forward half of contraposition. A log entry alone would never tell you *what caused it*. Going from `p → q` to `q → p` would require extra evidence."

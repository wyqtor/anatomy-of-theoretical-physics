import Game.Metadata
import Game.Levels.Implication.L07_Have

World "Implication"
Level 8
Title "Start from the goal"

Introduction "You can also work backwards. If the goal is `B` and `f : A → B`, then `apply f` says: *it is enough to prove `A`*.

**Worked example.**

```
-- f : r → s
-- hr : r ⊢ s
apply f
-- ⊢ r
exact hr
```

The implication is not reversed. Only your question has changed."

/-- A chain of three implications. -/
Statement (p q r s : Prop) (f : p → q) (g : q → r) (k : r → s) : p → s := by
  Hint (hidden := true) "`intro hp`"
  Branch
    intro hp
  intro hp
  Hint "Which rule ends in `{s}`? Apply it."
  Hint (hidden := true) "`apply {k}`"
  Branch
    have hq := f hp
    Hint "Forwards works as well. Keep going."
    Hint (hidden := true) "`exact {k} ({g} {hq})`"
    exact k (g hq)
  apply k
  Hint "Same question, new goal."
  Hint (hidden := true) "`apply {g}`"
  apply g
  Hint (hidden := true) "`apply {f}`"
  apply f
  Hint (hidden := true) "`exact {hp}`"
  exact hp

Conclusion "Forwards with `have`, backwards with `apply`: both build `k (g (f hp))`. Use whichever side gives you fewer choices."

NewTactic apply

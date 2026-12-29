import Game.Metadata
import Game.Levels.Implication.L06_Compose

World "Implication"
Level 7
Title "Name what you have found"

Introduction "Long expressions get hard to read. `have name := proof` adds an intermediate result to your assumptions, and you can use it as often as you like.

**Worked example.**

```
-- f : r → s
-- g : s → s → t
-- hr : r ⊢ t
have hs := f hr
-- hs : s
exact g hs hs
```"

/-- A result that is needed twice. -/
Statement (p q r s : Prop) (f : p → q) (g : q → r) (k : q → r → s) (hp : p) : s := by
  Hint "Work forwards from `{hp}`. What does `{f}` give you?"
  Hint (hidden := true) "`have hq := {f} {hp}`"
  have hq := f hp
  Hint "Take one more step the same way."
  Hint (hidden := true) "`have hr := {g} {hq}`"
  have hr := g hq
  Hint "Now `{k}` can have both inputs."
  Hint (hidden := true) "`exact {k} {hq} {hr}`"
  exact k hq hr

Conclusion "In one line this would be `exact k (f hp) (g (f hp))`. You used `hq` twice and proved it once."

NewTactic «have»

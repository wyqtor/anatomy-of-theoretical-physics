import Game.Metadata
import Game.Levels.Order.L02_FixedWitness

World "Order"
Level 3
Title "Two equations that can't both hold"

Introduction "`linarith` adds up equations and inequalities between numbers. It proves a goal that follows from your assumptions in this way, or it finds a contradiction in them.

**Worked example.**

```
-- h1 : a < b
-- h2 : b < a ⊢ False
linarith
```

It only looks at assumptions that are already there. So before you call it, use `have` to write down the cases you need."

/-- No real $y$ satisfies $0 + y = 0$ and $1 + y = 0$. -/
Statement (y : ℝ) (h : ∀ x : ℝ, x + y = 0) : False := by
  Hint "Use `{h}` for a first number, for instance `0`."
  Hint (strict := true) (hidden := true) "`have h0 := {h} 0`"
  have h0 := h 0
  Hint "And for a second one."
  Hint (strict := true) (hidden := true) "`have h1 := {h} 1`"
  have h1 := h 1
  Hint (hidden := true) "`linarith`"
  linarith

NewTactic linarith

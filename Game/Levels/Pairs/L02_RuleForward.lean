import Game.Metadata
import Game.Levels.Pairs.L01_RuleBackward

World "Pairs"
Level 2
Title "What an element must be"

Introduction "If you **know** that something lies in `p`, use the rule from left to right, `.1`. You get an *or*, so there are two cases.

`a ≠ x` is short for `¬ (a = x)`.

**Worked example.**

```
-- hp : ∀ z, z ∈ p ↔ (z = x ∨ z = y)
-- ha : a ∈ p
rcases (hp a).1 ha with h | h
-- first case:  h : a = x
-- second case: h : a = y
```"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- An element of $\{x, y\}$ that is not $x$ is $y$. -/
Statement (x y p a : V) (hp : ∀ z : V, z ∈ p ↔ (z = x ∨ z = y)) (ha : a ∈ p) (hne : a ≠ x) : a = y := by
  Hint (strict := true) (hidden := true) "`rcases ({hp} {a}).1 {ha} with h | h`"
  Branch
    have hc := (hp a).1 ha
    Hint (hidden := true) "`rcases {hc} with h | h`"
    rcases hc with h | h
  Branch
    rw [hp a] at ha
    Hint (hidden := true) "`rcases {ha} with h | h`"
    rcases ha with h | h
  rcases (hp a).1 ha with h | h
  · Hint "This case is impossible."
    Hint (hidden := true) "`exact absurd {h} {hne}`"
    exact absurd h hne
  · Hint (hidden := true) "`exact {h}`"
    exact h

import Game.Metadata
import Game.Levels.Foundation.L08_PairTrap

World "Foundation"
Level 9
Title "What is in an ordered pair"

Introduction "The notes propose `(x, y) := {x, {x, y}}` as *one candidate* for an ordered pair. In the game it is called `OPair x y`, and its rule is

`mem_OPair : z ∈ OPair x y ↔ z = x ∨ z = Pair x y`.

**Worked example.**

```
-- ⊢ u ∈ OPair u v
exact mem_OPair.2 (Or.inl rfl)
```

**Your turn.** Two ordered pairs are the same. The set `{x, y}` lies in the left one. So what can it be on the right? Carry it over, as before."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- With $(x, y) := \{x, \{x, y\}\}$: if $(x, y) = (a, b)$, then $\{x, y\}$ is $a$ or $\{a, b\}$. -/
Statement {x y a b : V} (h : OPair x y = OPair a b) : Pair x y = a ∨ Pair x y = Pair a b := by
  Hint (strict := true) "First: `Pair {x} {y}` lies in `OPair {x} {y}`."
  Hint (strict := true) (hidden := true) "`have hp : Pair {x} {y} ∈ OPair {x} {y} := mem_OPair.2 (Or.inr rfl)`"
  have hp : Pair x y ∈ OPair x y := mem_OPair.2 (Or.inr rfl)
  Hint "Carry it over to the other side."
  Hint (hidden := true) "`rw [{h}] at {hp}`"
  rw [h] at hp
  Hint (hidden := true) "`exact mem_OPair.1 {hp}`"
  Branch
    rw [mem_OPair] at hp
    Hint (hidden := true) "`exact {hp}`"
    exact hp
  exact mem_OPair.1 hp

NewTheorem SchullerZF.mem_OPair
NewDefinition SchullerZF.OPair

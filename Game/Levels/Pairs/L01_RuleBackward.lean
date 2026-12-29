import Game.Metadata
import Game.Levels.Sets

World "Pairs"
Level 1
Title "Put an element in"

Introduction "The axiom of pairs gives you, for `x` and `y`, a set `p` with the rule

`hp : ∀ z, z ∈ p ↔ (z = x ∨ z = y)`.

To **prove** that something lies in `p`, use the rule from right to left, `.2`.

**Worked example.**

```
-- hp : ∀ z, z ∈ p ↔ (z = x ∨ z = y)
-- ⊢ x ∈ p
exact (hp x).2 (Or.inl rfl)
```

`rfl` proves `x = x`, and `Or.inl` says that you prove the left side."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $y \in \{x, y\}$. -/
Statement (x y p : V) (hp : ∀ z : V, z ∈ p ↔ (z = x ∨ z = y)) : y ∈ p := by
  Hint "Ask the rule about `{y}`. Which side of the *or* is true?"
  Hint (hidden := true) "`exact ({hp} {y}).2 (Or.inr rfl)`"
  Branch
    rw [hp y]
    Hint (hidden := true) "`right`, then `rfl`. In one line: `exact Or.inr rfl`"
    right
    Hint (hidden := true) "`rfl`"
    rfl
  Branch
    apply (hp y).2
    exact Or.inr rfl
  exact (hp y).2 (Or.inr rfl)

Conclusion "`rw [hp y]` works too: it replaces `y ∈ p` by the condition."

import Game.Metadata
import Game.Levels.Classical

World "Nand"
Level 1
Title "How many gates are possible?"

Introduction "An operator is a column in a truth table. With one input there are two rows, and each row can be filled with `T` or `F`:

| `p` | `¬ p` | `id p` | `⊤ p` | `⊥ p` |
|---|---|---|---|---|
| F | T | F | T | F |
| T | F | T | T | F |

That makes `2 · 2 = 4` operators. How many are there with two inputs, so with four rows?

In Lean, `Bool` has the two values `true` and `false`, and `Fintype.card` counts the elements of a finite type. `decide` proves a statement by calculating the answer."

/-- There are four unary and sixteen binary Boolean operators. -/
Statement count_operators :
    Fintype.card (Bool → Bool) = 4 ∧ Fintype.card (Bool → Bool → Bool) = 16 := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`decide`"
    decide
  · Hint (hidden := true) "`decide`"
    decide

Conclusion "Sixteen gates, and one of them is enough to build all the others."

NewTactic decide

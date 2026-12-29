import Game.Metadata
import Game.Levels.Pairs

World "Comprehension"
Level 1
Title "A sentence that denies itself"

Introduction "Suppose `h : ¬ p ↔ p`. Then `p` is true exactly if it is false. No proposition can do that.

To see it, ask whether `p` holds, with `by_cases hp : p`, and look at what `h` makes of the answer."

/-- No proposition is equivalent to its own negation. -/
Statement no_self_denial (p : Prop) : ¬ (¬ p ↔ p) := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint (strict := true) (hidden := true) "`by_cases hp : {p}`"
  by_cases hp : p
  · Hint "From `p`, the rule `{h}.2` gives you `¬ p`. That clashes with `p` itself."
    Hint (hidden := true) "`exact {h}.2 {hp} {hp}`"
    exact h.2 hp hp
  · Hint "From `¬ p`, the rule `{h}.1` gives you `p`."
    Hint (hidden := true) "`exact {hp} ({h}.1 {hp})`"
    Branch
      apply hp
      Hint (hidden := true) "`exact {h}.1 {hp}`"
      exact h.1 hp
    exact hp (h.1 hp)

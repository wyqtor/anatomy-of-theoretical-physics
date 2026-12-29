import Game.Metadata
import Game.Levels.AndOr.L06_PickSide

World "AndOr"
Level 7
Title "Use an or"

Introduction "If you *have* `h : A ∨ B`, you don't know which side holds. So you prove the goal twice, once for each case. `rcases h with ha | hb` opens the two cases.

**Worked example.**

```
-- h : r ∨ r ⊢ r
rcases h with h1 | h2
-- first case,  h1 : r
exact h1
-- second case, h2 : r
exact h2
```"

/-- $(p \vee q) \Rightarrow (q \vee p)$. -/
Statement or_swap (p q : Prop) (h : p ∨ q) : q ∨ p := by
  Hint "Split `{h}` into its two cases before you promise a side."
  Hint (hidden := true) "`rcases {h} with hp | hq`"
  Branch
    left
    Hint "You promised `{q}` before knowing which case holds. Press *Retry* and split `{h}` first."
  Branch
    right
    Hint "You promised `{p}` before knowing which case holds. Press *Retry* and split `{h}` first."
  rcases h with hp | hq
  · Hint "In this case you know `{p}`. On which side of the goal does it stand?"
    Hint (hidden := true) "`right`"
    Branch
      left
      Hint "Here you know `{p}`, but you promised `{q}`. Press *Retry* on `left`."
    right
    exact hp
  · Hint "Second case. Look at what changed in the assumptions."
    Hint (hidden := true) "`left`"
    left
    Hint (hidden := true) "`exact {hq}`"
    exact hq

Conclusion "An *or* in the goal: **you** choose one side. An *or* in an assumption: you must be ready for **both**."

NewTactic rcases

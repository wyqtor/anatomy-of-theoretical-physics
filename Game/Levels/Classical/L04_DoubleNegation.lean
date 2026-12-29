import Game.Metadata
import Game.Levels.Classical.L03_Rewrite

World "Classical"
Level 4
Title "Argue by contradiction"

Introduction "In a truth table, `¬ ¬ p` and `p` have the same column. To get from the first to the second, Lean needs a classical step.

`by_contra hn` assumes that the goal is false, calls this `hn`, and asks for a contradiction.

**Worked example.**

```
-- h : ¬ r → r ⊢ r
by_contra hn
-- hn : ¬ r ⊢ False
exact hn (h hn)
```"

/-- $\neg\neg p \Rightarrow p$ by classical contradiction. -/
Statement logic_double_neg (p : Prop) (h : ¬ ¬ p) : p := by
  Hint "No rule here produces `{p}`. Assume that it is false."
  Hint (hidden := true) "`by_contra hn`"
  Branch
    exfalso
    Hint (strict := true) "`exfalso` only changes the goal. You also need `¬ {p}` as an assumption."
    Hint (strict := true) (hidden := true) "Press *Retry* on `exfalso` and use `by_contra hn`."
  by_contra hn
  Hint "`{h}` is a rule that wants a proof of `¬ {p}`."
  Hint (hidden := true) "`exact {h} {hn}`"
  Branch
    apply h
    Hint (hidden := true) "`exact {hn}`"
    exact hn
  exact h hn

Conclusion "When do you use which? If your assumptions already clash, take `exfalso`. If you need `¬ goal` to make them clash, take `by_contra`. If the goal *is* a negation, `intro` is enough."

NewTactic by_contra

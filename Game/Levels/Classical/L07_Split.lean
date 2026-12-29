import Game.Metadata
import Game.Levels.Classical.L06_Contrapositive

World "Classical"
Level 7
Title "One row at a time"

Introduction "In a truth table you look at the row where `p` is true, then at the row where it is false. `by_cases hp : p` does exactly that. You get two goals, one with `hp : p` and one with `hp : ¬ p`.

**Worked example.**

```
-- ⊢ r ∨ ¬ r
by_cases hr : r
-- hr : r
left
exact hr
-- hr : ¬ r
right
exact hr
```"

/-- Given $p \Rightarrow r$ and $\neg p \Rightarrow r$, prove $r$ by cases. -/
Statement logic_switch (p r : Prop) (onCase : p → r) (offCase : ¬ p → r) : r := by
  Hint (strict := true) "You have a rule for each value of `{p}`. Look at both."
  Hint (strict := true) (hidden := true) "`by_cases hp : {p}`"
  Branch
    apply onCase
    Hint (strict := true) "Now you owe a proof of `{p}`, and nothing gives you one. Press *Retry* and look at both cases."
  Branch
    apply offCase
    Hint (strict := true) "Now you owe a proof of `¬ {p}`, and nothing gives you one. Press *Retry* and look at both cases."
  by_cases hp : p
  · Hint (hidden := true) "`exact {onCase} {hp}`"
    Branch
      apply onCase
      Hint (hidden := true) "`exact {hp}`"
      exact hp
    exact onCase hp
  · Hint "In this case `{hp}` says `¬ {p}`."
    Hint (hidden := true) "`exact {offCase} {hp}`"
    Branch
      apply offCase
      Hint (hidden := true) "`exact {hp}`"
      exact hp
    exact offCase hp

Conclusion "`rcases h` needs an *or* that you already have. `by_cases` needs nothing, because a classical proposition is always true or false."

NewTactic by_cases

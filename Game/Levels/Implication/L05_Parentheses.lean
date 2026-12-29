import Game.Metadata
import Game.Levels.Implication.L04_TwoInputs

World "Implication"
Level 5
Title "Where the parentheses go"

Introduction "Sometimes the input of one rule is the *output* of another. Then the inner step needs parentheses.

**Worked example.**

```
-- f : r → s
-- g : s → t
-- hr : r ⊢ t
exact g (f hr)
```

Without them, Lean reads a row from the left: `g f hr` means `(g f) hr`. That hands the rule `f` itself to `g`, and `g` wants a proof of `s`."

/-- From $p \Rightarrow q$, $q \Rightarrow r$ and $p$ follows $r$. -/
Statement (p q r : Prop) (g : q → r) (hp : p) (f : p → q) : r := by
  Hint "`{g}` gives you `{r}` once it has a proof of `{q}`. Which expression proves `{q}`?"
  Hint (hidden := true) "`exact {g} ({f} {hp})`"
  Branch
    apply g
    Hint (hidden := true) "`exact {f} {hp}`"
    exact f hp
  Branch
    have hq := f hp
    Hint (hidden := true) "`exact {g} {hq}`"
    exact g hq
  exact g (f hp)

Conclusion "Writing an input next to a rule binds more tightly than any logical operator. A row of inputs is read from the left, so everything else needs parentheses."

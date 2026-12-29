import Game.Metadata
import Game.Levels.Implication.L02_KeepFirst

World "Implication"
Level 3
Title "Use an implication"

Introduction "An implication `f : A → B` works like a function. Give it a proof of `A`, and `f a` is a proof of `B`. Write the input next to it, with a space.

**Worked example.**

```
-- rule : r → s
-- hr : r ⊢ s
exact rule hr
```"

/-- From $p \Rightarrow q$ and $p$ follows $q$. -/
Statement (p q : Prop) (f : p → q) (hp : p) : q := by
  Hint "`{f}` turns a proof of `{p}` into a proof of `{q}`. Which proof do you feed it?"
  Hint (hidden := true) "`exact {f} {hp}`"
  Branch
    apply f
    Hint "`apply` works too. Now hand in the input."
    Hint (hidden := true) "`exact {hp}`"
    exact hp
  exact f hp

Conclusion "This step is called *modus ponens*. It is the only thing you can do with an implication that you already have."

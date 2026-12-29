import Game.Metadata
import Game.Levels.Classical.L02_OneDirection

World "Classical"
Level 3
Title "Replace equals by equals"

Introduction "With `e : A ↔ B` you may replace `A` by `B` anywhere, even deep inside a formula. `rw [e]` does this in the goal, from left to right.

**Worked example.**

```
-- e : r ↔ s
-- h : s ∨ t ⊢ r ∨ t
rw [e]
-- ⊢ s ∨ t
exact h
```

`rw [e] at h` rewrites the assumption `h` instead."

/-- Equivalent propositions may replace each other. -/
Statement (p q r : Prop) (e : p ↔ q) (h : ¬ (q ∧ r)) : ¬ (p ∧ r) := by
  Hint "The goal differs from `{h}` in one letter."
  Hint (hidden := true) "`rw [{e}]`"
  Branch
    rw [← e] at h
    Hint "You changed `{h}` instead of the goal. That works too."
    Hint (hidden := true) "`exact {h}`"
    exact h
  Branch
    intro hpr
    Hint (strict := true) "This way works too. `{h}` wants a proof of `{q} ∧ {r}`."
    Hint (strict := true) (hidden := true) "`exact {h} ⟨{e}.1 {hpr}.1, {hpr}.2⟩`"
    exact h ⟨e.1 hpr.1, hpr.2⟩
  rw [e]
  Hint (hidden := true) "`exact {h}`"
  exact h

Conclusion "To replace `B` by `A`, from right to left, write `rw [← e]`. Type `\\l` and a space for the arrow."

NewTactic rw

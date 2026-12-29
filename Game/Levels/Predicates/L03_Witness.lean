import Game.Metadata
import Game.Levels.Predicates.L02_EveryReading

World "Predicates"
Level 3
Title "Prove a there-is"

Introduction "To prove `∃ x, P x`, name an object and prove that it works. `refine ⟨a, ?_⟩` offers `a`. The hole `?_` becomes your next goal.

`rfl` closes an equation whose two sides are the same, if need be after calculating.

**Worked example.**

```
-- ⊢ ∃ n : ℕ, n + 1 = 3
refine ⟨2, ?_⟩
-- ⊢ 2 + 1 = 3
rfl
```"

/-- $\exists n \in \mathbb{N} : n + 2 = 5$. -/
Statement : ∃ n : ℕ, n + 2 = 5 := by
  Hint "Which number works?"
  Hint (hidden := true) "`refine ⟨3, ?_⟩`"
  refine ⟨3, ?_⟩
  Hint (hidden := true) "`rfl`"
  rfl

Conclusion "Always name the object yourself. `constructor` would leave a `?w` in the goal, because Lean can't guess what you have in mind. If you ever see a name with a question mark there, press *Retry*."

NewTactic refine rfl

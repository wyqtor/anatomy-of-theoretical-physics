import Game.Metadata
import Game.Levels.Order.L08_ExistsUnique

World "Order"
Level 9
Title "Lean's exactly one"

Introduction "Lean has its own `∃! y, P y`. To prove it, supply three things: the object, the proof that it works, and the reason why every other object that works is equal to it.

**Worked example.**

```
-- ha : R a
-- hu : ∀ y, R y → y = a
-- ⊢ ∃! y, R y
exact ⟨a, ha, hu⟩
```

If the last part takes more than one step, leave a hole for it, as in `refine ⟨a, ha, ?_⟩`. If you have an equation the wrong way round, `h.symm` turns it."

/-- Exactly one $y$ is equal to $x$. -/
Statement logic_exactly_one {X : Type} (x : X) : ∃! y : X, x = y := by
  Hint "Which object is equal to `{x}`? The reason is `rfl`."
  Hint (hidden := true) "`refine ⟨{x}, rfl, ?_⟩`"
  refine ⟨x, rfl, ?_⟩
  Hint (hidden := true) "`intro y`"
  intro y
  Hint (hidden := true) "`intro h`"
  intro h
  Hint "You have `{x} = {y}`, and the goal is `{y} = {x}`."
  Hint (hidden := true) "`exact {h}.symm`"
  exact h.symm

NewDefinition symm

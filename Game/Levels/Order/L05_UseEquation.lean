import Game.Metadata
import Game.Levels.Order.L04_SwapFails

World "Order"
Level 5
Title "Use an equation"

Introduction "`h : x = y` says that `x` and `y` are two names for one object. `rcases h with rfl` acts on it: one of the names disappears everywhere.

**Worked example.**

```
-- h : a = b, ha : R a ⊢ R b
rcases h with rfl
-- ha : R a ⊢ R a
exact ha
```

In a `rintro`, the pattern `rfl` does the same in one step."

/-- Equal objects have the same properties. -/
Statement {X : Type} (P Q : X → Prop) (x y : X) (hP : P x) (hQ : Q y) : x = y → P y ∧ Q x := by
  Hint (hidden := true) "`rintro rfl`"
  Branch
    intro h
    Hint (hidden := true) "`rcases {h} with rfl`"
    Branch
      rw [← h]
      Hint "`rw` works as well."
      Hint (hidden := true) "`rw [← {h}] at {hQ}`, then `exact ⟨{hP}, {hQ}⟩`"
      rw [← h] at hQ
      exact ⟨hP, hQ⟩
    rcases h with rfl
  rintro rfl
  Hint (hidden := true) "`exact ⟨{hP}, {hQ}⟩`"
  exact ⟨hP, hQ⟩

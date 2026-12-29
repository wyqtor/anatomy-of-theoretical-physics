import Game.Metadata
import Game.Levels.Order.L01_QuantifierOrder

World "Order"
Level 2
Title "Choose first"

Introduction "In *For all, there is*, level 5, you found for every `x` a `y` with `x + y = x`. Now the quantifiers are swapped. You have to name one `y` before you see any `x`."

/-- $\exists y \in \mathbb{R},\ \forall x \in \mathbb{R},\ x + y = x$. -/
Statement logic_fixed_addend : ∃ y : ℝ, ∀ x : ℝ, x + y = x := by
  Hint (hidden := true) "`refine ⟨0, ?_⟩`"
  Branch
    refine ⟨1, ?_⟩
    Hint "With `x = 0` this would say `0 + 1 = 0`. Press *Retry* and choose another number."
  refine ⟨0, ?_⟩
  Hint (hidden := true) "`intro x`"
  intro x
  Hint (hidden := true) "`simp`"
  simp

Conclusion "Here the swap did no harm, because the same `y` works for every `x`. In level 4 it won't."

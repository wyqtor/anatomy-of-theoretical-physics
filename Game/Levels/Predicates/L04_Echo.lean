import Game.Metadata
import Game.Levels.Predicates.L03_Witness

World "Predicates"
Level 4
Title "The answer may depend on the question"

Introduction "First `∀`, then `∃`. Somebody gives you an `x`, and only then do you have to name your `y`."

/-- $\forall x,\ \exists y,\ x = y$. -/
Statement logic_echo (X : Type) : ∀ x : X, ∃ y : X, x = y := by
  Hint (hidden := true) "`intro x`"
  intro x
  Hint (hidden := true) "`refine ⟨{x}, ?_⟩`"
  refine ⟨x, ?_⟩
  Hint (hidden := true) "`rfl`"
  rfl

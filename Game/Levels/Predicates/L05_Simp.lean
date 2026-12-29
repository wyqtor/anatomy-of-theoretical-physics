import Game.Metadata
import Game.Levels.Predicates.L04_Echo

World "Predicates"
Level 5
Title "Let Lean do the arithmetic"

Introduction "`rfl` doesn't calculate with real numbers. `simp` simplifies with a large collection of known equations, such as `x + 0 = x` and `x + -x = 0`.

You still choose the witness yourself."

/-- $\forall x \in \mathbb{R},\ \exists y \in \mathbb{R},\ x + y = x$. -/
Statement : ∀ x : ℝ, ∃ y : ℝ, x + y = x := by
  Hint (hidden := true) "`intro x`"
  intro x
  Hint "What can you add to `{x}` without changing it?"
  Hint (hidden := true) "`refine ⟨0, ?_⟩`"
  refine ⟨0, ?_⟩
  Hint (hidden := true) "`simp`"
  simp

NewTactic simp

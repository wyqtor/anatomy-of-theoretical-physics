import Game.Metadata
import Game.Levels.Order.L03_Linarith

World "Order"
Level 4
Title "The swap that fails"

Introduction "The example from the notes. Every real number `x` has an additive inverse, but there is no single number that is the inverse of all of them."

/-- Every real number has an additive inverse, but no real number is an inverse of all of them. -/
Statement swap_fails : (∀ x : ℝ, ∃ y : ℝ, x + y = 0) ∧ ¬ ∃ y : ℝ, ∀ x : ℝ, x + y = 0 := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro x`"
    intro x
    Hint "Your answer may depend on `{x}`."
    Hint (hidden := true) "`refine ⟨-{x}, ?_⟩`"
    Branch
      refine ⟨0, ?_⟩
      Hint "That would say `{x} + 0 = 0`, which is only true for `0`. Press *Retry*."
    refine ⟨-x, ?_⟩
    Hint (hidden := true) "`simp`"
    simp
  · Hint "Suppose there is such a `y`. Take it out."
    Hint (hidden := true) "`rintro ⟨y, hy⟩`"
    Branch
      intro h
      Hint (hidden := true) "`obtain ⟨y, hy⟩ := {h}`"
      obtain ⟨y, hy⟩ := h
    rintro ⟨y, hy⟩
    Hint (strict := true) "This is the last level again."
    Hint (strict := true) (hidden := true) "`have h0 := {hy} 0`"
    have h0 := hy 0
    Hint (strict := true) (hidden := true) "`have h1 := {hy} 1`"
    have h1 := hy 1
    Hint (hidden := true) "`linarith`"
    linarith

Conclusion "Same formula, other order, other truth value."

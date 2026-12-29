import Game.Metadata

World "Quantifiers"
Level 8
Title "The swap that fails"

Introduction "Change one symbol on the right. Instead of preserving `x`, the sum must now be zero. Predict which player can still win.

You will need one arithmetic tool. `linarith` combines linear equalities and inequalities to prove a goal or find a contradiction."

/-- Every real number has an additive inverse, but no real number is an inverse of all of them. -/
Statement swap_fails : (∀ x : ℝ, ∃ y : ℝ, x + y = 0) ∧ ¬ ∃ y : ℝ, ∀ x : ℝ, x + y = 0 := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "Who moves first in this half?"
    Hint (hidden := true) "`intro x`"
    intro x
    Hint "Now your reply can depend on `{x}`."
    Hint (hidden := true) "`refine ⟨-{x}, ?_⟩`"
    Branch
      refine ⟨0, ?_⟩
      Hint "Zero preserves the input. It cannot cancel an arbitrary input. Retry the choice of witness."
    refine ⟨-x, ?_⟩
    Hint (hidden := true) "`simp`"
    simp
  · Hint "Suppose someone claims to have a universal inverse. What evidence must come with it?"
    Hint (hidden := true) "`rintro ⟨y, hy⟩`"
    Branch
      intro packed
      Hint (strict := true) "Unpack `{packed}` to name the fixed inverse and the promise it makes for every input."
      Hint (strict := true) (hidden := true) "`obtain ⟨y, hy⟩ := {packed}`"
      obtain ⟨y, hy⟩ := packed
    rintro ⟨y, hy⟩
    Hint (strict := true) "One test can always be passed. What would two different tests force?"
    Hint (strict := true) (hidden := true) "Try zero with `have h0 := {hy} 0`."
    have h0 := hy 0
    Hint (strict := true) (hidden := true) "Try the *same* witness again with `have h1 := {hy} 1`."
    have h1 := hy 1
    Hint "The two equations impose incompatible demands on one number."
    Hint (hidden := true) "`linarith`"
    linarith

Conclusion "For `x = 0` the fixed answer would have to be zero. For `x = 1` it would have to be minus one. Both tests used exactly the same `y`. Changing the order changed the truth value."

NewTactic linarith

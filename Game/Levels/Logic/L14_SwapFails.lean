import Game.Metadata

World "Logic"
Level 14
Title "The swap that fails"

Introduction "Now the other direction, with the example from the notes: additive inverses of real numbers."

/-- Every real number has an additive inverse, but no real number is an inverse of all of them. -/
Statement swap_fails : (∀ x : ℝ, ∃ y : ℝ, x + y = 0) ∧ ¬ ∃ y : ℝ, ∀ x : ℝ, x + y = 0 := by
  constructor
  · intro x
    Hint "Here the witness may depend on `{x}`. Offer it and leave its proof for later: `refine ⟨_, ?_⟩` with your number in place of `_`."
    refine ⟨-x, ?_⟩
    Hint "`simp` simplifies with a large collection of standard facts. This goal is one of them."
    simp
  · rintro ⟨y, hy⟩
    Hint "`{hy}` claims something for *every* `x`. Test it on two different numbers and compare:
    `have h0 := {hy} 0` records the first result."
    have h0 := hy 0
    have h1 := hy 1
    Hint "`linarith` finds contradictions that follow by adding and scaling equations and inequalities."
    linarith

Conclusion "`P(x, y)` is the same in both halves. Only the order of the quantifiers changed, and with it the truth value."

NewTactic refine «have» simp linarith

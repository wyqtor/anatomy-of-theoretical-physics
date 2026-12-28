import Game.Metadata

World "Quantifiers"
Level 2
Title "Choose after seeing the input"

Introduction "Imagine a game. I choose any `x`. You win if you can name a `y` equal to my choice.

A proof of `∃ y, P y` contains a *witness* and evidence that it works. Write `refine ⟨a, ?_⟩` to offer `a` and leave a new goal for the evidence. `rfl` closes an equality whose sides agree by definition."

/-- $\forall x,\ \exists y,\ x = y$. -/
Statement logic_echo (X : Type) : ∀ x : X, ∃ y : X, x = y := by
  Hint "Who gets to move first?"
  Hint (hidden := true) "`intro x`"
  intro x
  Hint "Your answer may depend on the input. What would make the equality immediate?"
  Hint (hidden := true) "`refine ⟨{x}, ?_⟩`"
  refine ⟨x, ?_⟩
  Hint (hidden := true) "`rfl`"
  rfl

Conclusion "The witness was allowed to depend on `x`. Swapping the quantifiers would force you to answer before seeing my move. On a type with two different elements, that strategy cannot win."

NewTactic refine rfl
NewDefinition rfl

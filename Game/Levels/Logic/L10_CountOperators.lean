import Game.Metadata

World "Logic"
Level 10
Title "How many operators are there?"

Introduction "An operator is determined by its truth table. A unary one has 2 rows to fill in, a binary one has 4, and
each row gets one of 2 values. In Lean, a unary operator is a function `Bool → Bool`, and `Fintype.card` counts."

/-- There are 4 unary and 16 binary logical operators. -/
Statement count_operators :
    Fintype.card (Bool → Bool) = 4 ∧ Fintype.card (Bool → Bool → Bool) = 16 := by
  Hint "Predict both numbers from the rows before you ask Lean. Then split the goal."
  constructor
  · Hint "This is a finite check. `decide` tells Lean to carry it out."
    decide
  · decide

Conclusion "`2^2 = 4` and `2^(2·2) = 16`, as the notes say."

NewTactic decide

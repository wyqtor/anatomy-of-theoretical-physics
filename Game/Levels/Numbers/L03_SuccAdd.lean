import Game.Metadata

World "Numbers"
Level 3
Title "Moving the successor"

Introduction "One more preparation before commutativity."

open Schuller Schuller.NN

/-- $S(m) + n = S(m + n)$. -/
Statement succ_add_nn (m n : NN) : S m + n = S (m + n) := by
  Hint "On which variable? Addition is defined by what happens to the *second* number."
  Branch
    induction m
    Hint (strict := true) "The base case still has an unknown second argument. You could do more induction, or Retry `induction` on the argument the addition rules inspect."
  induction n
  · rw [NN.add_zero, NN.add_zero]
  · rw [NN.add_S, NN.add_S, n_ih]

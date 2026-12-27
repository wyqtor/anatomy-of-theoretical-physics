import Game.Metadata

World "Numbers"
Level 5
Title "Addition is associative"

open Schuller Schuller.NN

/-- $(m + n) + p = m + (n + p)$. -/
Statement add_assoc_nn (m n p : NN) : (m + n) + p = m + (n + p) := by
  Hint "Three candidates for the induction. Which one do the rules like best?"
  Branch
    induction m
    Hint (strict := true) "The outer sum on the left still ends in a variable. For a shorter proof undo `induction` and split on the final summand."
  Branch
    induction n
    Hint (strict := true) "The outer sum on the left still ends in a variable. For a shorter proof undo `induction` and split on the final summand."
  induction p
  · rw [NN.add_zero, NN.add_zero]
  · rw [NN.add_S, NN.add_S, NN.add_S, n_ih]

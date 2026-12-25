import Game.Metadata

World "Numbers"
Level 5
Title "Addition is associative"

open Schuller Schuller.NN

/-- $(m + n) + p = m + (n + p)$. -/
Statement add_assoc_nn (m n p : NN) : (m + n) + p = m + (n + p) := by
  Hint "Three candidates for the induction. Which one do the rules like best?"
  induction p
  · rw [NN.add_zero, NN.add_zero]
  · rw [NN.add_S, NN.add_S, NN.add_S, n_ih]

import Game.Metadata
import Game.Levels.Numbers.L02_ZeroAdd
import Game.Levels.Numbers.L03_SuccAdd

World "Numbers"
Level 4
Title "Addition is commutative"

Introduction "The notes say *it is possible to show*. Show it."

open Schuller Schuller.NN

/-- $m + n = n + m$. -/
Statement add_comm_nn (m n : NN) : m + n = n + m := by
  induction n
  · Hint "You have proved both facts you need here."
    rw [NN.add_zero, zero_add_nn]
  · rw [NN.add_S, succ_add_nn, n_ih]

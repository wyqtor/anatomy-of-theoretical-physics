import Game.Metadata

World "Numbers"
Level 6
Title "No way back to zero"

Introduction "Why do we need more than `ℕ`? Because `m + n = 0` has no solution `n`, unless `m` is zero already."

open Schuller Schuller.NN

/-- If $m + n = 0$ in $\mathbb N$, then $m = 0$. -/
Statement no_inverses (m n : NN) (h : m + n = zero) : m = zero := by
  Hint "Is `{n}` zero or a successor? `rcases {n} with _ | k`."
  Branch
    exfalso
    Hint (strict := true) "Both numbers could be zero. Undo `exfalso`. Only the successor case of the second summand leads to a contradiction."
  rcases n with _ | k
  · exact h
  · Hint "Move the successor to the outside, and then recall that a successor is never zero: `NN.S_ne_zero`."
    rw [NN.add_S] at h
    exact absurd h (NN.S_ne_zero _)

NewTheorem Schuller.NN.S_ne_zero

import Game.Metadata

World "Numbers"
Level 2
Title "Zero from the left"

Introduction "`m + 0 = m` holds by definition. For `0 + m = m`, the notes write `Sᵐ(0) = S^{P(m)}(1) = ⋯ = m`. What do the dots stand for?"

open Schuller Schuller.NN

/-- $0 + m = m$. -/
Statement zero_add_nn (m : NN) : zero + m = m := by
  Hint "Dots are an induction in disguise: `induction {m}`."
  induction m
  · rw [NN.add_zero]
  · Hint "Get to a place where you can use the induction hypothesis."
    rw [NN.add_S, n_ih]

NewTactic induction

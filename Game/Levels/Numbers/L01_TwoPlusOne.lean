import Game.Metadata

World "Numbers"
Level 1
Title "2 + 1 and 1 + 2"

Introduction "Schuller's natural numbers are `0 := ∅` and `S(n) := {n}`. What matters for arithmetic is only that every number is either `zero` or a successor `S n`. That is the type `NN`.

Addition is `m + n := Sⁿ(m)`: apply the successor `n` times, starting at `m`. This gives two rules, `NN.add_zero : m + zero = m` and `NN.add_S : m + S n = S (m + n)`."

open Schuller Schuller.NN

/-- $2 + 1 = 3$ and $1 + 2 = 3$. -/
Statement two_plus_one : S (S zero) + S zero = S (S (S zero)) ∧ S zero + S (S zero) = S (S (S zero)) := by
  constructor
  · Hint "Use the two rules as rewriting steps."
    rw [NN.add_S, NN.add_zero]
  · Hint "Why does this one need one more step?"
    rw [NN.add_S, NN.add_S, NN.add_zero]

Conclusion "The two calculations take different paths to the same number. That `m + n = n + m` in general is not obvious from the definition at all."

NewTheorem Schuller.NN.add_zero Schuller.NN.add_S
NewDefinition Schuller.NN Schuller.NN.zero Schuller.NN.S

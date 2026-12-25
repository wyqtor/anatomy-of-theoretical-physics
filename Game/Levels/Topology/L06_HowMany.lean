import Game.Metadata

World "Topology"
Level 6
Title "How many topologies?"

Introduction "The notes have a table: there is `1` topology on a set with one point, there are `4` on a set with two points, and `29` on three points. Find the four on
`{a, b}` by hand first."

open Schuller

/-- There is exactly 1 topology on a set with one point, and there are exactly 4 on a set with two points. -/
Statement how_many :
    (Finset.univ.filter fun O : Finset (Finset (Fin 1)) => IsFinTopology O).card = 1 ∧
    (Finset.univ.filter fun O : Finset (Finset (Fin 2)) => IsFinTopology O).card = 4 := by
  constructor
  · decide
  · decide

Conclusion "Chaotic, discrete, `{∅, {a}, {a, b}}` and `{∅, {b}, {a, b}}`."

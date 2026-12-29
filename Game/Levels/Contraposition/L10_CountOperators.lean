import Game.Metadata

World "Contraposition"
Level 10
Title "How many gates are possible?"

Introduction "Take a breath and count. A binary gate has four rows, each with a choice of two outputs. Predict how many complete tables you can write.

Here we count functions on the two data values of `Bool`. `Fintype.card` counts elements of a finite type. For these closed calculations, `decide` asks Lean to check the answer."

/-- There are four unary and sixteen binary Boolean operators. -/
Statement count_operators :
    Fintype.card (Bool → Bool) = 4 ∧ Fintype.card (Bool → Bool → Bool) = 16 := by
  Hint "There are two counts to verify."
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`decide`"
    decide
  · decide

Conclusion "Two independent choices give `2² = 4` unary operators. Four give `2⁴ = 16` binary ones. Counting tells us how many functions exist. Constructing them from NAND is a separate problem."

NewTactic decide

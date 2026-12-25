import Game.Metadata

World "Constructions"
Level 8
Title "Cancelling in a pair"

Introduction "A warm-up for ordered pairs. If `{a, y} = {a, b}`, must `y` be `b`? Check the case `y = a` in your head first."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\{a, y\} = \{a, b\} \Rightarrow y = b$. -/
Statement pair_cancel {a b y : V} (h : Pair a y = Pair a b) : y = b := by
  Hint "Where does `{y}` have to be found on the right side?"
  have hy : y ∈ Pair a y := mem_Pair.2 (Or.inr rfl)
  rw [h] at hy
  rcases mem_Pair.1 hy with e | e
  · Hint "The case from the introduction: `{y} = {a}`, so the left side is `\{a, a}`. Now ask where `{b}` has to be found."
    have hb : b ∈ Pair a b := mem_Pair.2 (Or.inr rfl)
    rw [← h, e] at hb
    rw [e]
    rcases mem_Pair.1 hb with e' | e'
    · exact e'.symm
    · exact e'.symm
  · exact e

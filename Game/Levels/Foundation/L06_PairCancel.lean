import Game.Metadata
import Game.Levels.Foundation.L05_NoTwoCycle

World "Foundation"
Level 6
Title "Cancelling in a pair"

Introduction "Now for ordered pairs, and first a step that looks obvious. If `{a, y} = {a, b}`, must `y` be `b`? Yes, but there is a trap: `y` could be `a`. Then the left side is `{a, a}`, and you have to ask where `b` went.

The trick is the one from *Infinity and the numbers*, level 1: take an element that is certainly in one of the sets, and carry it over."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\{a, y\} = \{a, b\} \Rightarrow y = b$. -/
Statement pair_cancel {a b y : V} (h : Pair a y = Pair a b) : y = b := by
  Hint "Carry `{y}` over to the right side."
  Hint (strict := true) (hidden := true) "`have hy : {y} ∈ Pair {a} {y} := mem_Pair.2 (Or.inr rfl)`"
  have hy : y ∈ Pair a y := mem_Pair.2 (Or.inr rfl)
  Hint (hidden := true) "`rw [{h}] at {hy}`"
  rw [h] at hy
  Hint (strict := true) (hidden := true) "`rcases mem_Pair.1 {hy} with e | e`"
  rcases mem_Pair.1 hy with e | e
  · Hint "The trap: `{y} = {a}`. Now carry `{b}` over to the left side."
    Hint (strict := true) (hidden := true) "`have hb : {b} ∈ Pair {a} {b} := mem_Pair.2 (Or.inr rfl)`"
    have hb : b ∈ Pair a b := mem_Pair.2 (Or.inr rfl)
    Hint "From right to left, so with an arrow."
    Hint (hidden := true) "`rw [← {h}] at {hb}`"
    Branch
      rw [← h, e] at hb
      rw [e]
      rcases mem_Pair.1 hb with e' | e'
      · exact e'.symm
      · exact e'.symm
    rw [← h] at hb
    Hint (strict := true) (hidden := true) "`rcases mem_Pair.1 {hb} with e' | e'`"
    rcases mem_Pair.1 hb with e' | e'
    · Hint "Both `{y}` and `{b}` are equal to `{a}`."
      Hint (hidden := true) "`rw [{e}, {e'}]`"
      rw [e, e']
    · Hint (hidden := true) "`exact {e'}.symm`"
      exact e'.symm
  · Hint (hidden := true) "`exact {e}`"
    exact e

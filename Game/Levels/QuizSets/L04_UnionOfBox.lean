import Game.Metadata
import Game.Levels.QuizSets.L03_NotItsBox

World "QuizSets"
Level 4
Title "Problem 4"

Introduction "Put `x` in a box and take the union: you get `x` back."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\bigcup \{x\} = x$. -/
Statement (x : V) : BigUnion (Single x) = x := by
  Hint (hidden := true) "Look again at *Sets 2 · Pairs and unions*, levels 5 and 6: name the set in the middle, or take it out. The rules are now called `mem_BigUnion` and `mem_Single`."
  apply ext'
  intro z
  rw [mem_BigUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    rw [mem_Single.1 hy] at hz
    exact hz
  · intro hz
    exact ⟨x, mem_Single.2 rfl, hz⟩

import Game.Metadata
import Game.Levels.QuizSets.L02_Antisymmetric

World "QuizSets"
Level 3
Title "Problem 3"

Introduction "Nothing is its own box."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $a \neq \{a\}$. -/
Statement (a : V) : a ≠ Single a := by
  Hint (hidden := true) "Look again at *Sets 6 · Infinity and the numbers*, level 1, for how to carry an element over, and at *Sets 7 · Foundation and ordered pairs*, level 3, for the contradiction."
  intro h
  have ha : a ∈ Single a := mem_Single.2 rfl
  rw [← h] at ha
  exact no_self_member a ha

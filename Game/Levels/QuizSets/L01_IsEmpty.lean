import Game.Metadata
import Game.Levels.Products

World "QuizSets"
Level 1
Title "Problem 1"

Introduction "Nothing in it, so it is the empty set."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $x$ has no elements, then $x = \emptyset$. -/
Statement (x : V) (h : ∀ z : V, z ∉ x) : x = ∅ := by
  Hint (hidden := true) "Look again at *Sets 1 · Elements and equality*, level 4. The rule for `∅` is `not_mem_empty`."
  exact empty_sets_equal h not_mem_empty

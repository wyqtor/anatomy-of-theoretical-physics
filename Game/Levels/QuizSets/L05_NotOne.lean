import Game.Metadata
import Game.Levels.QuizSets.L04_UnionOfBox

World "QuizSets"
Level 5
Title "Problem 5"

Introduction "`1` is `{∅}`. No number of the form `S(S(a))` is `1`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\{\{a\}\} \neq \{\emptyset\}$. -/
Statement (a : V) : Single (Single a) ≠ Single ∅ := by
  Hint (hidden := true) "Look again at *Sets 6 · Infinity and the numbers*, levels 1 and 2. You can use the theorems you proved there."
  intro h
  have e := single_injective h
  exact single_ne_empty a e

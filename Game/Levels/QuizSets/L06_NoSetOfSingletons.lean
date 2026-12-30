import Game.Metadata
import Game.Levels.QuizSets.L05_NotOne

World "QuizSets"
Level 6
Title "Problem 6, a hard one"

Introduction "There is no set that contains all singletons."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- There is no set $s$ with $\{a\} \in s$ for every $a$. -/
Statement : ¬ ∃ s : V, ∀ a : V, Single a ∈ s := by
  Hint (hidden := true) "Look again at *Sets 4 · Carving out sets*, level 6. If there were such an `s`, which set would contain *everything*?"
  rintro ⟨s, hs⟩
  apply no_universe (V := V)
  refine ⟨BigUnion s, ?_⟩
  intro x
  exact mem_BigUnion.2 ⟨Single x, hs x, mem_Single.2 rfl⟩

Conclusion "That is all of Lecture 2. Whatever felt slow is worth another look in a few days."

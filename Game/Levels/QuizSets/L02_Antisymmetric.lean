import Game.Metadata
import Game.Levels.QuizSets.L01_IsEmpty

World "QuizSets"
Level 2
Title "Problem 2"

Introduction "Each is a subset of the other, only that it is said with power sets."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $x \in \mathcal P(y)$ and $y \in \mathcal P(x)$, then $x = y$. -/
Statement (x y : V) : x ∈ Power y → y ∈ Power x → x = y := by
  Hint (hidden := true) "Look again at *Sets 5 · Names and power sets*, level 2, for `mem_Power`, and at *Sets 1 · Elements and equality*, levels 2 and 3, for two inclusions."
  intro h1 h2
  rw [mem_Power] at h1 h2
  exact eq_of_subsets h1 h2

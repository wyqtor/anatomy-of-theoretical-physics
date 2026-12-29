import Game.Metadata
import Game.Levels.QuizLogic.L02_Eliminate

World "QuizLogic"
Level 3
Title "Problem 3"

Introduction "Not all passed."

/-- $\neg(\forall x,\ P(x)) \Rightarrow \exists x,\ \neg P(x)$. -/
Statement {X : Type} (P : X → Prop) : ¬ (∀ x, P x) → ∃ x, ¬ P x := by
  Hint (hidden := true) "Look again at *Logic 5 · For all, there is*, levels 9 and 11: you can't name the `x`, so argue by contradiction. You may need to do that twice."
  intro h
  by_contra hne
  apply h
  intro x
  by_contra hx
  exact hne ⟨x, hx⟩

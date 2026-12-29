import Game.Metadata
import Game.Levels.QuizLogic.L04_DeMorgan

World "QuizLogic"
Level 5
Title "Problem 5"

Introduction "Every `P` is a `Q`, and here is something that isn't a `Q`."

/-- $(\forall x,\ P(x) \Rightarrow Q(x)) \Rightarrow (\exists x,\ \neg Q(x)) \Rightarrow \exists x,\ \neg P(x)$. -/
Statement {X : Type} (P Q : X → Prop) : (∀ x, P x → Q x) → (∃ x, ¬ Q x) → ∃ x, ¬ P x := by
  Hint (hidden := true) "Look again at *Logic 5 · For all, there is*, level 6, for taking a witness out and offering it again, and at *Logic 3 · Not*, level 4, for the last step."
  rintro h ⟨x, hx⟩
  refine ⟨x, ?_⟩
  intro hp
  exact hx (h x hp)

import Game.Metadata
import Game.Levels.Order

World "QuizLogic"
Level 1
Title "Problem 1"

Introduction "Two rules, one of which must be useless."

/-- $(p \Rightarrow q) \Rightarrow (p \Rightarrow \neg q) \Rightarrow \neg p$. -/
Statement (p q : Prop) : (p → q) → (p → ¬ q) → ¬ p := by
  Hint (hidden := true) "Look again at *Logic 3 · Not*, levels 3 and 4: a *not* is an implication that ends in `False`."
  intro h k
  intro hp
  exact k hp (h hp)

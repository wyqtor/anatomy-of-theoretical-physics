import Game.Metadata
import Game.Levels.QuizLogic.L01_Clash

World "QuizLogic"
Level 2
Title "Problem 2"

Introduction "A fork, a rule and a *no*."

/-- $(p \vee q) \Rightarrow (p \Rightarrow r) \Rightarrow \neg r \Rightarrow q$. -/
Statement (p q r : Prop) : (p ∨ q) → (p → r) → ¬ r → q := by
  Hint (hidden := true) "Look again at *Logic 2 · And, or*, level 8, for the two cases, and at *Logic 3 · Not*, level 6, for the case that can't happen."
  intro h f hr
  rcases h with hp | hq
  · exact absurd (f hp) hr
  · exact hq

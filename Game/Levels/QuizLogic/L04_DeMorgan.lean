import Game.Metadata
import Game.Levels.QuizLogic.L03_NotAll

World "QuizLogic"
Level 4
Title "Problem 4"

Introduction "Neither one nor the other. This rule is named after De Morgan."

/-- $\neg(p \vee q) \Leftrightarrow \neg p \wedge \neg q$. -/
Statement (p q : Prop) : ¬ (p ∨ q) ↔ ¬ p ∧ ¬ q := by
  Hint (hidden := true) "Look again at *Logic 4 · If and only if*, level 1, for how to prove an equivalence, and at *Logic 3 · Not*, level 5, for an *or* behind a *not*."
  constructor
  · intro h
    constructor
    · intro hp
      exact h (Or.inl hp)
    · intro hq
      exact h (Or.inr hq)
  · rintro ⟨hp, hq⟩ (h | h)
    · exact hp h
    · exact hq h

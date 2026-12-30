import Game.Metadata
import Game.Levels.QuizLogic.L05_CarryBack

World "QuizLogic"
Level 6
Title "Problem 6, a hard one"

Introduction "Peirce's law. It uses nothing but *if, then*, and still you can't prove it without the law of the excluded middle."

/-- $((p \Rightarrow q) \Rightarrow p) \Rightarrow p$. -/
Statement (p q : Prop) : ((p → q) → p) → p := by
  Hint (hidden := true) "Look again at *Logic 4 · If and only if*, levels 5 to 9: assume `¬ p`, or split into the cases `p` and `¬ p`. If `p` is false, what can you say about `p → q`?"
  intro h
  by_contra hp
  apply hp
  apply h
  intro k
  exact absurd k hp

Conclusion "That is all of Lecture 1 up to the quantifiers. Whatever felt slow is worth another look in a few days."

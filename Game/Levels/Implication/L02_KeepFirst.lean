import Game.Metadata
import Game.Levels.Implication.L01_FirstTautology

World "Implication"
Level 2
Title "Two assumptions"

Introduction "Same two tactics. Read `p → q → p` as `p → (q → p)`: after the first `intro`, another arrow is waiting. Give the second assumption a new name."

/-- $p \Rightarrow (q \Rightarrow p)$. -/
Statement logic_keep_first (p q : Prop) : p → q → p := by
  Hint (hidden := true) "`intro hp`"
  Branch
    intro hp
  intro hp
  Hint "The goal is an arrow again. Assume its left side too."
  Hint (hidden := true) "`intro hq`"
  Branch
    intro hq
  intro hq
  Hint "Which assumption proves exactly the goal?"
  Hint (hidden := true) "`exact {hp}`. Hand in the proof `{hp}`, not the proposition `{p}`."
  exact hp

Conclusion "You may ignore an assumption. By the way, `intro hp hq` does both introductions in one line."

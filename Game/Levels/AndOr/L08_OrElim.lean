import Game.Metadata
import Game.Levels.AndOr.L07_OrSymm

World "AndOr"
Level 8
Title "Two roads, one goal"

Introduction "Split the cases again. This time each case has its own rule that leads to the goal."

/-- From $p \vee q$, $p \Rightarrow r$ and $q \Rightarrow r$ follows $r$. -/
Statement (p q r : Prop) (h : p ∨ q) (f : p → r) (g : q → r) : r := by
  Hint (hidden := true) "`rcases {h} with hp | hq`"
  Branch
    apply f
    Hint "You chose the first road, but `{h}` doesn't promise that it is open. Press *Retry* and split `{h}` first."
  Branch
    apply g
    Hint "You chose the second road, but `{h}` doesn't promise that it is open. Press *Retry* and split `{h}` first."
  rcases h with hp | hq
  · Branch
      apply f
      exact hp
    exact f hp
  · Hint (hidden := true) "`exact {g} {hq}`"
    Branch
      apply g
      Hint (hidden := true) "`exact {hq}`"
      exact hq
    exact g hq

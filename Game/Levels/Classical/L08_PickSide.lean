import Game.Metadata
import Game.Levels.Classical.L07_Split

World "Classical"
Level 8
Title "Pick a side in each row"

Introduction "To prove an *or*, you pick a side. Often no side is right in every row. Then split first, and pick a side in each row separately. The worked example of the last level did that.

**Your turn.** `h` tells you something about one of the two rows. In the other row you don't need it."

/-- If $\neg p \Rightarrow q$, then $p \vee q$. -/
Statement (p q : Prop) (h : ¬ p → q) : p ∨ q := by
  Hint (strict := true) "Which side holds depends on `{p}`."
  Hint (strict := true) (hidden := true) "`by_cases hp : {p}`"
  Branch
    left
    Hint (strict := true) "That is only right in the rows where `{p}` is true. Press *Retry* and use `by_cases` first."
  Branch
    right
    Hint (strict := true) "That is only right in the rows where `{q}` is true, and you can't know yet which ones these are. Press *Retry* and use `by_cases` first."
  by_cases hp : p
  · Hint "In this row `{p}` is true. Which side do you pick?"
    Hint (hidden := true) "`left`, then `exact {hp}`"
    left
    Hint (hidden := true) "`exact {hp}`"
    exact hp
  · Hint "In this row `{p}` is false, and `{h}` starts from exactly that."
    Hint (hidden := true) "`right`, then `exact {h} {hp}`"
    right
    Hint (hidden := true) "`exact {h} {hp}`"
    Branch
      apply h
      Hint (hidden := true) "`exact {hp}`"
      exact hp
    exact h hp

Conclusion "First the row, then the side. The next two levels use this again."

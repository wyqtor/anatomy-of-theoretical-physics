import Game.Metadata
import Game.Levels.Implication.L08_Apply

World "Implication"
Level 9
Title "Boss · One input, two rules"

Introduction "Everything in this world, and nothing else. All hints are hidden."

/-- $(p \Rightarrow (q \Rightarrow r)) \Rightarrow (p \Rightarrow q) \Rightarrow p \Rightarrow r$. -/
Statement (p q r : Prop) : (p → q → r) → (p → q) → p → r := by
  Hint (hidden := true) "Everything before the last arrow can be assumed (level 6). `intro f`"
  intro f
  Hint (hidden := true) "`intro g`"
  intro g
  Hint (hidden := true) "`intro hp`"
  Branch
    intro hp
  intro hp
  Hint (hidden := true) "`{f}` needs two inputs (level 4), and `{g} {hp}` is the second one (level 5). `exact {f} {hp} ({g} {hp})`"
  Branch
    have hq := g hp
    Hint (hidden := true) "`exact {f} {hp} {hq}`"
    exact f hp hq
  Branch
    apply f
    · Hint (hidden := true) "`exact {hp}`"
      exact hp
    · Hint (hidden := true) "`exact {g} {hp}`"
      exact g hp
  exact f hp (g hp)

Conclusion "Those are all the moves for arrows: assume, feed a rule, hand in. Next come *and* and *or*."

import Game.Metadata
import Game.Levels.Negation.L03_ProveNot

World "Negation"
Level 4
Title "The missing log entry"

Introduction "Whenever the detector fires (`p`), there is a log entry (`q`). There is no log entry. So the detector didn't fire.

`¬ q → ¬ p` contains two assumptions: the one before the arrow, and the one hidden in `¬ p`."

/-- $(p \Rightarrow q) \Rightarrow (\neg q \Rightarrow \neg p)$. -/
Statement logic_contra_forward (p q : Prop) (f : p → q) : ¬ q → ¬ p := by
  Hint (hidden := true) "`intro hnq`"
  Branch
    intro hnq
  intro hnq
  Hint "The goal `¬ {p}` is again an implication."
  Hint (hidden := true) "`intro hp`"
  Branch
    intro hp
  intro hp
  Hint (strict := true) "You have been here before, in level 1."
  Hint (strict := true) (hidden := true) "`exact {hnq} ({f} {hp})`"
  Branch
    have hq := f hp
    Hint (hidden := true) "`exact {hnq} {hq}`"
    exact hnq hq
  Branch
    apply hnq
    Hint (hidden := true) "`exact {f} {hp}`"
    exact f hp
  exact hnq (f hp)

Conclusion "This is one half of the contrapositive. The other half needs one more tool, which comes in the next world."

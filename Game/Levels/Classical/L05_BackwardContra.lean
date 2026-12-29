import Game.Metadata
import Game.Levels.Classical.L04_DoubleNegation

World "Classical"
Level 5
Title "The other half"

Introduction "This is the half of the contrapositive that was missing. Start with an `intro`, then argue by contradiction."

/-- $(\neg q \Rightarrow \neg p) \Rightarrow (p \Rightarrow q)$. -/
Statement logic_contra_backward (p q : Prop) (g : ¬ q → ¬ p) : p → q := by
  Hint (hidden := true) "`intro hp`"
  Branch
    intro hp
  intro hp
  Hint "`{g}` would help if you had `¬ {q}`. How do you get to assume that?"
  Hint (hidden := true) "`by_contra hnq`"
  by_contra hnq
  Hint "`{g} {hnq}` proves `¬ {p}`, and that is a rule too."
  Hint (hidden := true) "`exact {g} {hnq} {hp}`"
  Branch
    have hnp := g hnq
    Hint (hidden := true) "`exact {hnp} {hp}`"
    exact hnp hp
  Branch
    apply g
    · Hint (hidden := true) "`exact {hnq}`"
      exact hnq
    · Hint (hidden := true) "`exact {hp}`"
      exact hp
  exact g hnq hp

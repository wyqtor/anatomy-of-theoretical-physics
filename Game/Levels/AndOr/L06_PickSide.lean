import Game.Metadata
import Game.Levels.AndOr.L05_Nested

World "AndOr"
Level 6
Title "Prove an or"

Introduction "Schuller's `∨` includes the case that both sides hold. To prove `A ∨ B`, one side is enough. `left` promises a proof of `A`, `right` promises a proof of `B`.

**Worked example.**

```
-- hr : r ⊢ r ∨ s
left
-- ⊢ r
exact hr
```"

/-- $q \Rightarrow (p \vee q)$. -/
Statement logic_offer_right (p q : Prop) : q → p ∨ q := by
  Hint (hidden := true) "`intro hq`"
  Branch
    intro hq
  intro hq
  Hint "Which side can you prove?"
  Hint (hidden := true) "`right`"
  Branch
    left
    Hint "Lean let you promise `{p}`, but nothing here proves it. Press *Retry* on `left` and promise the other side."
  right
  Hint (hidden := true) "`exact {hq}`"
  exact hq

Conclusion "A legal move can still be a wrong one. `left` and `right` are the first moves you can regret. In one line, `exact Or.inr hq` does the same, and `Or.inl` is for the left side."

NewTactic left right
NewTheorem Or.inl Or.inr

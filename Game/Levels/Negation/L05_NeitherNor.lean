import Game.Metadata
import Game.Levels.Negation.L04_ForwardContra

World "Negation"
Level 5
Title "Not either"

Introduction "Prove a *not*, use a *not*, and prove an *or* on the way."

/-- $\neg(p \vee q) \Rightarrow \neg q$. -/
Statement (p q : Prop) (h : ¬ (p ∨ q)) : ¬ q := by
  Hint (hidden := true) "`intro hq`"
  Branch
    intro hq
  intro hq
  Hint "`{h}` is a rule that wants a proof of `{p} ∨ {q}`. Start from the goal."
  Hint (hidden := true) "`apply {h}`"
  Branch
    exact h (Or.inr hq)
  apply h
  Hint "Which side can you prove?"
  Hint (hidden := true) "`right`"
  Branch
    left
    Hint "Nothing here proves `{p}`. Press *Retry* on `left`."
  right
  Hint (hidden := true) "`exact {hq}`"
  exact hq

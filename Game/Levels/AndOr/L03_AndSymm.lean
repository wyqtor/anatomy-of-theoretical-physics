import Game.Metadata
import Game.Levels.AndOr.L02_RuleM

World "AndOr"
Level 3
Title "Prove an and"

Introduction "To prove `A ∧ B` you owe two proofs. `constructor` splits the goal in two. Lean shows you the first one, and the second once that is done.

**Worked example.**

```
-- hr : r, hs : s ⊢ r ∧ s
constructor
-- ⊢ r
exact hr
-- ⊢ s
exact hs
```"

/-- $(p \wedge q) \Rightarrow (q \wedge p)$. -/
Statement logic_and_swap (p q : Prop) : p ∧ q → q ∧ p := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint "First use the *and* that you have."
  Hint (hidden := true) "`obtain ⟨hp, hq⟩ := {h}`"
  Branch
    constructor
    · Hint "You split the goal first. That works too: `{h}.2` proves `{q}`."
      Hint (hidden := true) "`exact {h}.2`"
      exact h.2
    · Hint (hidden := true) "`exact {h}.1`"
      exact h.1
  obtain ⟨hp, hq⟩ := h
  Hint "Now prove the *and* in the goal."
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`exact {hq}`"
    exact hq
  · exact hp

NewTactic constructor

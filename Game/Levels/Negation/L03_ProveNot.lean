import Game.Metadata
import Game.Levels.Negation.L02_ExFalso

World "Negation"
Level 3
Title "Prove a not"

Introduction "The goal `¬ A` is the implication `A → False`. So you start with `intro`, as always, and then you look for a contradiction.

**Worked example.**

```
-- hr : r ⊢ ¬ ¬ r
intro hnr
-- hnr : ¬ r ⊢ False
exact hnr hr
```"

/-- $\neg(p \wedge \neg p)$. -/
Statement logic_no_clash (p : Prop) : ¬ (p ∧ ¬ p) := by
  Hint "Assume what stands behind the `¬`."
  Hint (hidden := true) "`intro h`"
  intro h
  Hint (hidden := true) "`obtain ⟨hp, hnp⟩ := {h}`"
  obtain ⟨hp, hnp⟩ := h
  Hint (hidden := true) "`exact {hnp} {hp}`"
  Branch
    apply hnp
    Hint (hidden := true) "`exact {hp}`"
    exact hp
  exact hnp hp

Conclusion "The notes call `q ∧ ¬ q` a *contradiction*. At the end of Lecture 1 it is the proposition that propositional logic cannot prove."

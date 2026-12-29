import Game.Metadata
import Game.Levels.Negation.L01_Clash

World "Negation"
Level 2
Title "From a contradiction, anything"

Introduction "What if your assumptions contradict each other, but the goal is something else? From `False` everything follows, so `exfalso` replaces any goal by `False`.

**Worked example.**

```
-- hr : r, hnr : ¬ r ⊢ s
exfalso
-- ⊢ False
exact hnr hr
```"

/-- $(p \wedge \neg p) \Rightarrow q$ for arbitrary $q$. -/
Statement ex_falso (p q : Prop) (h : p ∧ ¬ p) : q := by
  Hint "Take the assumption apart first."
  Hint (hidden := true) "`obtain ⟨hp, hnp⟩ := {h}`"
  Branch
    exfalso
    Hint "Good. The contradiction is still packed inside `{h}`."
    Hint (hidden := true) "`obtain ⟨hp, hnp⟩ := {h}`"
  obtain ⟨hp, hnp⟩ := h
  Hint "Nothing here speaks about `{q}`, but `{hp}` and `{hnp}` clash."
  Hint (hidden := true) "`exfalso`"
  exfalso
  Hint (hidden := true) "`exact {hnp} {hp}`"
  exact hnp hp

Conclusion "This is the *ex falso quodlibet* of the notes. In the truth table, `p ∧ ¬ p` is false in every row, so the implication is true in every row.

Lean has both steps in one: `absurd hp hnp` proves any goal."

NewTactic exfalso
NewTheorem absurd

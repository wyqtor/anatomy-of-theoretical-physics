import Game.Metadata
import Game.Levels.AndOr
import Game.Levels.Negation

World "Classical"
Level 1
Title "Prove an equivalence"

Introduction "`A ↔ B` stands for two implications. `constructor` splits it: first `A → B`, then `B → A`.

A theorem from an earlier level is a rule like any other. Give it the propositions it speaks about.

**Worked example.**

```
-- ⊢ r ∨ s ↔ s ∨ r
constructor
-- ⊢ r ∨ s → s ∨ r
exact or_swap r s
-- ⊢ s ∨ r → r ∨ s
exact or_swap s r
```

You find all your theorems in the panel on the right."

/-- $p \wedge q \Leftrightarrow q \wedge p$. -/
Statement (p q : Prop) : p ∧ q ↔ q ∧ p := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "In *And, or*, level 3, you proved exactly this and called it `logic_and_swap`. Read off the goal which proposition comes first."
    Branch
      intro h
      exact ⟨h.2, h.1⟩
    exact logic_and_swap p q
  · Hint (hidden := true) "`exact logic_and_swap {q} {p}`"
    Branch
      intro h
      Hint (hidden := true) "`exact ⟨{h}.2, {h}.1⟩`"
      exact ⟨h.2, h.1⟩
    exact logic_and_swap q p

import Game.Metadata
import Game.Levels.AndOr.L03_AndSymm

World "AndOr"
Level 4
Title "Prove an and in one line"

Introduction "The brackets that take a pair apart also build one. If `hr : r` and `hs : s`, then `⟨hr, hs⟩` proves `r ∧ s`.

`r ∧ s ∧ t` means `r ∧ (s ∧ t)`, and for such a chain Lean accepts a flat list.

**Worked example.**

```
-- hr : r, hs : s, ht : t
-- ⊢ t ∧ r ∧ s
exact ⟨ht, hr, hs⟩
```"

/-- $q \wedge (r \wedge p)$ from its three parts. -/
Statement (p q r : Prop) (hp : p) (hq : q) (hr : r) : q ∧ r ∧ p := by
  Hint "Hand in all three proofs at once, in the order of the goal."
  Hint (hidden := true) "`exact ⟨{hq}, {hr}, {hp}⟩`"
  Branch
    constructor
    · Hint (hidden := true) "`exact {hq}`"
      exact hq
    · Hint (hidden := true) "`exact ⟨{hr}, {hp}⟩`"
      exact ⟨hr, hp⟩
  exact ⟨hq, hr, hp⟩

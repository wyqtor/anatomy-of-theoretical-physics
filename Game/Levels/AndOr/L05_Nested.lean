import Game.Metadata
import Game.Levels.AndOr.L04_Brackets

World "AndOr"
Level 5
Title "An and inside an and"

Introduction "A pattern can contain a pattern. For `h : (r ∧ s) ∧ t`, the first part is itself a pair:

```
obtain ⟨⟨hr, hs⟩, ht⟩ := h
```

Put brackets in the pattern where the statement has them."

/-- $(p \wedge q) \wedge r \Rightarrow p \wedge (q \wedge r)$. -/
Statement logic_and_assoc (p q r : Prop) : (p ∧ q) ∧ r → p ∧ (q ∧ r) := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint "Take everything apart in one line."
  Hint (hidden := true) "`obtain ⟨⟨hp, hq⟩, hr⟩ := {h}`"
  Branch
    obtain ⟨hpq, hr⟩ := h
    Hint "`{hpq}` is a pair too. Take it apart as well."
    Hint (hidden := true) "`obtain ⟨hp, hq⟩ := {hpq}`"
    obtain ⟨hp, hq⟩ := hpq
  Branch
    constructor
    · Hint "You split the goal first. That works too: the first part of `{h}` is a pair, and `{p}` is its first part."
      Hint (hidden := true) "`exact {h}.1.1`"
      exact h.1.1
    · Hint (hidden := true) "`exact ⟨{h}.1.2, {h}.2⟩`"
      exact ⟨h.1.2, h.2⟩
  obtain ⟨⟨hp, hq⟩, hr⟩ := h
  Hint "Now build the new shape."
  Hint (hidden := true) "`exact ⟨{hp}, {hq}, {hr}⟩`"
  Branch
    constructor
    · Hint (hidden := true) "`exact {hp}`"
      exact hp
    · Hint (hidden := true) "`exact ⟨{hq}, {hr}⟩`"
      exact ⟨hq, hr⟩
  exact ⟨hp, hq, hr⟩

Conclusion "Nested patterns will save you a lot of typing once objects and their properties come in packs."

import Game.Metadata

World "Negation"
Level 1
Title "Use a not"

Introduction "`hnp : ¬ p` is a rule `p → False`. Feed it a proof of `p`, and you have a contradiction.

**Worked example.**

```
-- hnr : ¬ r
-- hr : r ⊢ False
exact hnr hr
```"

/-- $p$ and $\neg p$ contradict each other. -/
Statement (p q : Prop) (f : p → q) (hnq : ¬ q) (hp : p) : False := by
  Hint "`{hnq}` wants a proof of `{q}`. Can you make one?"
  Hint (hidden := true) "`exact {hnq} ({f} {hp})`"
  Branch
    have hq := f hp
    Hint (hidden := true) "`exact {hnq} {hq}`"
    exact hnq hq
  Branch
    apply hnq
    Hint (hidden := true) "`exact {f} {hp}`"
    exact f hp
  exact hnq (f hp)

Conclusion "`apply hnq` would also have worked. It turns the goal `False` into the goal `q`."

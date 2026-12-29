import Game.Metadata
import Game.Levels.Classical.L01_BothWays

World "Classical"
Level 2
Title "Use one direction"

Introduction "If you have `e : A ↔ B`, then `e.1` is the rule `A → B` and `e.2` is the rule `B → A`.

**Worked example.**

```
-- e : r ↔ s
-- hr : r ⊢ s
exact e.1 hr
```"

/-- From $p \Leftrightarrow q$, $q \Leftrightarrow r$ and $q$ follows $p \wedge r$. -/
Statement (p q r : Prop) (e : p ↔ q) (k : q ↔ r) (hq : q) : p ∧ r := by
  Hint (hidden := true) "`constructor`, or both parts at once: `exact ⟨{e}.2 {hq}, {k}.1 {hq}⟩`"
  Branch
    constructor
    · Hint "You go from right to left through `{e}`."
      Hint (hidden := true) "`exact {e}.2 {hq}`"
      exact e.2 hq
    · Hint "And from left to right through `{k}`."
      Hint (hidden := true) "`exact {k}.1 {hq}`"
      exact k.1 hq
  Branch
    obtain ⟨e1, e2⟩ := e
    Hint (strict := true) "Now both directions of the equivalence have a name. That works as well."
    Hint (strict := true) (hidden := true) "`exact ⟨{e2} {hq}, {k}.1 {hq}⟩`"
    exact ⟨e2 hq, k.1 hq⟩
  exact ⟨e.2 hq, k.1 hq⟩

Conclusion "In Lecture 2 every axiom will hand you an equivalence like `z ∈ x ↔ …`. You will use `.1` and `.2` on every page."

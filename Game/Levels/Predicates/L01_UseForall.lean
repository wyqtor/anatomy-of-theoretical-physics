import Game.Metadata
import Game.Levels.Classical

World "Predicates"
Level 1
Title "Use a for-all"

Introduction "`h : ∀ x, P x` is a rule that takes an **object**. For an object `a`, `h a` proves `P a`.

If an implication follows, the proof comes after the object.

**Worked example.**

```
-- h : ∀ x, R x → S x
-- hc : R c ⊢ S c
exact h c hc
```"

/-- A general rule, applied to one object. -/
Statement {X : Type} (P Q R : X → Prop) (h : ∀ x, P x → Q x) (k : ∀ x, Q x → R x) (a : X)
    (ha : P a) : R a := by
  Hint "Two steps, both for the object `{a}`."
  Hint (hidden := true) "`have hq := {h} {a} {ha}`"
  Branch
    apply k
    Hint (hidden := true) "`exact {h} {a} {ha}`"
    exact h a ha
  Branch
    exact k a (h a ha)
  have hq := h a ha
  Hint (hidden := true) "`exact {k} {a} {hq}`"
  Branch
    apply k
    Hint (hidden := true) "`exact {hq}`"
    exact hq
  exact k a hq

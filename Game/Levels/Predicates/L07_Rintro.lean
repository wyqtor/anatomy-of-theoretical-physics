import Game.Metadata
import Game.Levels.Predicates.L06_CarryWitness

World "Predicates"
Level 7
Title "Introduce and unpack at once"

Introduction "An `intro` followed by an `obtain` is so common that it has a name: `rintro`. Its patterns are the ones you know. An *or* is written with a bar, in parentheses.

**Worked example.**

```
-- ⊢ (∃ x, R x) → s
rintro ⟨a, ha⟩
-- a : X, ha : R a ⊢ s
```

```
-- ⊢ r ∨ t → s
rintro (hr | ht)
-- two cases
```"

/-- $(\exists x,\ P(x) \vee Q(x)) \Rightarrow (\exists x,\ P(x)) \vee (\exists x,\ Q(x))$. -/
Statement {X : Type} (P Q : X → Prop) : (∃ x, P x ∨ Q x) → (∃ x, P x) ∨ (∃ x, Q x) := by
  Hint "An *or* inside a *there-is*. One pattern can take care of both."
  Hint (hidden := true) "`rintro ⟨a, (hp | hq)⟩`"
  Branch
    intro h
    Hint (hidden := true) "`obtain ⟨a, ha⟩ := {h}`"
    obtain ⟨a, ha⟩ := h
    rcases ha with hp | hq
  Branch
    rintro ⟨a, ha⟩
    Hint (hidden := true) "`rcases {ha} with hp | hq`"
    rcases ha with hp | hq
  rintro ⟨a, (hp | hq)⟩
  · Hint "Promise a side, then offer `{a}`."
    Hint (hidden := true) "`left`, then `exact ⟨{a}, {hp}⟩`"
    left
    exact ⟨a, hp⟩
  · Hint (hidden := true) "`right`, then `exact ⟨{a}, {hq}⟩`"
    right
    Hint (hidden := true) "`exact ⟨{a}, {hq}⟩`"
    exact ⟨a, hq⟩

NewTactic rintro

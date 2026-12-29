import Game.Metadata
import Game.Levels.Predicates.L05_Simp

World "Predicates"
Level 6
Title "Use a there-is"

Introduction "If you *have* `h : ∃ x, P x`, take the object out, together with what you know about it. It is the same `obtain` as for an *and*.

**Worked example.**

```
-- h : ∃ x, R x ∧ S x ⊢ ∃ x, R x
obtain ⟨a, ha⟩ := h
-- a : X, ha : R a ∧ S a
refine ⟨a, ?_⟩
-- ⊢ R a
exact ha.1
```"

/-- $(\exists x,\ P(x)) \Rightarrow (\exists x,\ Q(x))$ given $\forall x,\ P(x) \Rightarrow Q(x)$. -/
Statement logic_carry {X : Type} (P Q : X → Prop) (step : ∀ x, P x → Q x) : (∃ x, P x) → ∃ x, Q x := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint "Take the object out before you offer one."
  Hint (hidden := true) "`obtain ⟨a, ha⟩ := {h}`"
  obtain ⟨a, ha⟩ := h
  Hint (hidden := true) "`refine ⟨{a}, ?_⟩`"
  refine ⟨a, ?_⟩
  Hint (hidden := true) "`exact {step} {a} {ha}`"
  exact step a ha

Conclusion "You know nothing about `a` except `ha`. In one line, the last two steps are `exact ⟨a, step a ha⟩`."

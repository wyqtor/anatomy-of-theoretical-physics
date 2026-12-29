import Game.Metadata
import Game.Levels.Predicates.L01_UseForall

World "Predicates"
Level 2
Title "Prove a for-all"

Introduction "To prove `∀ x, P x`, take an object about which you know nothing. `intro x` does that. What you then prove holds for every object, because you used nothing special about this one.

**Worked example.**

```
-- h : ∀ x, R x ∧ S x ⊢ ∀ x, R x
intro x
-- x : X ⊢ R x
exact (h x).1
```"

/-- If every $x$ satisfies $P$ and $P(x)$ always implies $Q(x)$, every $x$ satisfies $Q$. -/
Statement logic_every {X : Type} (P Q : X → Prop) (h : ∀ x, P x) (step : ∀ x, P x → Q x) : ∀ x, Q x := by
  Hint (hidden := true) "`intro x`"
  intro x
  Hint "Now use the two rules, both for `{x}`."
  Hint (hidden := true) "`exact {step} {x} ({h} {x})`"
  Branch
    apply step
    Hint (hidden := true) "`exact {h} {x}`"
    exact h x
  Branch
    have hx := h x
    Hint (hidden := true) "`exact {step} {x} {hx}`"
    exact step x hx
  exact step x (h x)

Conclusion "`step x (h x)`: first the object, then the proof about it. The proof needs parentheses, the object doesn't."

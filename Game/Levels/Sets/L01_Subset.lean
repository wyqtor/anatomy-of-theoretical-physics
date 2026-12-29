import Game.Metadata
import Game.Levels.Order

World "Sets"
Level 1
Title "What a subset is"

Introduction "`x ⊆ y` is short for `∀ a, a ∈ x → a ∈ y`. So you know already how to handle it:

- To **use** `h : x ⊆ y`, give it an element and the proof that it lies in `x`: `h a ha` proves `a ∈ y`.
- To **prove** `x ⊆ y`, take any element: `intro a ha`.

**Worked example.**

```
-- h : x ⊆ y, hx : ∀ a, a ∈ x ⊢ ∀ a, a ∈ y
intro a
exact h a (hx a)
```"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $x \subseteq y$ and $y \subseteq z$ imply $x \subseteq z$. -/
Statement (x y z : V) (h1 : x ⊆ y) (h2 : y ⊆ z) : x ⊆ z := by
  Hint "Behind `⊆` stands a *for all* and an *if, then*."
  Hint (hidden := true) "`intro a ha`"
  Branch
    intro a
    Hint (hidden := true) "`intro ha`"
    intro ha
  intro a ha
  Hint (hidden := true) "`exact {h2} {a} ({h1} {a} {ha})`"
  Branch
    have hy := h1 a ha
    Hint (hidden := true) "`exact {h2} {a} {hy}`"
    exact h2 a hy
  Branch
    apply h2
    Hint (hidden := true) "`exact {h1} {a} {ha}`"
    exact h1 a ha
  exact h2 a (h1 a ha)

NewDefinition SchullerZF

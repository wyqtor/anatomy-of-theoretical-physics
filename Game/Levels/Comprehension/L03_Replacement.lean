import Game.Metadata
import Game.Levels.Comprehension.L02_Russell

World "Comprehension"
Level 3
Title "The axiom of replacement"

Introduction "Take a set `m`, and replace each of its elements by something else. The results form a set again. That is the axiom of replacement.

*Replace* is described by a relation `R x y`: `x` is replaced by `y`. Every `x` must have exactly one replacement, `hR : ∀ x, ∃! y, R x y`. Then

```
obtain ⟨i, hi⟩ := replacement' R hR m
-- hi : ∀ y, y ∈ i ↔ ∃ x, x ∈ m ∧ R x y
```

The set `i` is called the **image** of `m`. Its rule looks like the one of a union: name the element that `y` comes from."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $a \in m$ is replaced by $b$, some set contains $b$ and otherwise only replacements. -/
Statement (R : V → V → Prop) (hR : ∀ x : V, ∃! y : V, R x y) (m a b : V) (ha : a ∈ m) (hab : R a b) :
    ∃ i : V, b ∈ i ∧ ∀ y : V, y ∈ i → ∃ x : V, x ∈ m ∧ R x y := by
  Hint (strict := true) (hidden := true) "`obtain ⟨i, hi⟩ := replacement' {R} {hR} {m}`"
  obtain ⟨i, hi⟩ := replacement' R hR m
  Hint (hidden := true) "`refine ⟨{i}, ?_, ?_⟩`"
  refine ⟨i, ?_, ?_⟩
  · Hint "Use the rule from right to left. Where does `{b}` come from?"
    Hint (hidden := true) "`exact ({hi} {b}).2 ⟨{a}, {ha}, {hab}⟩`"
    exact (hi b).2 ⟨a, ha, hab⟩
  · Hint (hidden := true) "`intro y`"
    intro y
    Hint "This is one direction of the rule."
    Hint (hidden := true) "`exact ({hi} {y}).1`"
    Branch
      Branch
        intro hy
      intro hy
      Hint (hidden := true) "`exact ({hi} {y}).1 {hy}`"
      exact (hi y).1 hy
    exact (hi y).1

NewTheorem SchullerZF.replacement'

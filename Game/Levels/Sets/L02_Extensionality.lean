import Game.Metadata
import Game.Levels.Sets.L01_Subset

World "Sets"
Level 2
Title "The first axiom: same elements, same set"

Introduction "The axiom `ext'` says: if two sets have the same elements, they are equal. In other words, a set *is* nothing but its elements.

`apply ext'` turns the goal `x = y` into `∀ z, z ∈ x ↔ z ∈ y`.

**Worked example.**

```
-- h : ∀ z, z ∈ y ↔ z ∈ x ⊢ x = y
apply ext'
intro z
exact (h z).symm
```"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $x \subseteq y$ and $y \subseteq x$, then $x = y$. -/
Statement eq_of_subsets {x y : V} (h1 : x ⊆ y) (h2 : y ⊆ x) : x = y := by
  Hint (hidden := true) "`apply ext'`"
  apply ext'
  Hint (hidden := true) "`intro z`"
  intro z
  Hint (hidden := true) "`constructor`"
  Branch
    exact ⟨h1 z, h2 z⟩
  constructor
  · Hint "This is what `{h1}` says about `{z}`."
    Branch
      Branch
        intro hz
      intro hz
      exact h1 z hz
    exact h1 z
  · Hint (hidden := true) "`exact {h2} {z}`"
    Branch
      Branch
        intro hz
      intro hz
      Hint (hidden := true) "`exact {h2} {z} {hz}`"
      exact h2 z hz
    exact h2 z

NewTheorem SchullerZF.ext'

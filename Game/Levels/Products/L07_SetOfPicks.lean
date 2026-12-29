import Game.Metadata
import Game.Levels.Products.L06_NotesTooSmall

World "Products"
Level 7
Title "The set of picks"

Introduction "Now to choice. Suppose somebody has already picked one element from each member `a` of `x`. The picks are given by a function `c`, and `c a h` is the pick from `a`. It also takes `h : a ∈ x`, because one only picks from members of `x`.

Do the picks form a set? They all lie in `BigUnion x`, so you can carve them out:

```
obtain ⟨s, hs⟩ := comprehension (fun z => ∃ a, ∃ h : a ∈ x, z = c a h) (BigUnion x)
```"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $c$ picks an element from each $a \in x$, the picks form a set. -/
Statement picks_exist (x : V) (c : ∀ a : V, a ∈ x → V) (hc : ∀ (a : V) (h : a ∈ x), c a h ∈ a) :
    ∃ s : V, ∀ z : V, z ∈ s ↔ ∃ a, ∃ h : a ∈ x, z = c a h := by
  Hint (strict := true) (hidden := true) "`obtain ⟨s, hs⟩ := comprehension (fun z => ∃ a, ∃ h : a ∈ {x}, z = {c} a h) (BigUnion {x})`"
  obtain ⟨s, hs⟩ := comprehension (fun z => ∃ a, ∃ h : a ∈ x, z = c a h) (BigUnion x)
  Hint (hidden := true) "`refine ⟨{s}, ?_⟩`"
  refine ⟨s, ?_⟩
  Hint (hidden := true) "`intro z`"
  intro z
  Hint (hidden := true) "`rw [{hs} {z}]`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [hs z]
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro h`, then `exact h.2`"
    intro h
    Hint (hidden := true) "`exact {h}.2`"
    exact h.2
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "`refine ⟨?_, {h}⟩`"
    refine ⟨?_, h⟩
    Hint "Whose pick is `{z}`?"
    Hint (hidden := true) "`obtain ⟨a, ha, e⟩ := {h}`"
    obtain ⟨a, ha, e⟩ := h
    Hint (hidden := true) "`rw [{e}]`"
    rw [e]
    Hint (hidden := true) "`exact mem_BigUnion.2 ⟨{a}, {ha}, {hc} {a} {ha}⟩`"
    exact mem_BigUnion.2 ⟨a, ha, hc a ha⟩

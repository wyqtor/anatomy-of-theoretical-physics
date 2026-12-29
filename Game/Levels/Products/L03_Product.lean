import Game.Metadata
import Game.Levels.Products.L02_Container

World "Products"
Level 3
Title "The Cartesian product"

Introduction "Now `(a, b)` is a subset of `U ∪ P(U)`, so it is an *element* of `P(U ∪ P(U))`. That is the set to carve from. The line is long, so here it is to copy:

```
obtain ⟨p, hp⟩ := comprehension (fun z => ∃ a b : V, a ∈ x ∧ b ∈ y ∧ z = OPair a b) (Power (BigUnion (Pair U (Power U))))
```

`U` can be any set that contains the elements of `x` and of `y`, for example `⋃ {x, y}`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $x \times y$ is a set. -/
Statement product_exists (x y U : V) (hx : x ⊆ U) (hy : y ⊆ U) :
    ∃ p : V, ∀ z : V, z ∈ p ↔ ∃ a b : V, a ∈ x ∧ b ∈ y ∧ z = OPair a b := by
  Hint (strict := true) (hidden := true) "`obtain ⟨p, hp⟩ := comprehension (fun z => ∃ a b : V, a ∈ {x} ∧ b ∈ {y} ∧ z = OPair a b) (Power (BigUnion (Pair {U} (Power {U}))))`"
  Branch
    refine ⟨U, ?_⟩
    Hint (strict := true) "`{U}` contains the coordinates, not the pairs. Press *Retry* and carve."
  obtain ⟨p, hp⟩ := comprehension (fun z => ∃ a b : V, a ∈ x ∧ b ∈ y ∧ z = OPair a b)
    (Power (BigUnion (Pair U (Power U))))
  Hint (hidden := true) "`refine ⟨{p}, ?_⟩`"
  refine ⟨p, ?_⟩
  Hint (hidden := true) "`intro z`"
  intro z
  Hint (hidden := true) "`rw [{hp} {z}]`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [hp z]
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro h`, then `exact h.2`"
    intro h
    Hint (hidden := true) "`exact {h}.2`"
    exact h.2
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint "One half is `{h}` itself. The other half says that the pair lies in the set you carve from."
    Hint (hidden := true) "`refine ⟨?_, {h}⟩`"
    refine ⟨?_, h⟩
    Hint (hidden := true) "`obtain ⟨a, b, ha, hb, e⟩ := {h}`"
    obtain ⟨a, b, ha, hb, e⟩ := h
    Hint (hidden := true) "`rw [{e}, mem_Power]`"
    rw [e, mem_Power]
    Hint "That was the last level. It wants `{a}` and `{b}` to be elements of `{U}`."
    Hint (hidden := true) "`exact opair_subset ({hx} {a} {ha}) ({hy} {b} {hb})`"
    exact opair_subset (hx a ha) (hy b hb)

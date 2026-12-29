import Game.Metadata
import Game.Levels.Pairs.L03_PairSymm

World "Pairs"
Level 4
Title "A set with one element"

Introduction "Now make a set yourself. The axiom is `pair' x y`:

```
obtain ⟨p, hp⟩ := pair' x y
-- hp : ∀ z, z ∈ p ↔ (z = x ∨ z = y)
```

There is no axiom for `{a}`. You don't need one, because nobody forbids you to pair `a` with itself."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- For every $a$ there is a set whose only element is $a$. -/
Statement singleton_exists (a : V) : ∃ s : V, ∀ z : V, z ∈ s ↔ z = a := by
  Hint (strict := true) (hidden := true) "`obtain ⟨p, hp⟩ := pair' {a} {a}`"
  obtain ⟨p, hp⟩ := pair' a a
  Hint (hidden := true) "`refine ⟨{p}, ?_⟩`"
  refine ⟨p, ?_⟩
  Hint (hidden := true) "`intro z`"
  intro z
  Hint (hidden := true) "`constructor`"
  Branch
    rw [hp z]
    Hint (hidden := true) "`constructor`"
    constructor
    · Hint (hidden := true) "`rintro (h | h)`"
      rintro (h | h)
      · exact h
      · exact h
    · Hint (hidden := true) "`intro h`"
      intro h
      Hint (hidden := true) "`exact Or.inl {h}`"
      exact Or.inl h
  constructor
  · Hint (hidden := true) "`intro hz`"
    Branch
      intro hz
    intro hz
    Hint "Two cases, but they say the same."
    Hint (strict := true) (hidden := true) "`rcases ({hp} {z}).1 {hz} with h | h`"
    rcases (hp z).1 hz with h | h
    · exact h
    · Hint (hidden := true) "`exact {h}`"
      exact h
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "`exact ({hp} {z}).2 (Or.inl {h})`"
    exact (hp z).2 (Or.inl h)

NewTheorem SchullerZF.pair'

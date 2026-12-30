import Game.Metadata
import Game.Levels.Pairs.L08_BinaryUnion

World "Pairs"
Level 9
Title "Boss · Three objects, one set"

Introduction "The notes build `{a, b, c}` as `⋃ {{a, b}, {c}}`, which is `{a, b} ∪ {c}`. You have made all the parts by now."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- For all $a, b, c$ there is a set whose elements are exactly $a$, $b$ and $c$. -/
Statement three_elements (a b c : V) : ∃ s : V, ∀ z : V, z ∈ s ↔ z = a ∨ z = b ∨ z = c := by
  Hint (strict := true) (hidden := true) "First the pair of `{a}` and `{b}` (level 4). `obtain ⟨p, hp⟩ := pair' {a} {b}`"
  obtain ⟨p, hp⟩ := pair' a b
  Branch
    refine ⟨p, ?_⟩
    Hint (strict := true) "That pair contains the first two objects. The third could be different from both. Press *Retry* and make a set for the third one."
  Hint (strict := true) (hidden := true) "Then a set for `{c}` alone. `obtain ⟨q, hq⟩ := singleton_exists {c}`"
  Branch
    obtain ⟨q, hq⟩ := pair' c c
    Hint (hidden := true) "`obtain ⟨u, hu⟩ := binary_union {p} {q}`"
    obtain ⟨u, hu⟩ := binary_union p q
    Hint (hidden := true) "`refine ⟨{u}, ?_⟩`"
    refine ⟨u, ?_⟩
    Hint (hidden := true) "`intro z`"
    intro z
    Hint (hidden := true) "`rw [{hu} {z}, {hp} {z}, {hq} {z}]`"
    Branch
      constructor
      Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
    rw [hu z, hp z, hq z]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
  obtain ⟨q, hq⟩ := singleton_exists c
  Hint (strict := true) (hidden := true) "Join the two (level 8). `obtain ⟨u, hu⟩ := binary_union {p} {q}`"
  obtain ⟨u, hu⟩ := binary_union p q
  Hint (hidden := true) "`refine ⟨{u}, ?_⟩`"
  refine ⟨u, ?_⟩
  Hint (hidden := true) "`intro z`"
  intro z
  Hint (hidden := true) "Replace every membership by its condition. `rw [{hu} {z}, {hp} {z}, {hq} {z}]`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [hu z, hp z, hq z]
  Hint (hidden := true) "Only logic is left. `constructor`"
  constructor
  · Hint (hidden := true) "Three cases, with parentheses where the statement has them. `rintro ((h | h) | h)`"
    Branch
      intro h
      Hint (hidden := true) "`rcases {h} with (h | h) | h`"
      rcases h with (h | h) | h
    rintro ((h | h) | h)
    · Hint (hidden := true) "`exact Or.inl {h}`"
      exact Or.inl h
    · Hint (hidden := true) "`exact Or.inr (Or.inl {h})`"
      exact Or.inr (Or.inl h)
    · Hint (hidden := true) "`exact Or.inr (Or.inr {h})`"
      exact Or.inr (Or.inr h)
  · Hint (hidden := true) "`rintro (h | h | h)`"
    Branch
      intro h
      Hint (hidden := true) "`rcases {h} with h | h | h`"
      rcases h with h | h | h
    rintro (h | h | h)
    · Hint (hidden := true) "`exact Or.inl (Or.inl {h})`"
      exact Or.inl (Or.inl h)
    · Hint (hidden := true) "`exact Or.inl (Or.inr {h})`"
      exact Or.inl (Or.inr h)
    · Hint (hidden := true) "`exact Or.inr {h}`"
      exact Or.inr h

Conclusion "Does this set have three elements? Only if `a`, `b` and `c` are all different. Nobody said so, and the theorem doesn't need it: if `a = b`, then `{a, b, c}` is the same set as `{a, c}`.

Continue like this and you get `{a₁, …, a_N}` for every `N`, which is the recursive definition in the notes."

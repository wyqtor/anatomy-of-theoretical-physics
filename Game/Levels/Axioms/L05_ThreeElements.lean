import Game.Metadata

World "Axioms"
Level 5
Title "A set with three elements"

Introduction "The pair-set axiom gives you `{a, b}`, and `{c}` as the pair of `c` with itself. Neither has three elements. Which further axiom
gets you to `{a, b, c}`?"

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- For all $a, b, c$ there is a set whose elements are exactly $a$, $b$ and $c$. -/
Statement three_elements (a b c : V) : ∃ s : V, ∀ z : V, z ∈ s ↔ z = a ∨ z = b ∨ z = c := by
  Hint "Plan as in the notes: `\{a, b, c} := ⋃ \{\{a, b}, \{c}}`. That takes the pair axiom three times and the union axiom once.
  `obtain ⟨p, hp⟩ := pair' {a} {b}` is the first step."
  obtain ⟨p, hp⟩ := pair' a b
  Branch
    refine ⟨p, ?_⟩
    Hint (strict := true) "That pair contains the first two objects. The third could be different from both. Retry `refine` and build a singleton for the third object."
  obtain ⟨q, hq⟩ := pair' c c
  obtain ⟨r, hr⟩ := pair' p q
  Hint "Now the union of `{r}`."
  obtain ⟨u, hu⟩ := union' r
  refine ⟨u, ?_⟩
  intro z
  rw [hu z]
  constructor
  · Hint "An element of the union lies in some `y ∈ {r}`. Which sets can that `y` be?"
    Branch
      intro packed
      Hint (strict := true) "Which member of the family contains the point? Unpack `{packed}` to find it and both membership proofs."
      Hint (strict := true) (hidden := true) "`obtain ⟨y, hy, hz⟩ := {packed}`"
      obtain ⟨y, hy, hz⟩ := packed
    rintro ⟨y, hy, hz⟩
    rcases (hr y).1 hy with rfl | rfl
    · rcases (hp z).1 hz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · Hint "`{hq} {z}` says `{z} = {c} ∨ {z} = {c}`."
      rcases (hq z).1 hz with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inr h)
  · Hint "In each of the three cases, say *which* of the two sets in `{r}` contains `{z}`."
    Branch
      intro packed
      Hint (strict := true) "Split `{packed}` into three cases, one for each possible element."
      Hint (strict := true) (hidden := true) "`rcases {packed} with h | h | h`"
      rcases packed with h | h | h
    rintro (h | h | h)
    · exact ⟨p, (hr p).2 (Or.inl rfl), (hp z).2 (Or.inl h)⟩
    · exact ⟨p, (hr p).2 (Or.inl rfl), (hp z).2 (Or.inr h)⟩
    · exact ⟨q, (hr q).2 (Or.inr rfl), (hq z).2 (Or.inl h)⟩

Conclusion "Continue like this and you get `{a₁, …, a_N}` for every `N`, which is the recursive definition in the notes."

NewTheorem SchullerZF.pair' SchullerZF.union'

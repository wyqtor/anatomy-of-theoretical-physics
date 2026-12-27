import Game.Metadata

World "Constructions"
Level 11
Title "A mistake in the notes"

Introduction "The notes claim `x × y ⊆ P(P(⋃ {x, y}))` for the pair `(a, b) := {a, {a, b}}`. You just needed a different set. Were you clumsy, or are the notes
wrong?

If `(a, b)` were an element of `P(P(U))`, then `a` would be a *subset* of `U`. But `a` is only an *element* of `U`. Turn this into a counterexample."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- There are $a \in x$ and $b \in y$ with $(a, b) \notin \mathcal P(\mathcal P(\bigcup\{x, y\}))$. -/
Statement notes_container_too_small : ∃ x y a b : V, a ∈ x ∧ b ∈ y ∧
    OPair a b ∉ Power (Power (BigUnion (Pair x y))) := by
  Hint "You need an `a` with an element that is not in `⋃ \{x, y}`. Try `a = b = \{∅}` and `x = y = \{a}`."
  Hint (hidden := true) "`refine ⟨Single (Single ∅), Single (Single ∅), Single ∅, Single ∅, mem_Single.2 rfl, mem_Single.2 rfl, ?_⟩`"
  Branch
    refine ⟨∅, ?_⟩
    Hint (strict := true) "An empty first set leaves you no first coordinate. Retry `refine` with a singleton. Give its element a member that can escape the proposed bound."
  refine ⟨Single (Single ∅), Single (Single ∅), Single ∅, Single ∅,
    mem_Single.2 rfl, mem_Single.2 rfl, ?_⟩
  intro h
  Hint "Unwrap one power set at a time: `rw [mem_Power] at {h}`, then apply `{h}` to the element `Single ∅` of the pair."
  rw [mem_Power] at h
  have h1 := h (Single ∅) (mem_OPair.2 (Or.inl rfl))
  rw [mem_Power] at h1
  have h2 := h1 ∅ (mem_Single.2 rfl)
  Hint "So `∅` would have to lie in `x` or in `y`, both of which are `\{\{∅}}`."
  obtain ⟨c, hc, h3⟩ := mem_BigUnion.1 h2
  have h4 : (∅ : V) ∈ Single ∅ := mem_Single.2 rfl
  rcases mem_Pair.1 hc with e | e
  · rw [e, mem_Single] at h3
    Hint "`{h3}` says `∅ = \{∅}`. You know better."
    rw [← h3] at h4
    exact not_mem_empty ∅ h4
  · rw [e, mem_Single] at h3
    rw [← h3] at h4
    exact not_mem_empty ∅ h4

Conclusion "The notes are wrong here. With `(a, b) := {{a}, {a, b}}` their inclusion is correct: then both elements of the pair are subsets of `U`."

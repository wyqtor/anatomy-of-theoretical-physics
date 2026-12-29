import Game.Metadata
import Game.Levels.Products.L05_WrongBox

World "Products"
Level 6
Title "Boss · A mistake in the notes"

Introduction "The notes claim `x × y ⊆ P(P(⋃ {x, y}))`. By level 4, every `a ∈ x` would then have to be a *subset* of `⋃ {x, y}`. But `a` is only an *element* of it.

A counterexample needs an `a` with something inside that doesn't lie in `⋃ {x, y}`. Take `a = b = {∅}` and `x = y = {{∅}}`:

```
refine ⟨Single (Single ∅), Single (Single ∅), Single ∅, Single ∅, ?_, ?_, ?_⟩
```"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- There are $a \in x$ and $b \in y$ with $(a, b) \notin \mathcal P(\mathcal P(\bigcup\{x, y\}))$. -/
Statement notes_container_too_small : ∃ x y a b : V, a ∈ x ∧ b ∈ y ∧
    OPair a b ∉ Power (Power (BigUnion (Pair x y))) := by
  Hint (hidden := true) "`refine ⟨Single (Single ∅), Single (Single ∅), Single ∅, Single ∅, ?_, ?_, ?_⟩`"
  Branch
    refine ⟨∅, ?_⟩
    Hint (strict := true) "Then there is no `a ∈ x` at all. Press *Retry* and copy the line."
  Branch
    refine ⟨Single (Single ∅), Single (Single ∅), Single ∅, Single ∅,
      mem_Single.2 rfl, mem_Single.2 rfl, ?_⟩
  refine ⟨Single (Single ∅), Single (Single ∅), Single ∅, Single ∅, ?_, ?_, ?_⟩
  · exact mem_Single.2 rfl
  · Hint (hidden := true) "`exact mem_Single.2 rfl`"
    exact mem_Single.2 rfl
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (strict := true) (hidden := true) "The first element would be a subset (level 4). `have h1 := first_subset {h}`"
    have h1 := first_subset h
    Hint (strict := true) (hidden := true) "Its element `∅` would then lie in the union. `have h2 := {h1} ∅ (mem_Single.2 rfl)`"
    have h2 := h1 ∅ (mem_Single.2 rfl)
    Hint (strict := true) (hidden := true) "In which member of the union? `obtain ⟨c, hc, hz⟩ := mem_BigUnion.1 {h2}`"
    obtain ⟨c, hc, hz⟩ := mem_BigUnion.1 h2
    Hint (strict := true) (hidden := true) "There are two, and they are the same. `rcases mem_Pair.1 {hc} with e | e`"
    rcases mem_Pair.1 hc with e | e
    · rw [e] at hz
      Hint (hidden := true) "The last level. `exact empty_not_in_box {hz}`"
      exact empty_not_in_box hz
    · Hint (hidden := true) "`rw [{e}] at {hz}`"
      rw [e] at hz
      exact empty_not_in_box hz

Conclusion "The notes are wrong here. With `(a, b) := {{a}, {a, b}}` their inclusion is correct: then both elements of the pair are subsets of `U`."

import Game.Metadata

World "Axioms"
Level 2
Title "Equal means included both ways"

Introduction "The notes *define* `x = y` as `(x ⊆ y) ∧ (y ⊆ x)`. Lean already has an equality of its own, so here the definition becomes a
theorem. `x ⊆ y` abbreviates `∀ a, a ∈ x → a ∈ y`."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $x = y \Leftrightarrow (x \subseteq y) \wedge (y \subseteq x)$. -/
Statement eq_iff_subset (x y : V) : x = y ↔ x ⊆ y ∧ y ⊆ x := by
  constructor
  · Hint "`rintro rfl` uses the equation right away: `{y}` disappears and only one set is left."
    Branch
      intro packed
      Hint (strict := true) "Use the equality in `{packed}` to replace one set by the other."
      Hint (strict := true) (hidden := true) "`rcases {packed} with rfl`"
      rcases packed with rfl
    rintro rfl
    exact ⟨fun a ha => ha, fun a ha => ha⟩
  · Branch
      intro packed
      Hint (strict := true) "Unpack `{packed}` into the two directions of inclusion."
      Hint (strict := true) (hidden := true) "`obtain ⟨h1, h2⟩ := {packed}`"
      obtain ⟨h1, h2⟩ := packed
    rintro ⟨h1, h2⟩
    Hint "Compare the two sets element by element."
    apply ext'
    intro z
    Hint "An inclusion is a function: `{h1} {z}` turns `{z} ∈ {x}` into `{z} ∈ {y}`."
    exact ⟨h1 z, h2 z⟩

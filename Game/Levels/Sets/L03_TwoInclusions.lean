import Game.Metadata
import Game.Levels.Sets.L02_Extensionality

World "Sets"
Level 3
Title "Equal means included both ways"

Introduction "The notes *define* `x = y` as `(x ⊆ y) ∧ (y ⊆ x)`. Lean already has an equality of its own, so here the definition becomes a theorem.

One half is the last level, `eq_of_subsets`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $x = y \Leftrightarrow (x \subseteq y) \wedge (y \subseteq x)$. -/
Statement eq_iff_subset (x y : V) : x = y ↔ x ⊆ y ∧ y ⊆ x := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "Use the equation at once, so that only one set is left."
    Hint (hidden := true) "`rintro rfl`"
    Branch
      intro h
      Hint (hidden := true) "`rcases {h} with rfl`"
      rcases h with rfl
    rintro rfl
    Hint (hidden := true) "`constructor`"
    constructor
    · Branch
        intro a
        intro ha
      intro a ha
      exact ha
    · Hint (hidden := true) "`intro a ha`, then `exact ha`"
      Branch
        intro a
        Hint (hidden := true) "`intro ha`"
        intro ha
      intro a ha
      Hint (hidden := true) "`exact {ha}`"
      exact ha
  · Hint (hidden := true) "`rintro ⟨h1, h2⟩`"
    Branch
      intro h
      Hint (hidden := true) "`obtain ⟨h1, h2⟩ := {h}`"
      obtain ⟨h1, h2⟩ := h
    rintro ⟨h1, h2⟩
    Hint (hidden := true) "`exact eq_of_subsets {h1} {h2}`"
    Branch
      apply ext'
      Hint (hidden := true) "`intro z`"
      intro z
      Hint (hidden := true) "`exact ⟨{h1} {z}, {h2} {z}⟩`"
      exact ⟨h1 z, h2 z⟩
    exact eq_of_subsets h1 h2

import Game.Metadata

World "Constructions"
Level 3
Title "Zero is not a successor"

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\{a\} \neq \emptyset$. -/
Statement single_ne_empty (a : V) : Single a ≠ ∅ := by
  Hint "`x ≠ y` means `x = y → False`."
  intro h
  Hint "If two sets are equal, they have the same elements. Find one that exposes the difference."
  have ha : a ∈ Single a := mem_Single.2 rfl
  rw [h] at ha
  exact not_mem_empty a ha

Conclusion "That is why the predecessor map is only defined on `ℕ \\ {∅}`."

NewTheorem SchullerZF.not_mem_empty

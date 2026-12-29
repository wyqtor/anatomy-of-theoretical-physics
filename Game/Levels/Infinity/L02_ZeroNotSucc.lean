import Game.Metadata
import Game.Levels.Infinity.L01_SuccInjective

World "Infinity"
Level 2
Title "Zero is not a successor"

Introduction "`x ≠ y` means `x = y → False`. So assume the equation, and use the trick of the last level."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\{a\} \neq \emptyset$. -/
Statement single_ne_empty (a : V) : Single a ≠ ∅ := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint "Which element does the left side certainly have?"
  Hint (strict := true) (hidden := true) "`have ha : {a} ∈ Single {a} := mem_Single.2 rfl`"
  have ha : a ∈ Single a := mem_Single.2 rfl
  Hint (hidden := true) "`rw [{h}] at {ha}`"
  rw [h] at ha
  Hint "Nothing lies in `∅`."
  Hint (hidden := true) "`exact not_mem_empty {a} {ha}`"
  exact not_mem_empty a ha

Conclusion "That is why the predecessor map is only defined on `ℕ \\ {∅}`."

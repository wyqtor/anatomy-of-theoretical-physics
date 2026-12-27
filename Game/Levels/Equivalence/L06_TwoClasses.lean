import Game.Metadata
import Game.Levels.Equivalence.L02_ClassEq
import Game.Levels.Equivalence.L05_ParityEquiv

World "Equivalence"
Level 6
Title "Exactly two classes"

Introduction "`ℤ/~ = {[0], [1]}`."

open Schuller

/-- Every class is $[0]$ or $[1]$, and these two are different. -/
Statement two_classes : (∀ m : ℤ, cls SameParity m = cls SameParity 0 ∨ cls SameParity m = cls SameParity 1) ∧
    cls SameParity 0 ≠ cls SameParity 1 := by
  constructor
  · intro m
    Hint "`rcases Int.even_or_odd' {m} with ⟨k, hk | hk⟩` splits into `{m} = 2 * k` and `{m} = 2 * k + 1`."
    Branch
      left
      Hint (strict := true) "You chose a class for every integer, but 1 is odd. Undo `left` and split on parity first."
    Branch
      right
      Hint (strict := true) "You chose a class for every integer, but 0 is even. Undo `right` and split on parity first."
    rcases Int.even_or_odd' m with ⟨k, hk | hk⟩
    · left
      Hint "To show that two classes are equal, it is enough that one element lies in the other class: `apply class_eq parity_equiv`."
      apply class_eq parity_equiv
      refine ⟨k, ?_⟩
      linarith
    · right
      apply class_eq parity_equiv
      refine ⟨k, ?_⟩
      linarith
  · intro h
    Hint "If the classes were equal, `1` would lie in `[0]`."
    have h1 : (1 : ℤ) ∈ cls SameParity 1 := parity_equiv.refl 1
    rw [← h] at h1
    obtain ⟨k, hk⟩ := h1
    Hint "`1 - 0 = 2 * {k}` has no solution in whole numbers. `omega` is the tactic for linear arithmetic with whole numbers."
    omega

NewTheorem Int.even_or_odd'

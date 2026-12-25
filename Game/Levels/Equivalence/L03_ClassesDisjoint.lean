import Game.Metadata
import Game.Levels.Equivalence.L02_ClassEq

World "Equivalence"
Level 3
Title "Equal or disjoint"

open Schuller

/-- Either $[m] = [n]$ or $[m] \cap [n] = \emptyset$. -/
Statement classes_disjoint {M : Type} {r : M → M → Prop} (h : Equivalence r) (m n : M) :
    cls r m = cls r n ∨ cls r m ∩ cls r n = ∅ := by
  Hint "Is there a common element or not? That decides which side you prove."
  by_cases hz : ∃ z, z ∈ cls r m ∧ z ∈ cls r n
  · left
    obtain ⟨z, h1, h2⟩ := hz
    Hint "`{z}` speaks for both classes: rewrite each of them with `class_eq`."
    rw [← class_eq h h1, ← class_eq h h2]
  · right
    ext z
    constructor
    · intro hz'
      exact absurd ⟨z, hz'⟩ hz
    · intro hz'
      Hint "Nothing is an element of `∅`, and `simp` knows it."
      simp at hz'

Conclusion "An equivalence relation cuts a set into pieces that do not overlap. The set of the pieces is the quotient `M/~`."

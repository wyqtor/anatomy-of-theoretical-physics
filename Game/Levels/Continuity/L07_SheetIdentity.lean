import Game.Metadata

World "Continuity"
Level 7
Title "Sheet: the identity, twice"

Introduction "Exercise 3 of the topology sheet. `M = {1, 2, 3, 4}`, and the map is the identity `id`. Nothing could be more harmless.

First, let the domain carry the chaotic topology and the target `{∅, {1}, M}`. Then take the inverse map, which is `id` again, with the topologies swapped. In Lean, the points are `0, 1, 2, 3`, so the special
one is `0`."

open Schuller Set

/-- $\mathrm{id}$ is not continuous from the chaotic topology to $\{\emptyset, \{1\}, M\}$, but its inverse is continuous. -/
Statement sheet_identity :
    ¬ IsCont ({∅, univ} : Set (Set (Fin 4))) {∅, {0}, univ} id ∧
    IsCont ({∅, {0}, univ} : Set (Set (Fin 4))) {∅, univ} id := by
  constructor
  · intro h
    Hint (strict := true) "Which open set of the target has a pre-image that is not open?"
    Branch
      have test := h ∅ (by simp)
      Hint (strict := true) "The identity pulls this set back to itself, and it is open on both sides. Undo that `have` and test the extra open set in the target."
    Branch
      have test := h univ (by simp)
      Hint (strict := true) "The identity pulls this set back to itself, and it is open on both sides. Undo that `have` and test the extra open set in the target."
    have h1 := h {0} (by simp)
    Hint "`{h1}` says that `\{0}` is `∅` or everything. Test with the points `0` and `1`."
    rcases h1 with h2 | h2
    · have h3 : (0 : Fin 4) ∈ id ⁻¹' {0} := rfl
      rw [h2] at h3
      exact h3.elim
    · have h3 : (1 : Fin 4) ∈ univ := trivial
      rw [← h2] at h3
      Hint "`{h3}` is `1 = 0` in disguise."
      have h4 : (1 : Fin 4) = 0 := h3
      exact absurd h4 (by decide)
  · Branch
      intro S packed
      Hint (strict := true) "Use `{packed}` to replace the target open set by the empty set or the whole space."
      Hint (strict := true) (hidden := true) "`rcases {packed} with rfl | rfl`"
      rcases packed with rfl | rfl
    rintro S (rfl | rfl)
    · simp
    · simp

Conclusion "So `id` is a bijection, continuous in one direction and not in the other. This is why the definition of a homeomorphism asks for both."

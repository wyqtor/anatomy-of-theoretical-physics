import Game.Metadata

World "Topology"
Level 8
Title "Sheet: is it a topology? (2)"

Introduction "And what about `{∅, {1}, {2}, {1, 2, 3, 4}}`? In Lean, the four points are `0, 1, 2, 3`, so the question is about `{∅, {0}, {1}, {0, 1, 2, 3}}`."

open Schuller

/-- $\{\emptyset, \{1\}, \{2\}, \{1,2,3,4\}\}$ is not a topology on $\{1,2,3,4\}$. -/
Statement two_sets :
    ¬ IsFinTopology ({∅, {0}, {1}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))) := by
  Hint "`decide` would do it, but it would not tell you *why*. Assume that it is a topology and take out the axioms: `rintro ⟨h0, h1, h2, h3⟩`."
  Branch
    intro packed
    Hint (strict := true) "Unpack `{packed}` into all four topology axioms. Which one lets you combine the two singletons?"
    Hint (strict := true) (hidden := true) "`obtain ⟨h0, h1, h2, h3⟩ := {packed}`"
    obtain ⟨h0, h1, h2, h3⟩ := packed
  rintro ⟨h0, h1, h2, h3⟩
  Hint "Which subfamily `C` causes trouble? `have h := {h3} \{...} (by decide)` tells you that its union is open."
  Hint (hidden := true) "`have h := {h3} \{\{0}, \{1}} (by decide)`"
  have h := h3 {{0}, {1}} (by decide)
  Hint "And `{h}` is false. `exact absurd {h} (by decide)`."
  exact absurd h (by decide)

Conclusion "*Are there other topologies than the ones recognized so far?* On four points there are 355, says the table in the notes. You know the chaotic one, the discrete one, and one for
every subset `A`."

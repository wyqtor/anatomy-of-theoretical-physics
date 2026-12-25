import Game.Metadata

World "Topology"
Level 10
Title "Open, closed, neither"

Introduction "The example from the notes: `M = {a, b, c}` with `O = {∅, {a}, {a, b}, {a, b, c}}`. Here `a, b, c` are `0, 1, 2` again.

Work out the three complements before you start."

/-- $\{a\}$ is open but not closed, $\{b,c\}$ is closed but not open, $\{b\}$ is neither. -/
Statement neither_door (O : Finset (Finset (Fin 3))) (hO : O = {∅, {0}, {0, 1}, {0, 1, 2}}) :
    ({0} ∈ O ∧ {0}ᶜ ∉ O) ∧ ({1, 2} ∉ O ∧ {1, 2}ᶜ ∈ O) ∧ ({1} ∉ O ∧ {1}ᶜ ∉ O) := by
  Hint "Put the actual list in place of `{O}`. Then everything can be checked."
  rw [hO]
  decide

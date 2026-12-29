import Game.Metadata

World "Topology"
Level 5
Title "Three points"

Introduction "The example from the notes: `M = {a, b, c}` with `O = {∅, {a}, {b}, {a, b}, {a, b, c}}`. In Lean, the three points are `0`, `1`, `2`.

The set is finite, so there are only finitely many intersections and unions to check. `IsFinTopology` is the definition of a topology in a form that a computer can check.

Before you let it: which of the 32 subfamilies `C ⊆ O` could go wrong?"

open Schuller

/-- $\{\emptyset, \{a\}, \{b\}, \{a,b\}, \{a,b,c\}\}$ is a topology on $\{a,b,c\}$. -/
Statement three_points :
    IsFinTopology ({∅, {0}, {1}, {0, 1}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by
  Hint "Checking all cases is what `decide` is for. There are many cases here, so use the faster variant `decide +kernel`."
  decide +kernel

Conclusion "Only `{a} ∪ {b}` was a danger, and `{a, b}` is there. Drop it from the list, and the rest is no topology any more."

NewTactic decide
NewDefinition Schuller.IsFinTopology Fin

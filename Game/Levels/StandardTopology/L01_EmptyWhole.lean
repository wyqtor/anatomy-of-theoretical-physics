import Game.Metadata

World "StandardTopology"
Level 1
Title "Axiom (i)"

Introduction "`Ostd` is the standard topology: `U ∈ Ostd` if around every point `p` of `U` there is a ball that stays inside `U`.
`mem_Ostd` spells this out:

`U ∈ Ostd X ↔ ∀ p ∈ U, ∃ r > 0, ∀ x, dist x p < r → x ∈ U`

The notes do this for `X = ℝᵈ`. The proof uses nothing but a distance `dist x p`, so we do it for every space `X` that has one. This covers `ℝ` and all `ℝᵈ` in one go.

*Simply calling something a topology does not automatically make it into a topology.* So let us prove it."

open Schuller Set

/-- $\emptyset \in \mathcal O_{\mathrm{std}}$ and $\mathbb R^d \in \mathcal O_{\mathrm{std}}$. -/
Statement std_empty_whole (X : Type) [MetricSpace X] : ∅ ∈ Ostd X ∧ univ ∈ Ostd X := by
  constructor
  · rw [mem_Ostd]
    intro p hp
    Hint "`{hp}` says that `{p}` is an element of the empty set. A false assumption proves anything, so `exact {hp}.elim`."
    exact hp.elim
  · rw [mem_Ostd]
    intro p hp
    Hint "Which radius works? Any positive one."
    Branch
      refine ⟨0, ?_⟩
      Hint (strict := true) "Even in the whole space, a radius must be strictly positive. Undo `refine` and choose any positive number."
    refine ⟨1, by norm_num, ?_⟩
    intro x hx
    exact trivial

NewTheorem Schuller.mem_Ostd
NewDefinition Schuller.Ostd Dist.dist

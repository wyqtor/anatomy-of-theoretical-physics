import Game.Metadata
import Game.Levels.StandardTopology

World "NewTopologies"
Level 6
Title "Points on the circle are closed"

Introduction "Now the circle as a subset of the plane, `UnitCircle`, with the induced topology."

open Schuller

/-- $S^1 \setminus \{a\}$ is open in $S^1$. -/
Statement circle_point_closed (a : Rd 2) :
    {x : ↥UnitCircle | (x : Rd 2) ≠ a} ∈ induced UnitCircle (Ostd (Rd 2)) := by
  Hint "Which open set of the plane cuts out the circle without `{a}`? You have met it in the world before."
  Branch
    refine ⟨Set.univ, ?_⟩
    Hint (strict := true) "The whole plane keeps the entire circle, even when the point to remove lies on it. Undo `refine`. Remove the point in the plane before restricting."
  exact ⟨{a}ᶜ, points_closed a, rfl⟩

NewDefinition Schuller.UnitCircle

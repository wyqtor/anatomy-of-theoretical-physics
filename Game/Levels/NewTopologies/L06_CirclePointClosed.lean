import Game.Metadata
import Game.Levels.StandardTopology.L10_PointsClosed

World "NewTopologies"
Level 6
Title "Points on the circle are closed"

Introduction "Now the circle as a subset of the plane, `UnitCircle`, with the induced topology."

open Schuller

/-- $S^1 \setminus \{a\}$ is open in $S^1$. -/
Statement circle_point_closed (a : Rd 2) :
    {x : ↥UnitCircle | (x : Rd 2) ≠ a} ∈ induced UnitCircle (Ostd (Rd 2)) := by
  Hint "Which open set of the plane cuts out the circle without `{a}`? You have met it in the world before."
  exact ⟨{a}ᶜ, points_closed a, rfl⟩

NewDefinition Schuller.UnitCircle

import Game.Metadata
import Game.Levels.NewTopologies.L07_CircleNearby

World "NewTopologies"
Level 8
Title "Points on the circle are not open"

Introduction "*Individual points on the circle are clearly not open, since there is no open set of `ℝ²` whose intersection with the circle is a single point.*"

open Schuller

/-- $\{(1, 0)\}$ is not open in $S^1$. -/
Statement circle_point_not_open :
    {x : ↥UnitCircle | (x : Rd 2) = pt 1 0} ∉ induced UnitCircle (Ostd (Rd 2)) := by
  Hint "Suppose there is an open `U` that cuts out this point: `rintro ⟨U, hU, h⟩`."
  Branch
    intro packed
    Hint (strict := true) "Unpack `{packed}` to name the open set in the plane and the equation describing its restriction."
    Hint (strict := true) (hidden := true) "`obtain ⟨U, hU, h⟩ := {packed}`"
    obtain ⟨U, hU, h⟩ := packed
  rintro ⟨U, hU, h⟩
  Hint "Read `{h}` point by point: `have key : ∀ x : ↥UnitCircle, (x : Rd 2) = pt 1 0 ↔ (x : Rd 2) ∈ {U} := Set.ext_iff.1 {h}`."
  have key : ∀ x : ↥UnitCircle, (x : Rd 2) = pt 1 0 ↔ (x : Rd 2) ∈ U := Set.ext_iff.1 h
  Hint "`(1, 0)` itself lies in `{U}`. As a point of the circle it is `⟨pt 1 0, _⟩` with a proof that it is on the circle."
  Hint (hidden := true) "`have hc : pt 1 0 ∈ UnitCircle := by` and on the next line `simp [UnitCircle]`. Then `have hp := ({key} ⟨pt 1 0, hc⟩).1 rfl`."
  have hc : pt 1 0 ∈ UnitCircle := by
    simp [UnitCircle]
  have hp := (key ⟨pt 1 0, hc⟩).1 rfl
  rw [mem_Ostd] at hU
  obtain ⟨r, hr, hb⟩ := hU _ hp
  Hint "Now use the last level."
  obtain ⟨x, hx, hd, hne⟩ := circle_nearby r hr
  exact hne ((key ⟨x, hx⟩).2 (hb x hd))

Conclusion "The same is true for every other point of the circle: rotate it to `(1, 0)`."

NewTheorem Set.ext_iff

import Game.Metadata

World "StandardTopology"
Level 10
Title "Points are closed"

Introduction "A set is closed if its complement is open. `{a}ᶜ` contains everything except `a`."

open Schuller

/-- $\{a\}$ is closed in $\mathcal O_{\mathrm{std}}$. -/
Statement points_closed {X : Type} [MetricSpace X] (a : X) : {a}ᶜ ∈ Ostd X := by
  rw [mem_Ostd]
  intro p hp
  Hint "`{hp}` says `{p} ≠ {a}`. Different points have a positive distance: `dist_pos.2 {hp}`."
  Branch
    refine ⟨1, ?_⟩
    Hint (strict := true) "The excluded point may be less than one unit away. Undo `refine`. How far away is the one point you must miss?"
  refine ⟨dist p a, dist_pos.2 hp, ?_⟩
  Hint "Suppose `x` is closer to `{p}` than `{a}` is. Could `x` be `{a}`? Assume so: `rintro x hx rfl`."
  Branch
    intro x hx packed
    Hint (strict := true) "Use `{packed}` to identify the nearby point with the excluded point. Then compare the distances."
    Hint (strict := true) (hidden := true) "`rcases {packed} with rfl`"
    rcases packed with rfl
  rintro x hx rfl
  Hint "`dist_comm` swaps the two points."
  rw [dist_comm] at hx
  linarith

NewTheorem dist_pos dist_comm

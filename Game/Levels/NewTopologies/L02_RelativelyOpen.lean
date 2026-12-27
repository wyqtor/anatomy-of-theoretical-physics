import Game.Metadata
import Game.Levels.StandardTopology

World "NewTopologies"
Level 2
Title "Open in a smaller space"

Introduction "You have shown that `(0, 1]` is not open in `ℝ`. Now let `N = [-1, 1]`, which is `Icc (-1) 1` in Lean. Inside `N`, the set `(0, 1]` consists of all `x` with `0 < x`."

open Schuller Set

/-- $(0, 1]$ is open in $([-1,1], \mathcal O_{\mathrm{std}}|_{[-1,1]})$. -/
Statement relatively_open :
    {x : ↥(Icc (-1 : ℝ) 1) | (0 : ℝ) < x} ∈ induced (Icc (-1) 1) (Ostd ℝ) := by
  Hint "You need an open set of `ℝ` that cuts out exactly this piece of `[-1, 1]`. The notes have one."
  Branch
    refine ⟨Ioo 0 1, interval_open 0 1, ?_⟩
    Hint (strict := true) "The point `1` belongs to the required set and is missing from this interval. Undo `refine`. The ambient interval can extend past the edge of the subtype."
  refine ⟨Ioo 0 2, interval_open 0 2, ?_⟩
  ext x
  constructor
  · intro hx
    Hint "`{x}` carries a proof that it lies in `[-1, 1]`. Its second half is `{x}.2.2 : {x} ≤ 1`."
    have h := x.2.2
    exact ⟨hx, by linarith⟩
  · intro hx
    exact hx.1

import Game.Metadata

World "StandardTopology"
Level 9
Title "Open balls are open"

Introduction "The name *open ball* contains a claim. `Metric.ball p r` is `B_r(p)`, and `Metric.mem_ball : y ∈ Metric.ball p r ↔ dist y p < r`."

open Schuller

/-- $B_r(p) \in \mathcal O_{\mathrm{std}}$. -/
Statement ball_open {X : Type} [MetricSpace X] (p : X) (r : ℝ) : Metric.ball p r ∈ Ostd X := by
  rw [mem_Ostd]
  intro q hq
  rw [Metric.mem_ball] at hq
  Hint "Draw it: a disc around `{p}`, and a point `{q}` in it. How much room is left between `{q}` and the edge?"
  Hint (hidden := true) "`refine ⟨{r} - dist {q} {p}, by linarith, ?_⟩`"
  Branch
    refine ⟨r, ?_⟩
    Hint (strict := true) "You moved the centre. Reusing the whole radius can take you past the boundary. Retry `refine` with only the distance left to spare."
  refine ⟨r - dist q p, by linarith, ?_⟩
  intro x hx
  rw [Metric.mem_ball]
  Hint "The triangle inequality: `have h := dist_triangle {x} {q} {p}`."
  have h := dist_triangle x q p
  linarith

NewTheorem Metric.mem_ball dist_triangle
NewDefinition Metric.ball

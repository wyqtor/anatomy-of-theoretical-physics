import Game.Metadata

World "StandardTopology"
Level 11
Title "Sheet: outside of a disc"

Introduction "The sheet has six pictures of subsets of `ℝ²`. A dashed line means that the edge does not belong to the set. In the first picture you see a region with a dashed edge, like an open ball. In
the last picture there are several of them, and you know what to do with a union.

The second picture shows everything *outside* of a dashed line. Take the outside of a disc."

open Schuller

/-- $\{x \mid \|x - p\| > r\} \in \mathcal O_{\mathrm{std}}$. -/
Statement outside_open {X : Type} [MetricSpace X] (p : X) (r : ℝ) : {x | r < dist x p} ∈ Ostd X := by
  rw [mem_Ostd]
  intro q hq
  Hint "Same picture as for the ball, with `{q}` on the other side of the edge."
  Branch
    refine ⟨dist q p, ?_⟩
    Hint (strict := true) "That radius can reach into the forbidden ball. Retry `refine`. Subtract the size of the ball from the distance to its centre."
  refine ⟨dist q p - r, sub_pos.2 hq, ?_⟩
  intro x hx
  Hint "Which triangle inequality gives a *lower* bound for `dist {x} {p}`?"
  have h := dist_triangle q x p
  rw [dist_comm q x] at h
  have h2 : r < dist x p := by linarith
  exact h2

NewTheorem sub_pos

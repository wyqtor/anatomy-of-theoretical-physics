import Game.Metadata
import Game.Levels.StandardTopology

World "Continuity"
Level 4
Title "From open sets to ε and δ"

Introduction "For the standard topologies, *continuous* means what it means in analysis. This is the first half."

open Schuller

/-- If $\varphi$ is continuous for the standard topologies, then
$\forall a : \forall \varepsilon > 0 : \exists \delta > 0 : \forall x : \|x - a\| < \delta \Rightarrow \|\varphi(x) - \varphi(a)\| < \varepsilon$. -/
Statement to_epsilon_delta {X Y : Type} [MetricSpace X] [MetricSpace Y] (φ : X → Y)
    (h : IsCont (Ostd X) (Ostd Y) φ) :
    ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ x, dist x a < δ → dist (φ x) (φ a) < ε := by
  intro a ε hε
  Hint "Feed `{h}` an open set. Which open set of the target describes *closer than `{ε}` to `{φ} {a}`*?"
  Branch
    refine ⟨ε, hε, ?_⟩
    Hint (strict := true) "A continuous map can double distances. Setting `δ = ε` asks too much. Undo `refine` and get the input radius from the pre-image of the output ball."
  have h1 := h (Metric.ball (φ a) ε) (ball_open (φ a) ε)
  Hint "Now `{h1}` says that a pre-image is open. Say this with radii."
  rw [mem_Ostd] at h1
  exact h1 a (Metric.mem_ball_self hε)

Conclusion "The `δ` is the radius of the ball inside the pre-image."

NewTheorem Metric.mem_ball_self

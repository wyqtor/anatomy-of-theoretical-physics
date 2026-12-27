import Game.Metadata

World "Continuity"
Level 5
Title "And back"

open Schuller

/-- If $\varphi$ satisfies the $\varepsilon$-$\delta$ condition, it is continuous for the standard topologies. -/
Statement from_epsilon_delta {X Y : Type} [MetricSpace X] [MetricSpace Y] (φ : X → Y)
    (h : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ x, dist x a < δ → dist (φ x) (φ a) < ε) :
    IsCont (Ostd X) (Ostd Y) φ := by
  intro S hS
  rw [mem_Ostd] at *
  intro a ha
  Hint "`{φ} {a}` lies in the open set `{S}`. That gives you an `ε`. Then `{h}` gives you a `δ`."
  obtain ⟨ε, hε, hb⟩ := hS (φ a) ha
  Branch
    refine ⟨ε, hε, ?_⟩
    Hint (strict := true) "That radius controls the output. It may be too big for the input. Retry `refine` after asking the hypothesis for an input radius at this tolerance."
  obtain ⟨δ, hδ, hd⟩ := h a ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  exact hb _ (hd x hx)

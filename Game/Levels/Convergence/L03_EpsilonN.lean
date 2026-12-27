import Game.Metadata
import Game.Levels.StandardTopology

World "Convergence"
Level 3
Title "The definition you know"

Introduction "For the standard topology, the new definition agrees with the one from analysis."

open Schuller

/-- $q$ converges to $a$ in $\mathcal O_{\mathrm{std}}$ $\Leftrightarrow$
$\forall \varepsilon > 0 : \exists N : \forall n > N : \|q(n) - a\| < \varepsilon$. -/
Statement epsilon_N {X : Type} [MetricSpace X] (q : ℕ → X) (a : X) :
    ConvergesTo (Ostd X) q a ↔ ∀ ε > 0, ∃ N, ∀ n > N, dist (q n) a < ε := by
  constructor
  · intro h ε hε
    Hint "Which open set says *closer than `{ε}` to `{a}`*?"
    Hint (hidden := true) "`exact {h} (Metric.ball {a} {ε}) (ball_open {a} {ε}) (Metric.mem_ball_self {hε})`"
    Branch
      refine ⟨0, ?_⟩
      Hint (strict := true) "Convergence allows early terms to lie outside the ball. Undo `refine` and ask the convergence hypothesis for a cutoff for this particular ball."
    exact h (Metric.ball a ε) (ball_open a ε) (Metric.mem_ball_self hε)
  · intro h U hU ha
    Hint "Now `{U}` is an arbitrary open set around `{a}`. What does *open* give you?"
    rw [mem_Ostd] at hU
    obtain ⟨r, hr, hb⟩ := hU a ha
    obtain ⟨N, hN⟩ := h r hr
    refine ⟨N, ?_⟩
    intro n hn
    exact hb _ (hN n hn)

NewTheorem Metric.mem_ball_self

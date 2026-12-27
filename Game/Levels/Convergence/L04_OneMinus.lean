import Game.Metadata
import Game.Levels.Convergence.L03_EpsilonN

World "Convergence"
Level 4
Title "1 − 1/(n+1) converges to 1"

open Schuller

/-- $q(n) = 1 - \frac{1}{n+1}$ converges to $1$ in $(\mathbb R, \mathcal O_{\mathrm{std}})$. -/
Statement one_minus : ConvergesTo (Ostd ℝ) (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) 1 := by
  Hint "Use the last level to get to `ε` and `N`."
  rw [epsilon_N]
  intro ε hε
  Hint "How large must `N` be? Large enough for `1 / (N + 1) < {ε}`. That there is such an `N` is `exists_nat_one_div_lt {hε}`."
  Branch
    refine ⟨0, ?_⟩
    Hint (strict := true) "At index one the error is still one half. That is too large for smaller tolerances. Retry `refine` with a cutoff that depends on the tolerance."
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, ?_⟩
  intro n hn
  Hint "Three facts: `{N} < {n}` as real numbers, then `1 / ({n} + 1) < 1 / ({N} + 1)`, and `0 < 1 / ({n} + 1)`."
  Hint (hidden := true) "`have h1 : ({N} : ℝ) < {n} := by exact_mod_cast {hn}`, then
  `have h2 : 1 / (({n} : ℝ) + 1) < 1 / (({N} : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)`, then
  `have h3 : 0 < 1 / (({n} : ℝ) + 1) := by positivity`"
  have h1 : (N : ℝ) < n := by exact_mod_cast hn
  have h2 : 1 / ((n : ℝ) + 1) < 1 / ((N : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h3 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  Hint "On `ℝ` the distance is `|x - y|`: `Real.dist_eq`. Then `abs_lt`."
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith
  · linarith

NewTactic exact_mod_cast positivity
NewTheorem exists_nat_one_div_lt one_div_lt_one_div_of_lt Real.dist_eq abs_lt

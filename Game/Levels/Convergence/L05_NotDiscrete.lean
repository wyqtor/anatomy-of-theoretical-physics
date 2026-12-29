import Game.Metadata
import Game.Levels.Convergence.L02_DiscreteConverges

World "Convergence"
Level 5
Title "The same sequence does not converge"

Introduction "Nothing about the sequence changes, only the topology on `ℝ`. Now every set is open."

open Schuller Set

/-- $q(n) = 1 - \frac{1}{n+1}$ converges to no point of $(\mathbb R, \mathcal P(\mathbb R))$. -/
Statement not_discrete : ¬ ∃ a, ConvergesTo (univ : Set (Set ℝ)) (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) a := by
  Branch
    intro packed
    Hint (strict := true) "Unpack `{packed}` to name the proposed limit and its convergence proof."
    Hint (strict := true) (hidden := true) "`obtain ⟨a, h⟩ := {packed}`"
    obtain ⟨a, h⟩ := packed
  rintro ⟨a, h⟩
  Branch
    unfold ConvergesTo at h
    Hint (strict := true) "You can test the singleton directly. For a shorter proof, undo `unfold` and rewrite with `discrete_converges`. Which two later terms would then have to agree?"
  rw [discrete_converges] at h
  obtain ⟨N, hN⟩ := h
  Hint "`{hN}` says that the sequence is constant after `{N}`. Look at two members, for example number `{N} + 1` and number `{N} + 2`."
  have h1 := hN (N + 1) (by omega)
  have h2 := hN (N + 2) (by omega)
  Hint "`push_cast at {h1} {h2}` moves the additions into the real numbers. Then compare the two fractions."
  push_cast at h1 h2
  have h3 : 1 / ((N : ℝ) + 2 + 1) < 1 / ((N : ℝ) + 1 + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

NewTactic push_cast unfold

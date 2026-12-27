import Game.Metadata

World "StandardTopology"
Level 5
Title "Open intervals are open"

Introduction "In `ℝ`, a ball around `p` is an interval. The lemma `mem_Ostd_real` says what open means there:

`U ∈ Ostd ℝ ↔ ∀ p ∈ U, ∃ r > 0, ∀ x, p - r < x ∧ x < p + r → x ∈ U`

`Ioo a b` is Lean's name for the interval `(a, b)`. A proof of `x ∈ Ioo a b` is a pair `⟨h1, h2⟩` with `h1 : a < x` and `h2 : x < b`. The sheet asks for `(0, 1)`."

open Schuller Set

/-- $(a, b) \in \mathcal O_{\mathrm{std}}$. -/
Statement interval_open (a b : ℝ) : Ioo a b ∈ Ostd ℝ := by
  rw [mem_Ostd_real]
  rintro p ⟨h1, h2⟩
  Hint "Draw the line with `{a}`, `{p}` and `{b}` on it. How far can you go from `{p}` in both directions?"
  Hint (hidden := true) "`refine ⟨min ({p} - {a}) ({b} - {p}), lt_min (by linarith) (by linarith), ?_⟩`"
  Branch
    refine ⟨p - a, by linarith, ?_⟩
    Hint (strict := true) "What if the right endpoint is closer? Retry `refine` with a radius that cannot cross either endpoint."
  Branch
    refine ⟨b - p, by linarith, ?_⟩
    Hint (strict := true) "What if the left endpoint is closer? Retry `refine` with a radius that cannot cross either endpoint."
  refine ⟨min (p - a) (b - p), lt_min (by linarith) (by linarith), ?_⟩
  rintro x ⟨h3, h4⟩
  Hint "`linarith` needs to be told what `min` has to do with it: `min_le_left` and `min_le_right`."
  have h5 := min_le_left (p - a) (b - p)
  have h6 := min_le_right (p - a) (b - p)
  constructor
  · linarith
  · linarith

NewTheorem Schuller.mem_Ostd_real min_le_left min_le_right
NewDefinition Set.Ioo

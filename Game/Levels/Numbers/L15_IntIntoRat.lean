import Game.Metadata

World "Numbers"
Level 15
Title "ℤ inside ℚ"

Introduction "The canonical embedding `ι : p ↦ [(p, 1)]`. Different integers go to different fractions."

/-- $(p, 1) \sim (r, 1) \Rightarrow p = r$. -/
Statement int_into_rat {p r : ℤ} (h : p * 1 = 1 * r) : p = r := by
  linarith

Conclusion "The notes end with `ℝ` as a quotient of *almost homomorphisms* of `ℤ`, but give no details to check. From here on, `ℝ` is Lean's own type of real numbers."

import Game.Metadata

World "NewTopologies"
Level 7
Title "Never alone on the circle"

Introduction "To see that a single point is *not* open, you need another point of the circle nearby. We could use sine and cosine, but there is a way with nothing but fractions: for every number `s`,

`((1 - s²) / (1 + s²), 2s / (1 + s²))`

lies on the circle, and for small `s` it is close to `(1, 0)`."

open Schuller

/-- For every $r > 0$, the circle has a point $x \neq (1, 0)$ with $\|x - (1,0)\| < r$. -/
Statement circle_nearby (r : ℝ) (hr : 0 < r) :
    ∃ x ∈ UnitCircle, dist x (pt 1 0) < r ∧ x ≠ pt 1 0 := by
  Hint "The square of the distance is `4s² / (1 + s²)`, so `s = {r} / 2` is small enough. To keep the formulas readable:
  `obtain ⟨s, hs, hsr⟩ : ∃ s, 0 < s ∧ 2 * s = {r} := ⟨{r} / 2, by linarith, by linarith⟩`"
  Branch
    refine ⟨pt 1 0, ?_⟩
    Hint (strict := true) "The centre has distance zero, but the last condition says the point must differ from itself. Retry `refine` using a positive parameter to move a little way around the circle."
  obtain ⟨s, hs, hsr⟩ : ∃ s, 0 < s ∧ 2 * s = r := ⟨r / 2, by linarith, by linarith⟩
  refine ⟨pt ((1 - s ^ 2) / (1 + s ^ 2)) (2 * s / (1 + s ^ 2)), ?_, ?_, ?_⟩
  · Hint "State the equation in plain numbers. `field_simp` clears the denominators, `ring` compares both sides."
    Hint (hidden := true) "`have h : ((1 - {s} ^ 2) / (1 + {s} ^ 2)) ^ 2 + (2 * {s} / (1 + {s} ^ 2)) ^ 2 = 1 := by` and on the next lines, indented, `field_simp` and `ring`. Then `exact h`."
    have h : ((1 - s ^ 2) / (1 + s ^ 2)) ^ 2 + (2 * s / (1 + s ^ 2)) ^ 2 = 1 := by
      field_simp
      ring
    exact h
  · rw [dist_lt_plane hr, pt_zero, pt_zero, pt_one, pt_one]
    Hint "First simplify the left-hand side to `4 * {s} ^ 2 / (1 + {s} ^ 2)`, in the same way."
    have h : ((1 - s ^ 2) / (1 + s ^ 2) - 1) ^ 2 + (2 * s / (1 + s ^ 2) - 0) ^ 2
        = 4 * s ^ 2 / (1 + s ^ 2) := by
      field_simp
      ring
    Hint "`div_lt_iff₀ : 0 < c → (b / c < a ↔ b < a * c)` moves the denominator to the other side."
    rw [h, div_lt_iff₀ (by positivity), ← hsr]
    Hint "What is left is `0 < 4 * {s} ^ 4`. Prove `0 < {s} ^ 4` with `positivity`, and leave the rest to `nlinarith`."
    have h4 : 0 < s ^ 4 := by positivity
    nlinarith
  · intro h
    Hint "Compare the second coordinates: `have h1 : 2 * {s} / (1 + {s} ^ 2) = 0 := congrArg (fun x : Rd 2 => x 1) {h}`."
    have h1 : 2 * s / (1 + s ^ 2) = 0 := congrArg (fun x : Rd 2 => x 1) h
    have h2 : 0 < 2 * s / (1 + s ^ 2) := by positivity
    linarith

Conclusion "These are the points with rational coordinates if `s` is rational. For whole numbers, they are the Pythagorean triples."

NewTactic field_simp ring positivity
NewTheorem div_lt_iff₀ congrArg
NewDefinition Schuller.UnitCircle

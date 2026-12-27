import Game.Metadata

World "StandardTopology"
Level 7
Title "Sheet: one end too many"

Introduction "`Ioc 0 1` is `(0, 1]`: the letters say *open* on the left, *closed* on the right."

open Schuller Set

/-- $(0, 1] \notin \mathcal O_{\mathrm{std}}$. -/
Statement half_open : Ioc 0 1 ∉ Ostd ℝ := by
  intro h
  rw [mem_Ostd_real] at h
  Hint (strict := true) "`{h}` promises something for *every* point of the interval. For which point is the promise absurd?"
  Hint (strict := true) (hidden := true) "`obtain ⟨r, hr, hb⟩ := {h} 1 ⟨by norm_num, by norm_num⟩`"
  Branch
    obtain ⟨r, hr, hb⟩ := h (1/2) ⟨by norm_num, by norm_num⟩
    Hint (strict := true) "A small enough ball really does fit at the midpoint. Undo that `obtain`. Where does the interval include a point but stop immediately to its right?"
  obtain ⟨r, hr, hb⟩ := h 1 ⟨by norm_num, by norm_num⟩
  Hint "Name a point that is within `{r}` of `1`, but outside of the interval."
  have h1 := hb (1 + r / 2) ⟨by linarith, by linarith⟩
  Hint "`{h1}` contains the false claim `1 + {r} / 2 ≤ 1`."
  have h2 := h1.2
  linarith

NewDefinition Set.Ioc

import Game.Metadata
import Game.Levels.StandardTopology

World "Continuity"
Level 8
Title "Sheet: a function with a jump"

Introduction "The last question of the sheet shows the graph of a function with a jump. Up to the jump it stays below a certain height, and at the jump it is suddenly well above it.

Let the jump be at `1`, with `f(1) = 2` and `f(x) < 1` for all `x < 1`."

open Schuller Set

/-- A function with a jump is not continuous for the standard topologies. -/
Statement sheet_jump (f : ℝ → ℝ) (h1 : f 1 = 2) (h2 : ∀ x < 1, f x < 1) :
    ¬ IsCont (Ostd ℝ) (Ostd ℝ) f := by
  intro h
  Hint (strict := true) "Find an open set of the target that contains `2`, but nothing below `1`. What does its pre-image look like at `1`?"
  Branch
    have test := h (Ioo 0 1) (interval_open 0 1)
    Hint (strict := true) "This interval misses the value `2`, so its pre-image misses the jump point. Undo that `have` and choose an open interval containing `2` but no value below `1`."
  have h3 := h (Ioo 1 3) (interval_open 1 3)
  rw [mem_Ostd_real] at h3
  Hint (strict := true) "`1` lies in the pre-image, because `f 1 = 2`."
  have h4 : 1 ∈ f ⁻¹' Ioo 1 3 := by
    rw [mem_preimage, h1]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨r, hr, hb⟩ := h3 1 h4
  Hint "Go a little bit to the left."
  have h5 := (hb (1 - r / 2) ⟨by linarith, by linarith⟩).1
  have h6 := h2 (1 - r / 2) (by linarith)
  linarith

Conclusion "That is all of Lecture 4, and all of the sheet that asks for a proof."

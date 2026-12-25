import Game.Metadata

World "StandardTopology"
Level 8
Title "Sheet: the other two"

Introduction "`Ico 0 1` is `[0, 1)` and `Icc 0 1` is `[0, 1]`. One bad point is enough for both of them."

open Schuller Set

/-- $[0, 1) \notin \mathcal O_{\mathrm{std}}$ and $[0, 1] \notin \mathcal O_{\mathrm{std}}$. -/
Statement other_ends : Ico 0 1 ∉ Ostd ℝ ∧ Icc 0 1 ∉ Ostd ℝ := by
  constructor
  · intro h
    rw [mem_Ostd_real] at h
    obtain ⟨r, hr, hb⟩ := h 0 ⟨by norm_num, by norm_num⟩
    have h1 := hb (0 - r / 2) ⟨by linarith, by linarith⟩
    have h2 := h1.1
    linarith
  · intro h
    rw [mem_Ostd_real] at h
    obtain ⟨r, hr, hb⟩ := h 0 ⟨by norm_num, by norm_num⟩
    have h1 := hb (0 - r / 2) ⟨by linarith, by linarith⟩
    have h2 := h1.1
    linarith

Conclusion "Not open does not mean closed: `[0, 1)` is neither."

NewDefinition Set.Ico Set.Icc

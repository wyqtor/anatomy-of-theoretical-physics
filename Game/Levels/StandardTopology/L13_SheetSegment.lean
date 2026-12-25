import Game.Metadata

World "StandardTopology"
Level 13
Title "Sheet: a segment in the plane"

Introduction "The fourth picture is a line segment with both end points missing. Isn't that `(0, 1)`, an open set?

Open is not a property of a shape. It depends on the space around it."

open Schuller

/-- $\{(x, 0) \mid 0 < x < 1\}$ is not open in $\mathbb R^2$. -/
Statement segment_not_open : {x : Rd 2 | x 1 = 0 ∧ 0 < x 0 ∧ x 0 < 1} ∉ Ostd (Rd 2) := by
  intro h
  rw [mem_Ostd] at h
  Hint "Every point of the segment is bad. Take the middle, `pt (1/2) 0`. For the three conditions, `norm_num` can read off the coordinates by itself if you allow it to use `pt`:
  `⟨rfl, by norm_num, by norm_num⟩`."
  obtain ⟨r, hr, hb⟩ := h (pt (1/2) 0) ⟨rfl, by norm_num, by norm_num⟩
  Hint "In which direction do you leave the segment?"
  have hd : dist (pt (1/2) (r / 2)) (pt (1/2) 0) < r := by
    rw [dist_lt_plane hr, pt_zero, pt_zero, pt_one, pt_one]
    nlinarith
  have h1 := (hb _ hd).1
  rw [pt_one] at h1
  linarith

Conclusion "That was the last of the six pictures."

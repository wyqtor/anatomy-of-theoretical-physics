import Game.Metadata

World "StandardTopology"
Level 12
Title "Sheet: a disc with some of its edge"

Introduction "In the third picture a part of the edge belongs to the set, in the fifth the whole edge does.

From here on we use coordinates in the plane. `pt a b` is the point `(a, b)`, and `x 0`, `x 1` are the coordinates of a point `x : Rd 2`. For distances, use

`dist_lt_plane : 0 < r → (dist x y < r ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 < r ^ 2)`

Let `S` be any set with the point `(1, 0)` in it that does not go further to the right than that. This could be a disc with its whole edge, or with one single point of it."

open Schuller

/-- If $(1,0) \in S$ and $x_1 \le 1$ for all $x \in S$, then $S \notin \mathcal O_{\mathrm{std}}$. -/
Statement edge_not_open (S : Set (Rd 2)) (h1 : pt 1 0 ∈ S) (h2 : ∀ x ∈ S, x 0 ≤ 1) : S ∉ Ostd (Rd 2) := by
  intro h
  rw [mem_Ostd] at h
  obtain ⟨r, hr, hb⟩ := h (pt 1 0) h1
  Hint "Name a point that is close to `(1, 0)` and too far to the right. First show that it is close."
  Hint (hidden := true) "`have hd : dist (pt (1 + {r} / 2) 0) (pt 1 0) < {r} := by` and on the next line, indented, `rw [dist_lt_plane {hr}, pt_zero, pt_zero, pt_one, pt_one]` and
  then `nlinarith`"
  have hd : dist (pt (1 + r / 2) 0) (pt 1 0) < r := by
    rw [dist_lt_plane hr, pt_zero, pt_zero, pt_one, pt_one]
    nlinarith
  have h3 := h2 _ (hb _ hd)
  Hint "`pt_zero` and `pt_one` read off the coordinates of a point `pt a b`."
  rw [pt_zero] at h3
  linarith

NewTactic nlinarith
NewTheorem Schuller.dist_lt_plane Schuller.pt_zero Schuller.pt_one
NewDefinition Schuller.pt Schuller.Rd

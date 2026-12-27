import Game.Metadata
import Game.Levels.NewTopologies.L11_BoxInBall

World "NewTopologies"
Level 12
Title "A ball in every box"

Introduction "Second half: if you have a box in `U`, find a ball in the box. Two more estimates:

`abs_coord_le_dist x p i : |x i - p i| ≤ dist x p`

`exists_common_radius r h : ∃ ε > 0, ∀ i, ε ≤ r i`, if `h` says that all the `r i` are positive (for finitely many `i`)"

open Schuller

/-- $\mathcal O_{\mathbb R \times \dots \times \mathbb R} = \mathcal O_{\mathrm{std}}$. -/
Statement product_eq_std (d : ℕ) : productRd d = Ostd (Rd d) := by
  Hint "Two sets are equal if each is contained in the other, and one half is done: `refine Set.Subset.antisymm ?_ (box_in_ball {d})`."
  refine Set.Subset.antisymm ?_ (box_in_ball d)
  intro U hU
  rw [mem_Ostd]
  intro p hp
  obtain ⟨S, hS, h⟩ := hU p hp
  Hint "Each side `{S} i` is open in `ℝ`, so there is a radius for each `i`:
  `have hr : ∀ i, ∃ r > 0, ∀ t, {p} i - r < t ∧ t < {p} i + r → t ∈ {S} i := fun i => mem_Ostd_real.1 ({hS} i).1 ({p} i) ({hS} i).2`"
  have hr : ∀ i, ∃ r > 0, ∀ t, p i - r < t ∧ t < p i + r → t ∈ S i :=
    fun i => mem_Ostd_real.1 (hS i).1 (p i) (hS i).2
  Hint "`d` promises of a radius. Collect them, and take one that is small enough for all directions."
  choose r hr0 hr using hr
  Branch
    refine ⟨0, ?_⟩
    Hint (strict := true) "Zero is below every side radius but fails strict positivity. Undo `refine`. Which result gives a positive lower bound for a finite family of radii?"
  obtain ⟨ε, hε, hle⟩ := exists_common_radius r hr0
  refine ⟨ε, hε, ?_⟩
  intro x hx
  apply h
  intro i
  have h1 := abs_coord_le_dist x p i
  have h2 := hle i
  rw [abs_le] at h1
  obtain ⟨h3, h4⟩ := h1
  exact hr i _ ⟨by linarith, by linarith⟩

Conclusion "Balls and boxes look different, but they make the same sets open. This is why the choice of the norm on `ℝᵈ` does not matter."

NewTheorem Schuller.abs_coord_le_dist Schuller.exists_common_radius Set.Subset.antisymm abs_le

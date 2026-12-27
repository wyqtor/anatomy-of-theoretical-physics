import Game.Metadata
import Game.Levels.StandardTopology

World "NewTopologies"
Level 11
Title "A box in every ball"

Introduction "The notes remark: *one can check* that the standard topology on `ℝᵈ` is the product topology of `d` copies of `ℝ`. Let us check.

`productRd d` is this product topology: `U` is open if for every `p ∈ U` there are open sets `S 0, S 1, …` of real numbers with `p i ∈ S i`, such that the box `S 0 × S 1 × ⋯` lies in `U`.

First half: if you have a ball in `U`, find a box in the ball. This estimate helps:

`dist_lt_of_coord : 0 < r → (∀ i, |x i - p i| < r / (d + 1)) → dist x p < r`"

open Schuller Set

/-- $\mathcal O_{\mathrm{std}} \subseteq \mathcal O_{\mathbb R \times \dots \times \mathbb R}$. -/
Statement box_in_ball (d : ℕ) : Ostd (Rd d) ⊆ productRd d := by
  intro U hU p hp
  rw [mem_Ostd] at hU
  obtain ⟨r, hr, h⟩ := hU p hp
  have hq : 0 < r / (d + 1) := by positivity
  Hint "The side of the box in direction `i` is an interval around `{p} i`. How long may it be?"
  Hint (hidden := true) "`refine ⟨fun i => Ioo ({p} i - {r} / ({d} + 1)) ({p} i + {r} / ({d} + 1)), ?_, ?_⟩`"
  Branch
    refine ⟨fun _ => univ, ?_⟩
    Hint (strict := true) "Unrestricted coordinates give the entire space. The open set may be a small ball. Undo `refine` and use the coordinate bound in `dist_lt_of_coord` to choose the intervals."
  refine ⟨fun i => Ioo (p i - r / (d + 1)) (p i + r / (d + 1)), ?_, ?_⟩
  · intro i
    exact ⟨interval_open _ _, ⟨by linarith, by linarith⟩⟩
  · intro x hx
    apply h
    apply dist_lt_of_coord hr
    intro i
    obtain ⟨h1, h2⟩ := hx i
    Hint "`abs_lt : |a| < b ↔ -b < a ∧ a < b`."
    rw [abs_lt]
    constructor
    · linarith
    · linarith

NewTheorem Schuller.dist_lt_of_coord abs_lt
NewDefinition Schuller.productRd

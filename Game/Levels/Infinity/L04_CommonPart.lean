import Game.Metadata
import Game.Levels.Infinity.L03_Inductive

World "Infinity"
Level 4
Title "What two inductive sets have in common"

Introduction "An inductive set contains `0, 1, 2, …`, but it may contain other things as well, which nobody asked for. How do you get rid of them?

First step: the common part of two inductive sets is inductive again. `N` is given by its rule `hN`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $I$ and $J$ are inductive, then so is $I \cap J$. -/
Statement (I J N : V) (hI : IsInductive I) (hJ : IsInductive J) (hN : ∀ z : V, z ∈ N ↔ z ∈ I ∧ z ∈ J) :
    IsInductive N := by
  Hint "Two parts."
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`rw [{hN}]`"
    rw [hN]
    Hint "Both sets contain `∅`."
    Hint (hidden := true) "`exact ⟨{hI}.1, {hJ}.1⟩`"
    exact ⟨hI.1, hJ.1⟩
  · Hint (hidden := true) "`intro y hy`"
    Branch
      intro y
      Hint (hidden := true) "`intro hy`"
      intro hy
    intro y hy
    Hint "Replace both memberships by the rule, in the goal and in `{hy}`."
    Hint (hidden := true) "`rw [{hN}] at {hy}`, then `rw [{hN}]`"
    Branch
      rw [hN]
      Hint (hidden := true) "`rw [{hN}] at {hy}`"
    rw [hN] at hy
    Hint (hidden := true) "`rw [{hN}]`"
    rw [hN]
    Hint "One step in each of the sets."
    Hint (hidden := true) "`exact ⟨{hI}.2 {y} {hy}.1, {hJ}.2 {y} {hy}.2⟩`"
    exact ⟨hI.2 y hy.1, hJ.2 y hy.2⟩

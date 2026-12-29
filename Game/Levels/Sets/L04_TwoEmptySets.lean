import Game.Metadata
import Game.Levels.Sets.L03_TwoInclusions

World "Sets"
Level 4
Title "Two empty sets are equal"

Introduction "`y ∉ e` is short for `¬ (y ∈ e)`. So `he : ∀ y, y ∉ e` says that `e` has no elements.

If `h : z ∈ e` as well, you have a contradiction, and `absurd h (he z)` proves whatever you want."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- Two sets without elements are equal. -/
Statement empty_sets_equal {e e' : V} (he : ∀ y : V, y ∉ e) (he' : ∀ y : V, y ∉ e') : e = e' := by
  Hint "When are two sets equal?"
  Hint (hidden := true) "`apply ext'`"
  Branch
    exfalso
    Hint (strict := true) "There is nothing contradictory about two empty sets. Press *Retry* and compare their elements."
  apply ext'
  Hint (hidden := true) "`intro z`"
  intro z
  Hint (hidden := true) "`constructor`"
  constructor
  · intro h
    Hint "`{h}` can't be true."
    exact absurd h (he z)
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "`exact absurd {h} ({he'} {z})`"
    exact absurd h (he' z)

import Game.Metadata
import Game.Levels.PowerSets.L02_EmptyInPower

World "PowerSets"
Level 3
Title "Element of, subset of"

Introduction "`∈` and `⊆` are easy to mix up, and this level says how they fit together: `a` is an *element* of `x` exactly if `{a}` is a *subset* of `x`.

If you know `hz : z ∈ Single a`, then `mem_Single.1 hz` is the equation `z = a`. With `rw [mem_Single.1 hz]` you replace `z` in the goal."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\{a\} \in \mathcal P(x) \Leftrightarrow a \in x$. -/
Statement single_mem_power (a x : V) : Single a ∈ Power x ↔ a ∈ x := by
  Hint (hidden := true) "`rw [mem_Power]`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [mem_Power]
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint "Use the inclusion `{h}` for the element `{a}`."
    Hint (hidden := true) "`exact {h} {a} (mem_Single.2 rfl)`"
    Branch
      apply h
      Hint (hidden := true) "`exact mem_Single.2 rfl`"
      exact mem_Single.2 rfl
    exact h a (mem_Single.2 rfl)
  · Hint (hidden := true) "`intro ha`"
    Branch
      intro ha
    intro ha
    Hint "Behind `⊆` stands a *for all*."
    Hint (hidden := true) "`intro z hz`"
    Branch
      intro z
      Hint (hidden := true) "`intro hz`"
      intro hz
    intro z hz
    Hint (hidden := true) "`rw [mem_Single.1 {hz}]`"
    rw [mem_Single.1 hz]
    Hint (hidden := true) "`exact {ha}`"
    exact ha

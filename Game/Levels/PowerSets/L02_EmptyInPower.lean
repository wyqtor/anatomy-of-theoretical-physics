import Game.Metadata
import Game.Levels.PowerSets.L01_InSingle

World "PowerSets"
Level 2
Title "The empty set is a subset"

Introduction "`rw [mem_Power]` turns `a ∈ Power x` into `a ⊆ x`. An inclusion you prove as before: take an element.

**Worked example.**

```
-- ⊢ x ∈ Power x
rw [mem_Power]
-- ⊢ x ⊆ x
intro z hz
exact hz
```"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\emptyset \in \mathcal P(x)$. -/
Statement empty_mem_power (x : V) : ∅ ∈ Power x := by
  Hint (hidden := true) "`rw [mem_Power]`"
  rw [mem_Power]
  Hint (hidden := true) "`intro z hz`"
  Branch
    intro z
    Hint (hidden := true) "`intro hz`"
    intro hz
  intro z hz
  Hint "`{hz}` is impossible."
  Hint (hidden := true) "`exact absurd {hz} (not_mem_empty {z})`"
  exact absurd hz (not_mem_empty z)

NewTheorem SchullerZF.mem_Power SchullerZF.not_mem_empty
NewDefinition SchullerZF.Power

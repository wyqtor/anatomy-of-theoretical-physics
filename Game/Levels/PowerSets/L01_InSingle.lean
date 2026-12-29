import Game.Metadata
import Game.Levels.Carving

World "PowerSets"
Level 1
Title "What is certainly in there"

Introduction "Lean finds out by itself which `z` and `x` you mean, so you write the rules without them: `mem_Single.2` and not `(mem_Single …).2`.

**Worked example.**

```
-- ⊢ a ∈ Pair a b
exact mem_Pair.2 (Or.inl rfl)
```"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $a \in \{a\}$ and $b \in \{a, b\}$. -/
Statement (a b : V) : a ∈ Single a ∧ b ∈ Pair a b := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "To *prove* a membership, use the rule from right to left. What is left is an equation."
    Hint (hidden := true) "`exact mem_Single.2 rfl`"
    Branch
      rw [mem_Single]
    exact mem_Single.2 rfl
  · Hint (hidden := true) "`exact mem_Pair.2 (Or.inr rfl)`"
    exact mem_Pair.2 (Or.inr rfl)

NewTheorem SchullerZF.mem_Single SchullerZF.mem_Pair
NewDefinition SchullerZF.Single SchullerZF.Pair

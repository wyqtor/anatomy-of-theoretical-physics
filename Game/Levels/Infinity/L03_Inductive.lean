import Game.Metadata
import Game.Levels.Infinity.L02_ZeroNotSucc

World "Infinity"
Level 3
Title "Inductive sets"

Introduction "The axiom of infinity gives a set that contains `∅`, and with every `y` also `{y}`. Such a set is called **inductive**.

A proof `hJ : IsInductive J` has two parts:

- `hJ.1` is `∅ ∈ J`.
- `hJ.2 y hy` turns `hy : y ∈ J` into `Single y ∈ J`.

**Your turn.** An inductive set contains the number two."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- Every inductive set contains $\{\{\emptyset\}\}$. -/
Statement (J : V) (hJ : IsInductive J) : Single (Single ∅) ∈ J := by
  Hint "Start with zero, and take two steps."
  Hint (strict := true) (hidden := true) "`have h1 := {hJ}.2 ∅ {hJ}.1`"
  Branch
    apply hJ.2
    Hint (hidden := true) "`apply {hJ}.2`"
    apply hJ.2
    Hint (hidden := true) "`exact {hJ}.1`"
    exact hJ.1
  have h1 := hJ.2 ∅ hJ.1
  Hint (hidden := true) "`exact {hJ}.2 (Single ∅) {h1}`"
  exact hJ.2 (Single ∅) h1

NewDefinition SchullerZF.IsInductive

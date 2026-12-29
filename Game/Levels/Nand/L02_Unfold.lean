import Game.Metadata
import Game.Levels.Nand.L01_CountOperators

World "Nand"
Level 2
Title "Open the box"

Introduction "`Nand p q` is defined as `¬ (p ∧ q)`. It is false only if both inputs are true:

| `p` | `q` | `Nand p q` |
|---|---|---|
| F | F | T |
| F | T | T |
| T | F | T |
| T | T | F |

`unfold Nand` replaces the name by its definition.

**Worked example.**

```
-- h : ¬ (r ∧ s) ⊢ Nand r s
unfold Nand
-- ⊢ ¬ (r ∧ s)
exact h
```"

open Schuller

/-- If the first input is false, the gate is on. -/
Statement (p q : Prop) (hnp : ¬ p) : Nand p q := by
  Hint (hidden := true) "`unfold Nand`"
  Branch
    intro h
    Hint "Lean looked through the definition by itself."
    Branch
      apply hnp
      exact h.1
    exact hnp h.1
  unfold Nand
  Hint "A goal that starts with `¬`."
  Hint (hidden := true) "`intro h`"
  intro h
  Hint (hidden := true) "`exact {hnp} {h}.1`"
  Branch
    apply hnp
    Hint (hidden := true) "`exact {h}.1`"
    exact h.1
  exact hnp h.1

NewTactic unfold
NewDefinition Schuller.Nand

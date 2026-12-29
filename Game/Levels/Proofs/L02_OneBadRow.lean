import Game.Metadata
import Game.Levels.Proofs.L01_EveryRow

World "Proofs"
Level 2
Title "One bad row is enough"

Introduction "To show that a formula is *not* a tautology, find one row where it fails.

A row is a function that takes a variable and gives its value. `fun _ => false` is the row in which every variable is `false`.

**Worked example.** `¬ p` isn't a tautology, because it fails where `p` is true:

```
-- ⊢ ¬ Tautology (neg (var 0))
intro h
have hv := h (fun _ => true)
-- hv : eval (fun _ => true) (neg (var 0)) = true
simp [eval] at hv
```

`simp … at hv` calculates in `hv`. If that comes out as `False`, the goal is closed."


open Schuller Schuller.Formula

/-- A variable alone is not a tautology. -/
Statement : ¬ Tautology (var 0) := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint (strict := true) "In which row is `var 0` false?"
  Hint (strict := true) (hidden := true) "`have hv := {h} (fun _ => false)`"
  Branch
    have hv := h (fun _ => true)
    Hint (strict := true) "In this row the variable is true, so nothing goes wrong. Try the other value. `have hv := {h} (fun _ => false)`"
  have hv := h (fun _ => false)
  Hint (hidden := true) "`simp [eval] at {hv}`"
  simp [eval] at hv

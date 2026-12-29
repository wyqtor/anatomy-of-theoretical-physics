import Game.Metadata
import Game.Levels.Predicates

World "Proofs"
Level 1
Title "True in every row"

Introduction "A `Formula` is built from variables `var 0`, `var 1`, … with `neg` (not), `conj` (and) and `impl` (if, then).

A row `v` of a truth table gives each variable the value `true` or `false`. `eval v φ` is the value of `φ` in that row. `Tautology φ` says that this value is `true` in **every** row.

So you prove it like any *for all*: take a row, and calculate with `simp [eval]`.

**Worked example.** Not both `p` and not `p`:

```
-- ⊢ Tautology (neg (conj (var 0) (neg (var 0))))
intro v
simp [eval]
```"


open Schuller Schuller.Formula

/-- $p \Rightarrow p$ is a tautology. -/
Statement : Tautology (impl (var 0) (var 0)) := by
  Hint (hidden := true) "`intro v`"
  intro v
  Hint (hidden := true) "`simp [eval]`"
  simp [eval]

NewDefinition Schuller.Formula Schuller.Formula.var Schuller.Formula.neg Schuller.Formula.conj Schuller.Formula.impl
  Schuller.eval Schuller.Tautology Bool.true Bool.false

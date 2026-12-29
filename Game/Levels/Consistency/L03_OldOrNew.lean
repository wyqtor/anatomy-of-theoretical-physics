import Game.Metadata
import Game.Levels.Consistency.L02_DropTautology

World "Consistency"
Level 3
Title "An old line or the new one"

Introduction "A preparation for the next proof. If a line is in `ls ++ [p]`, it is one of the old lines, or it is the new line `p`.

Two theorems about lists, both of them equivalences, so use them with `.1`:

- `List.mem_append`: `q ∈ ls ++ ms` means `q ∈ ls ∨ q ∈ ms`.
- `List.mem_singleton`: `q ∈ [p]` means `q = p`."


open Schuller Schuller.Formula

/-- Every line of the longer list is an old line, or the new one. -/
Statement line_old_or_new {ls : List Formula} {p q : Formula} (h : q ∈ ls ++ [p]) : q ∈ ls ∨ q = p := by
  Hint (strict := true) (hidden := true) "`rcases List.mem_append.1 {h} with h1 | h2`"
  Branch
    have hc := List.mem_append.1 h
    Hint (hidden := true) "`rcases {hc} with h1 | h2`"
    rcases hc with h1 | h2
  rcases List.mem_append.1 h with h1 | h2
  · Hint (hidden := true) "`left`, then `exact {h1}`"
    left
    Hint (hidden := true) "`exact {h1}`"
    exact h1
  · Hint (hidden := true) "`right`, then `exact List.mem_singleton.1 {h2}`"
    right
    Hint (hidden := true) "`exact List.mem_singleton.1 {h2}`"
    exact List.mem_singleton.1 h2

NewTheorem List.mem_append List.mem_singleton

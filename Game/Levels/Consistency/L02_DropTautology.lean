import Game.Metadata
import Game.Levels.Consistency.L01_MoreAxioms

World "Consistency"
Level 2
Title "Tautologies are useless as axioms"

Introduction "The notes remark that a tautology *obviously* can be removed from the list of axioms. Make it obvious.

The shape is the same as before. Only the case (A) is different. The line was in the longer list `t :: ax`, so it is `t` or one of the others:

```
-- hA : q ∈ t :: ax
rcases List.mem_cons.1 hA with h | h
-- first case:  h : q = t
-- second case: h : q ∈ ax
```"


open Schuller Schuller.Formula

/-- A proof that uses a tautology $t$ as an axiom is also a proof without it. -/
Statement drop_tautology {t : Formula} (ht : Tautology t) {ax ls : List Formula}
    (h : IsProof (t :: ax) ls) : IsProof ax ls := by
  Hint (hidden := true) "`induction {h}`"
  induction h
  · Hint (hidden := true) "`exact IsProof.nil`"
    exact IsProof.nil
  · Hint (hidden := true) "`refine IsProof.snoc {hls_ih} ?_`"
    refine IsProof.snoc hls_ih ?_
    Hint (hidden := true) "`rcases {hq} with hA | hT | hM`"
    rcases hq with hA | hT | hM
    · Hint "The line was an axiom from the **longer** list."
      Hint (strict := true) (hidden := true) "`rcases List.mem_cons.1 {hA} with h | h`"
      Branch
        left
        Hint (strict := true) "Not so fast: if the line is `{t}`, it isn't an axiom any more. Press *Retry* and first find out which axiom it was."
      rcases List.mem_cons.1 hA with h | h
      · Hint "The line is `{t}` itself. Which other reason is available now?"
        Hint (hidden := true) "`right`, `left`, then `rw [{h}]` and `exact {ht}`"
        Branch
          left
          Hint (strict := true) "`{t}` need not be in the shorter list. Press *Retry*. What do you know about `{t}`?"
        right
        Hint (hidden := true) "`left`"
        left
        Hint "Replace the line by `{t}`."
        Hint (hidden := true) "`rw [{h}]`"
        rw [h]
        Hint (hidden := true) "`exact {ht}`"
        exact ht
      · Hint (hidden := true) "`left`, then `exact {h}`"
        left
        Hint (hidden := true) "`exact {h}`"
        exact h
    · Hint (hidden := true) "`right`, `left`, then `exact {hT}`"
      right
      Hint (hidden := true) "`left`"
      left
      Hint (hidden := true) "`exact {hT}`"
      exact hT
    · Hint (hidden := true) "`right`, `right`, then `exact {hM}`"
      right
      Hint (hidden := true) "`right`"
      right
      Hint (hidden := true) "`exact {hM}`"
      exact hM

NewTheorem List.mem_cons

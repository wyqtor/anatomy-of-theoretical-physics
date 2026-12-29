import Game.Metadata
import Game.Levels.Proofs

World "Consistency"
Level 1
Title "Induction on a proof"

Introduction "Suppose you have a proof, and somebody adds an axiom `a`. The proof is still a proof.

Every proof is made with the two rules `nil` and `snoc`. So if you can handle these two, you have handled all proofs. `induction h` sets up exactly that:

1. the empty proof,
2. a proof with one more line. Here you get the **induction hypothesis** `hls_ih`: the claim already holds for the proof without the last line.

In the second case, `hq` is the old reason for the last line, an *or* with three parts. `rcases hq with hA | hT | hM` looks at all three."


open Schuller Schuller.Formula

/-- A proof stays a proof if you add an axiom. -/
Statement {a : Formula} {ax ls : List Formula} (h : IsProof ax ls) : IsProof (a :: ax) ls := by
  Hint (hidden := true) "`induction {h}`"
  induction h
  · Hint "The empty proof."
    Hint (hidden := true) "`exact IsProof.nil`"
    exact IsProof.nil
  · Hint "`hls_ih` is the proof so far. What you still need is a reason for the last line."
    Hint (hidden := true) "`refine IsProof.snoc {hls_ih} ?_`"
    refine IsProof.snoc hls_ih ?_
    Hint "What was the old reason?"
    Hint (hidden := true) "`rcases {hq} with hA | hT | hM`"
    rcases hq with hA | hT | hM
    · Hint "It was an axiom, so it is still one. `simp [{hA}]` can check the membership."
      Hint (hidden := true) "`left`, then `simp [{hA}]`"
      left
      Hint (hidden := true) "`simp [{hA}]`"
      simp [hA]
    · Hint "It was a tautology, and it still is."
      Hint (hidden := true) "`right`, `left`, then `exact {hT}`"
      right
      Hint (hidden := true) "`left`"
      left
      Hint (hidden := true) "`exact {hT}`"
      exact hT
    · Hint "It followed from two earlier lines. They are still there."
      Hint (hidden := true) "`right`, `right`, then `exact {hM}`"
      right
      Hint (hidden := true) "`right`"
      right
      Hint (hidden := true) "`exact {hM}`"
      exact hM

Conclusion "Note the shape: `nil`, then `snoc` with the induction hypothesis, then one case per reason. The next proofs have the same shape."

NewTactic induction

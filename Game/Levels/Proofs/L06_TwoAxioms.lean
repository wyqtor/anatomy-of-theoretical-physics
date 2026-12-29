import Game.Metadata
import Game.Levels.Proofs.L05_TautologyLine

World "Proofs"
Level 6
Title "Two axioms on two lines"

Introduction "A proof with two lines, both of them axioms. Use `proof_add_axiom` twice.

The first time, you start from the empty proof: `proof_add_axiom IsProof.nil ha`. It proves that the list with the one line `a` is a proof."


open Schuller Schuller.Formula

/-- Two axioms, written below each other, are a proof. -/
Statement proof_two_axioms {ax : List Formula} {a b : Formula} (ha : a ∈ ax) (hb : b ∈ ax) :
    IsProof ax [a, b] := by
  Hint (strict := true) (hidden := true) "`have h1 := proof_add_axiom IsProof.nil {ha}`"
  have h1 := proof_add_axiom IsProof.nil ha
  Hint "`{h1}` is the proof so far. Add the second axiom to it."
  Hint (hidden := true) "`exact proof_add_axiom {h1} {hb}`"
  exact proof_add_axiom h1 hb

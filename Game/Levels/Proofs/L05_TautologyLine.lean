import Game.Metadata
import Game.Levels.Proofs.L04_AxiomLine

World "Proofs"
Level 5
Title "Reason (T): a tautology"

Introduction "Schuller writes `ax ⊢ p` and reads it as *`ax` proves `p`*: from the axioms `ax` there is a proof of `p`. In this game it is called `Proves ax p`. It says that there is a list `ls` such that `ls ++ [p]` is a proof, so `p` is the last line.

It is a *there-is*. You offer the lines that come **before** `p`. For a proof with a single line, that is the empty list `[]`.

**The same sign, two uses.** In the worked examples, `⊢` marks an open task: with what stands on the left, prove what stands on the right. Schuller's `⊢` is a claim, and like every claim it can be true or false."


open Schuller Schuller.Formula

/-- Every tautology has a proof without axioms. -/
Statement proof_of_tautology {p : Formula} (hp : Tautology p) : Proves [] p := by
  Hint (hidden := true) "`refine ⟨[], ?_⟩`"
  refine ⟨[], ?_⟩
  Hint "The proof so far is the empty one, `IsProof.nil`."
  Hint (hidden := true) "`refine IsProof.snoc IsProof.nil ?_`"
  refine IsProof.snoc IsProof.nil ?_
  Hint (hidden := true) "Reason (T) is in the middle. `right`"
  Branch
    left
    Hint (strict := true) "There are no axioms in `[]`. Press *Retry* and choose the reason that `{hp}` supplies."
  right
  Hint (hidden := true) "`left`"
  left
  Hint (hidden := true) "`exact {hp}`"
  exact hp

NewDefinition Schuller.Proves

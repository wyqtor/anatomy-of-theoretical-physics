import Game.Metadata
import Game.Levels.Consistency.L04_EveryLine

World "Consistency"
Level 5
Title "Provable means tautology"

Introduction "The notes: all we can prove in propositional logic are tautologies. The converse holds too, and you have shown it already: `proof_of_tautology`.

Propositional logic has no axioms, so nothing stands before the `⊢` in the statement: `⊢ p` says that `p` has a proof without axioms, here `Proves [] p`."


open Schuller Schuller.Formula

/-- $\vdash p$ if, and only if, $p$ is a tautology. -/
Statement proves_iff_tautology (p : Formula) : Proves [] p ↔ Tautology p := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "`Proves` is a *there-is*. Unpack it."
    Hint (hidden := true) "`rintro ⟨ls, h⟩`"
    Branch
      intro packed
      Hint (strict := true) (hidden := true) "`obtain ⟨ls, h⟩ := {packed}`"
      obtain ⟨ls, h⟩ := packed
    rintro ⟨ls, h⟩
    Hint "`{p}` is a line of the proof `{h}`, and every line is a tautology."
    Hint (hidden := true) "`apply every_line_tautology {h}`"
    apply every_line_tautology h
    Hint "Is `{p}` one of the lines?"
    Hint (hidden := true) "`simp`"
    simp
  · Hint (hidden := true) "`exact proof_of_tautology`"
    Branch
      intro h
      Hint (hidden := true) "`exact proof_of_tautology {h}`"
      Branch
        refine ⟨[], ?_⟩
        Hint (hidden := true) "`refine IsProof.snoc IsProof.nil ?_`"
        refine IsProof.snoc IsProof.nil ?_
        Hint (hidden := true) "`right`, `left`, then `exact {h}`"
        Branch
          left
          Hint (strict := true) "There are no axioms in `[]`. Press *Retry* and choose the reason that `{h}` supplies."
        right
        left
        exact h
      exact proof_of_tautology h
    exact proof_of_tautology

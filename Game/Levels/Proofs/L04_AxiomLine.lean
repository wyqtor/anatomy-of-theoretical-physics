import Game.Metadata
import Game.Levels.Proofs.L03_MKeepsTautologies

World "Proofs"
Level 4
Title "Reason (A): an axiom"

Introduction "`IsProof ax ls` says that the list of lines `ls` is a proof from the axioms `ax`. Two rules make proofs:

- `IsProof.nil`: the empty list is a proof.
- `IsProof.snoc h r`: if `h` says that `ls` is a proof, and `r` gives a reason for the line `q`, then `ls ++ [q]` is a proof.

A reason is an *or* with three parts: (A) or ((T) or (M)). So choose with `left` and `right`:

| Reason | Tactics |
|:--|:--|
| (A) `q` is an axiom | `left` |
| (T) `q` is a tautology | `right`, `left` |
| (M) from two earlier lines | `right`, `right` |

**Your turn.** Add one axiom to a proof. Start with `refine IsProof.snoc h ?_`: you have the proof so far, the reason is still missing."


open Schuller Schuller.Formula

/-- An axiom may be written down as the next line. -/
Statement proof_add_axiom {ax ls : List Formula} {p : Formula} (h : IsProof ax ls) (hp : p ∈ ax) :
    IsProof ax (ls ++ [p]) := by
  Hint (hidden := true) "`refine IsProof.snoc {h} ?_`"
  Branch
    apply IsProof.snoc
    · Hint (hidden := true) "`exact {h}`"
      exact h
    · left
      exact hp
  refine IsProof.snoc h ?_
  Hint "Which of the three reasons do you have?"
  Hint (hidden := true) "Reason (A). `left`"
  Branch
    right
    Hint (strict := true) "You only know that `{p}` is an axiom, and that was the left side. Press *Retry*."
  left
  Hint (hidden := true) "`exact {hp}`"
  exact hp

NewDefinition Schuller.IsProof Schuller.ValidLine Schuller.IsProof.snoc Schuller.IsProof.nil

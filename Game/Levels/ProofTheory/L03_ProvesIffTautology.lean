import Game.Metadata
import Game.Levels.ProofTheory.L02_EveryLine

World "ProofTheory"
Level 3
Title "Provable means tautology"

Introduction "`Proves ax p` is Schuller's `ax ⊢ p`: some proof ends in the line `p`. The notes say that all we can prove in
propositional logic are tautologies. The converse holds too."

open Schuller Schuller.Formula

/-- $\vdash p$ if, and only if, $p$ is a tautology. -/
Statement proves_iff_tautology (p : Formula) : Proves [] p ↔ Tautology p := by
  constructor
  · Branch
      intro packed
      Hint (strict := true) "Unpack `{packed}` to get the preceding lines and the proof ending in the formula."
      Hint (strict := true) (hidden := true) "`obtain ⟨ls, h⟩ := {packed}`"
      obtain ⟨ls, h⟩ := packed
    rintro ⟨ls, h⟩
    Hint "`{h}` is a proof whose last line is `{p}`. Use last level, and let `simp` check that `{p}` is one of its lines."
    apply every_line_tautology h
    simp
  · intro h
    Hint "How long is the shortest proof of a tautology? Give the list of the lines that come *before* `{p}`."
    refine ⟨[], ?_⟩
    Hint "`IsProof.snoc` adds a line. It needs the proof so far, here `IsProof.nil`, and a reason: (A) is `Or.inl _`, (T) is `Or.inr (Or.inl _)`."
    Branch
      refine IsProof.snoc IsProof.nil ?_
      left
      Hint (strict := true) "There are no axioms in `[]`. Retry `left`. Which of the other reasons does `{h}` supply?"
    exact IsProof.snoc IsProof.nil (Or.inr (Or.inl h))

NewDefinition Schuller.Proves Schuller.IsProof.snoc Schuller.IsProof.nil

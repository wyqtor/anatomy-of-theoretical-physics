import Game.Metadata

World "ProofTheory"
Level 4
Title "A contradiction proves everything"

Introduction "Suppose that both `s` and `¬ s` are among the axioms. The notes give a proof of an arbitrary `q` with three lines:
`s`, `¬ s`, `q`. Check it."

open Schuller Schuller.Formula

/-- From the axioms $s$ and $\neg s$, every proposition $q$ can be proven. -/
Statement contradictory_axioms (s q : Formula) : Proves [s, neg s] q := by
  Hint "Give the two lines that come before `{q}`."
  Branch
    refine ⟨[], ?_⟩
    Hint (strict := true) "There are no earlier lines to cite. Rule (M) cannot use an axiom until you put it on a line. Retry `refine` with both contradictory axioms in the prefix."
  refine ⟨[s, neg s], ?_⟩
  Hint "Build the proof from the back. `apply IsProof.snoc` splits off the last line and asks you to justify it."
  apply IsProof.snoc
  · Hint "Two lines are left. Lean needs help to see where to cut: `apply IsProof.snoc (ls := [{s}])`."
    apply IsProof.snoc (ls := [s])
    · apply IsProof.snoc (ls := [])
      · exact IsProof.nil
      · Hint "Is `{s}` an axiom? Say which of the three reasons you use, and let `simp` look it up."
        left
        simp
    · left
      simp
  · Hint "The line `{q}` is reason (M). Which two earlier lines do you use?"
    Branch
      left
      Hint (strict := true) "An arbitrary conclusion need not be either axiom. Retry `left`. Look for a reason that uses both earlier lines."
    right
    right
    refine ⟨s, neg s, ?_, ?_, ?_⟩
    · simp
    · simp
    · Hint "Is `{s} ∧ ¬ {s} ⇒ {q}` a tautology? Take a row and evaluate."
      intro v
      simp [eval]

Conclusion "That is why *consistent* is defined as *not everything can be proven*: a contradictory system fails that test for sure."

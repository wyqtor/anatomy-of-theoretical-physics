import Game.Metadata
import Game.Levels.Proofs.L07_ModusPonens

World "Proofs"
Level 8
Title "Boss · A contradiction proves everything"

Introduction "Both `s` and `¬ s` are axioms. Then *any* `q` can be proven. The notes do it with three lines: `s`, `¬ s`, `q`.

It is built like the last proof."


open Schuller Schuller.Formula

/-- From the axioms $s$ and $\neg s$, every proposition $q$ can be proven. -/
Statement contradictory_axioms (s q : Formula) : Proves [s, neg s] q := by
  Hint (hidden := true) "The lines above `{q}` (level 7). `refine ⟨[{s}, neg {s}], ?_⟩`"
  Branch
    refine ⟨[], ?_⟩
    Hint (strict := true) "Then `{q}` would be the first line, and rule (M) has no earlier lines to work with. Press *Retry* and offer both axioms."
  refine ⟨[s, neg s], ?_⟩
  Hint (hidden := true) "Two axioms, then one more line (level 6). `refine IsProof.snoc (proof_two_axioms ?_ ?_) ?_`"
  Branch
    apply IsProof.snoc
    · Hint "Two lines are left, and both are axioms."
      Hint (hidden := true) "`apply proof_two_axioms`"
      Branch
        apply IsProof.snoc (ls := [s])
        · apply IsProof.snoc (ls := [])
          · exact IsProof.nil
          · left
            simp
        · left
          simp
      apply proof_two_axioms
      · simp
      · simp
  refine IsProof.snoc (proof_two_axioms ?_ ?_) ?_
  · Hint (hidden := true) "Is it in the list? `simp`"
    simp
  · Hint (hidden := true) "Is it in the list? `simp`"
    simp
  · Hint (hidden := true) "Reason (M). `right`, and again `right`"
    Branch
      left
      Hint (strict := true) "`{q}` can be anything, so it need not be an axiom. Press *Retry*. You need the reason that uses both earlier lines."
    right
    Hint (hidden := true) "`right`"
    right
    Hint (hidden := true) "`refine ⟨{s}, neg {s}, ?_, ?_, ?_⟩`"
    refine ⟨s, neg s, ?_, ?_, ?_⟩
    · simp
    · simp
    · Hint (hidden := true) "Is `s ∧ ¬ s ⇒ q` a tautology? Take a row (level 1). `intro v`"
      intro v
      Hint (hidden := true) "`simp [eval]`"
      simp [eval]

Conclusion "That is why *consistent* is defined as *not everything can be proven*. A contradictory system fails that test for sure."

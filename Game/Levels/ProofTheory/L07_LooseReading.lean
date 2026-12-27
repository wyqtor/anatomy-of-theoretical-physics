import Game.Metadata

World "ProofTheory"
Level 7
Title "Bonus: a careless rule (M)"

Introduction "The notes say that `q_m ∧ q_n ⇒ q_j` must be *true*. True in which row? Suppose somebody reads it as *true in some row*.
`IsLooseProof` is the notion of proof you get then.

It is a disaster. Show that everything becomes provable, without a single axiom."

open Schuller Schuller.Formula

/-- With the careless reading of (M), every proposition $q$ has a proof without axioms. -/
Statement loose_reading_explodes (q : Formula) : ∃ ls, IsLooseProof [] (ls ++ [q]) := by
  Hint "Look for a proof with four lines. If you could smuggle in `p` and `¬ p`, the last line would be easy. The first line has to be
  an honest tautology."
  Hint (hidden := true) "The lines `p → p`, `p`, `¬ p`, `{q}` work, with `p = var 0`. Give the first three."
  Branch
    refine ⟨[], ?_⟩
    Hint (strict := true) "Even the loose rule needs earlier lines. An arbitrary conclusion cannot be the first line. Retry `refine` and start the prefix with a tautology."
  refine ⟨[impl (var 0) (var 0), var 0, neg (var 0)], ?_⟩
  apply IsLooseProof.snoc
  · apply IsLooseProof.snoc (ls := [impl (var 0) (var 0), var 0])
    · apply IsLooseProof.snoc (ls := [impl (var 0) (var 0)])
      · apply IsLooseProof.snoc (ls := [])
        · exact IsLooseProof.nil
        · Hint "The honest line."
          right
          left
          intro v
          simp [eval]
      · Hint "The line `p`. Use the first line twice, and pick a row in which `p` is true."
        right
        right
        refine ⟨impl (var 0) (var 0), impl (var 0) (var 0), ?_, ?_, fun _ => true, ?_⟩
        · simp
        · simp
        · simp [eval]
    · Hint "The line `¬ p`. Which row makes it true?"
      right
      right
      refine ⟨impl (var 0) (var 0), impl (var 0) (var 0), ?_, ?_, fun _ => false, ?_⟩
      · simp
      · simp
      · simp [eval]
  · Hint "The last line follows from `p` and `¬ p`, as in the level about contradictory axioms."
    right
    right
    refine ⟨var 0, neg (var 0), ?_, ?_, fun _ => true, ?_⟩
    · simp
    · simp
    · simp [eval]

Conclusion "Each step was fine in *its own* row, but the rows did not match. Rule (M) is only safe if `q_m ∧ q_n ⇒ q_j` is a tautology."

NewDefinition Schuller.IsLooseProof Schuller.IsLooseProof.snoc Schuller.IsLooseProof.nil

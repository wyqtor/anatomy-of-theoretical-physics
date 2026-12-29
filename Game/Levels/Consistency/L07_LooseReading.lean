import Game.Metadata
import Game.Levels.Consistency.L06_Consistency

World "Consistency"
Level 7
Title "Bonus · A careless rule (M)"

Introduction "The notes say that `q_m ∧ q_n ⇒ q_j` must be *true*. True in which row? Suppose somebody reads it as *true in some row*. `IsLooseProof` is the notion of proof you get then.

It is a disaster: everything becomes provable, without a single axiom. Show it with these four lines, where `p` is `var 0`:

| Line | Loose reason |
|:--|:--|
| `p ⇒ p` | an honest tautology |
| `p` | (M) from line 1, in a row where `p` is true |
| `¬ p` | (M) from line 1, in a row where `p` is false |
| `q` | (M) from lines 2 and 3 |

This level is long, and nothing later needs it. The loose (M) wants six things in brackets: two lines, two memberships, a row, and the value in that row."


open Schuller Schuller.Formula

/-- With the careless reading of (M), every proposition $q$ has a proof without axioms. -/
Statement loose_reading_explodes (q : Formula) : ∃ ls, IsLooseProof [] (ls ++ [q]) := by
  Hint "Offer the first three lines."
  Hint (hidden := true) "`refine ⟨[impl (var 0) (var 0), var 0, neg (var 0)], ?_⟩`"
  Branch
    refine ⟨[], ?_⟩
    Hint (strict := true) "Even the loose rule needs earlier lines, and `{q}` can be anything. Press *Retry* and start with a tautology."
  refine ⟨[impl (var 0) (var 0), var 0, neg (var 0)], ?_⟩
  Hint "Take off the last line."
  Hint (hidden := true) "`apply IsLooseProof.snoc`"
  apply IsLooseProof.snoc
  · Hint "Three lines are left. From now on tell Lean where to cut, by naming the lines that remain."
    Hint (hidden := true) "`apply IsLooseProof.snoc (ls := [impl (var 0) (var 0), var 0])`"
    apply IsLooseProof.snoc (ls := [impl (var 0) (var 0), var 0])
    · Hint (hidden := true) "`apply IsLooseProof.snoc (ls := [impl (var 0) (var 0)])`"
      apply IsLooseProof.snoc (ls := [impl (var 0) (var 0)])
      · Hint (hidden := true) "`apply IsLooseProof.snoc (ls := [])`"
        apply IsLooseProof.snoc (ls := [])
        · Hint (hidden := true) "`exact IsLooseProof.nil`"
          exact IsLooseProof.nil
        · Hint "The honest line."
          Hint (hidden := true) "`right`, `left`, `intro v`, `simp [eval]`"
          right
          Hint (hidden := true) "`left`"
          left
          Hint (hidden := true) "`intro v`"
          intro v
          Hint (hidden := true) "`simp [eval]`"
          simp [eval]
      · Hint "The line `p`. Use the first line twice, and pick a row in which `p` is true."
        Hint (hidden := true) "`right`, `right`, then `refine ⟨impl (var 0) (var 0), impl (var 0) (var 0), ?_, ?_, fun _ => true, ?_⟩`"
        right
        Hint (hidden := true) "`right`"
        right
        Hint (hidden := true) "`refine ⟨impl (var 0) (var 0), impl (var 0) (var 0), ?_, ?_, fun _ => true, ?_⟩`"
        refine ⟨impl (var 0) (var 0), impl (var 0) (var 0), ?_, ?_, fun _ => true, ?_⟩
        · simp
        · Hint (hidden := true) "`simp`"
          simp
        · Hint (hidden := true) "`simp [eval]`"
          simp [eval]
    · Hint "The line `¬ p`. The same again, in a row that makes it true."
      Hint (hidden := true) "`right`, `right`, then `refine ⟨impl (var 0) (var 0), impl (var 0) (var 0), ?_, ?_, fun _ => false, ?_⟩`"
      right
      Hint (hidden := true) "`right`"
      right
      Hint (hidden := true) "`refine ⟨impl (var 0) (var 0), impl (var 0) (var 0), ?_, ?_, fun _ => false, ?_⟩`"
      refine ⟨impl (var 0) (var 0), impl (var 0) (var 0), ?_, ?_, fun _ => false, ?_⟩
      · simp
      · Hint (hidden := true) "`simp`"
        simp
      · Hint (hidden := true) "`simp [eval]`"
        simp [eval]
  · Hint "The last line follows from `p` and `¬ p`. Any row will do."
    Hint (hidden := true) "`right`, `right`, then `refine ⟨var 0, neg (var 0), ?_, ?_, fun _ => true, ?_⟩`"
    right
    Hint (hidden := true) "`right`"
    right
    Hint (hidden := true) "`refine ⟨var 0, neg (var 0), ?_, ?_, fun _ => true, ?_⟩`"
    refine ⟨var 0, neg (var 0), ?_, ?_, fun _ => true, ?_⟩
    · Hint (hidden := true) "`simp`"
      simp
    · Hint (hidden := true) "`simp`"
      simp
    · Hint (hidden := true) "`simp [eval]`"
      simp [eval]

Conclusion "Each step was fine in *its own* row, but the rows did not match. Rule (M) is only safe if `q_m ∧ q_n ⇒ q_j` is a tautology."

NewDefinition Schuller.IsLooseProof Schuller.IsLooseProof.snoc Schuller.IsLooseProof.nil

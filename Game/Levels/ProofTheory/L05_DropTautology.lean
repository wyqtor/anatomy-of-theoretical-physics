import Game.Metadata

World "ProofTheory"
Level 5
Title "Tautologies are useless as axioms"

Introduction "The notes remark that a tautology *obviously* can be removed from the list of axioms. Make it obvious."

open Schuller Schuller.Formula

/-- A proof that uses a tautology $t$ as an axiom is also a proof without it. -/
Statement drop_tautology {t : Formula} (ht : Tautology t) {ax ls : List Formula}
    (h : IsProof (t :: ax) ls) : IsProof ax ls := by
  Hint "This is a statement about all proofs. Which tool handles those?"
  induction h
  · exact IsProof.nil
  · Hint "Keep the shorter proof, and re-justify the last line: `refine IsProof.snoc hls_ih ?_`."
    refine IsProof.snoc hls_ih ?_
    rcases hq with hA | hT | hM
    · Hint "The line was an axiom from the *longer* list. `rcases List.mem_cons.1 {hA} with h | h` asks whether it was `{t}` or one of the others."
      rcases List.mem_cons.1 hA with h | h
      · Hint "If the line is `{t}` itself, which other reason is available?"
        Branch
          left
          Hint (strict := true) "The old proof could cite the removed axiom. Membership in the shorter list no longer follows. Retry `left` and use the fact that the removed formula is a tautology."
        right
        left
        rw [h]
        exact ht
      · left
        exact h
    · right
      left
      exact hT
    · right
      right
      exact hM

NewTheorem List.mem_cons

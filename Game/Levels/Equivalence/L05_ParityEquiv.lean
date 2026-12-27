import Game.Metadata

World "Equivalence"
Level 5
Title "Even differences"

Introduction "The example from the notes: on `ℤ`, let `m ~ n` if `n - m` is even. `SameParity m n` is the statement `∃ k, n - m = 2 * k`."

open Schuller

/-- $m \sim n :\Leftrightarrow n - m \in 2\mathbb Z$ is an equivalence relation. -/
Statement parity_equiv : Equivalence SameParity := by
  Hint "Three properties, three goals: `refine ⟨?_, ?_, ?_⟩`."
  refine ⟨?_, ?_, ?_⟩
  · intro m
    Hint "`{m} - {m}` is twice what?"
    refine ⟨0, ?_⟩
    simp
  · rintro m n ⟨k, hk⟩
    Branch
      refine ⟨k, ?_⟩
      Hint (strict := true) "Swapping the integers reverses their difference. Keeping the same witness only works when the difference vanishes. Retry `refine` and change its sign."
    refine ⟨-k, ?_⟩
    linarith
  · rintro m n p ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    linarith

NewDefinition Schuller.SameParity Equivalence

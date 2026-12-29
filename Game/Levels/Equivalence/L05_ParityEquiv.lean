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
  · Branch
      intro m n packed
      Hint (strict := true) "Unpack `{packed}` to find the integer that witnesses evenness. What happens to its sign when you reverse the difference?"
      Hint (strict := true) (hidden := true) "`obtain ⟨k, hk⟩ := {packed}`"
      obtain ⟨k, hk⟩ := packed
    rintro m n ⟨k, hk⟩
    Branch
      refine ⟨k, ?_⟩
      Hint (strict := true) "Swapping the integers reverses their difference. Keeping the same witness only works when the difference vanishes. Retry `refine` and change its sign."
    refine ⟨-k, ?_⟩
    linarith
  · Branch
      intro m n p h₁
      Hint (strict := true) "Unpack `{h₁}` to get the first integer and its equation."
      Hint (strict := true) (hidden := true) "`obtain ⟨k, hk⟩ := {h₁}`"
      obtain ⟨k, hk⟩ := h₁
      Hint (strict := true) "Take the second relation next."
      Hint (strict := true) (hidden := true) "`intro h₂`"
      intro h₂
      Hint (strict := true) "Unpack `{h₂}` for the second integer."
      Hint (strict := true) (hidden := true) "`obtain ⟨l, hl⟩ := {h₂}`"
      obtain ⟨l, hl⟩ := h₂
    Branch
      intro m n p h₁ h₂
      Hint (strict := true) "Unpack `{h₁}` to get the first integer and its equation."
      Hint (strict := true) (hidden := true) "`obtain ⟨k, hk⟩ := {h₁}`"
      obtain ⟨k, hk⟩ := h₁
    rintro m n p ⟨k, hk⟩ ⟨l, hl⟩
    Hint "The two differences add to the full difference. How do their witnesses combine?"
    Hint (hidden := true) "`refine ⟨{k} + {l}, ?_⟩`"
    refine ⟨k + l, ?_⟩
    linarith

NewDefinition Schuller.SameParity Equivalence

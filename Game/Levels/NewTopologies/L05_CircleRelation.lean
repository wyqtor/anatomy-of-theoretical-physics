import Game.Metadata

World "NewTopologies"
Level 5
Title "Winding up the line"

Introduction "The circle as a quotient: `x ~ y` if `x = y + 2πn` for some integer `n`. In Lean this is `SameAngle x y`."

open Schuller

/-- $x \sim y :\Leftrightarrow \exists\, n \in \mathbb Z : x = y + 2 \pi n$ is an equivalence relation on $\mathbb R$. -/
Statement circle_relation : Equivalence SameAngle := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine ⟨0, ?_⟩
    simp
  · rintro x y ⟨n, hn⟩
    Hint "Which integer takes you back? After `refine`, use `push_cast` to turn the integer into a real number, term by term."
    Branch
      refine ⟨n, ?_⟩
      Hint (strict := true) "Exchanging the angles reverses the direction of every full turn. Retry `refine` and reverse the sign of the turn count."
    refine ⟨-n, ?_⟩
    push_cast
    linarith
  · rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    push_cast
    linarith

NewTactic push_cast
NewDefinition Schuller.SameAngle

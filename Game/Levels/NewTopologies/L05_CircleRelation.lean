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
  · Branch
      intro x y packed
      Hint (strict := true) "How many turns separate the angles? Unpack `{packed}` to get the integer and its equation."
      Hint (strict := true) (hidden := true) "`obtain ⟨n, hn⟩ := {packed}`"
      obtain ⟨n, hn⟩ := packed
    rintro x y ⟨n, hn⟩
    Hint "Which integer takes you back? After `refine`, use `push_cast` to turn the integer into a real number, term by term."
    Branch
      refine ⟨n, ?_⟩
      Hint (strict := true) "Exchanging the angles reverses the direction of every full turn. Retry `refine` and reverse the sign of the turn count."
    refine ⟨-n, ?_⟩
    push_cast
    linarith
  · Branch
      intro x y z h₁
      Hint (strict := true) "Unpack `{h₁}` to get the first turn count and its equation."
      Hint (strict := true) (hidden := true) "`obtain ⟨n, hn⟩ := {h₁}`"
      obtain ⟨n, hn⟩ := h₁
      Hint (strict := true) "Take the second relation next."
      Hint (strict := true) (hidden := true) "`intro h₂`"
      intro h₂
      Hint (strict := true) "Unpack `{h₂}` for the second turn count."
      Hint (strict := true) (hidden := true) "`obtain ⟨m, hm⟩ := {h₂}`"
      obtain ⟨m, hm⟩ := h₂
    Branch
      intro x y z h₁ h₂
      Hint (strict := true) "Unpack `{h₁}` to get the first turn count and its equation."
      Hint (strict := true) (hidden := true) "`obtain ⟨n, hn⟩ := {h₁}`"
      obtain ⟨n, hn⟩ := h₁
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    Hint "The trip goes through the middle angle. How do you combine the two turn counts?"
    Hint (hidden := true) "`refine ⟨{n} + {m}, ?_⟩`"
    refine ⟨n + m, ?_⟩
    push_cast
    linarith

NewTactic push_cast
NewDefinition Schuller.SameAngle

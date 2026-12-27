import Game.Metadata

World "Equivalence"
Level 7
Title "Addition is well defined"

Introduction "We would like to add classes by adding representatives: `[a] ⊕ [b] := [a + b]`. That is only a definition if the result does not depend on which representatives you use."

open Schuller

/-- If $a \sim a'$ and $b \sim b'$, then $a + b \sim a' + b'$. -/
Statement add_well_defined {a a' b b' : ℤ} (ha : SameParity a a') (hb : SameParity b b') :
    SameParity (a + b) (a' + b') := by
  Hint "Name the two numbers hidden in `{ha}` and `{hb}`."
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  Branch
    refine ⟨m, ?_⟩
    Hint (strict := true) "That witness accounts for the first difference only. Retry `refine`. How do the two differences combine when you add the representatives?"
  refine ⟨m + n, ?_⟩
  linarith

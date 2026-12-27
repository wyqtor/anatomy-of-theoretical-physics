import Game.Metadata

World "Continuity"
Level 3
Title "One after the other"

Introduction "This one is not in the notes, but you will need it from the next lecture on. In analysis, the proof takes a paragraph of `ε` and `δ`."

open Schuller

/-- If $\varphi$ and $\psi$ are continuous, so is $\psi \circ \varphi$. -/
Statement cont_comp {M N P : Type} {OM : Set (Set M)} {ON : Set (Set N)} {OP : Set (Set P)} (φ : M → N) (ψ : N → P)
    (hφ : IsCont OM ON φ) (hψ : IsCont ON OP ψ) : IsCont OM OP (ψ ∘ φ) := by
  Branch
    unfold IsCont
    Hint (strict := true) "Start with an open set in the final space. Pull it back through `{ψ}` first and `{φ}` second. Keep going with `intro S hS`, or undo `unfold` for the compact version."
  intro S hS
  Hint (strict := true) "The pre-image of `{S}` under `{ψ} ∘ {φ}` is `{φ} ⁻¹' ({ψ} ⁻¹' {S})`, by definition."
  Branch
    have mid := hψ S hS
    Hint (strict := true) "You have an open set in the middle space. No undo needed. Feed `{mid}` to the continuity proof for the first map."
  exact hφ _ (hψ S hS)

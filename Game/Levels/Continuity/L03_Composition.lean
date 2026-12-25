import Game.Metadata

World "Continuity"
Level 3
Title "One after the other"

Introduction "This one is not in the notes, but you will need it from the next lecture on. In analysis, the proof takes a paragraph of `ε` and `δ`."

open Schuller

/-- If $\varphi$ and $\psi$ are continuous, so is $\psi \circ \varphi$. -/
Statement cont_comp {M N P : Type} {OM : Set (Set M)} {ON : Set (Set N)} {OP : Set (Set P)} (φ : M → N) (ψ : N → P)
    (hφ : IsCont OM ON φ) (hψ : IsCont ON OP ψ) : IsCont OM OP (ψ ∘ φ) := by
  intro S hS
  Hint "The pre-image of `{S}` under `{ψ} ∘ {φ}` is `{φ} ⁻¹' ({ψ} ⁻¹' {S})`, by definition."
  exact hφ _ (hψ S hS)

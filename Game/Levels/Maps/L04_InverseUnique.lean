import Game.Metadata

World "Maps"
Level 4
Title "There is only one inverse"

Introduction "The notes say that `φ⁻¹` is *uniquely* defined by the two equations. In fact, any left inverse equals any right inverse."

/-- If $\psi \circ \varphi = \mathrm{id}_A$ and $\varphi \circ \chi = \mathrm{id}_B$, then $\psi = \chi$. -/
Statement inverse_unique {A B : Type} (φ : A → B) (ψ χ : B → A) (h : ψ ∘ φ = id) (k : φ ∘ χ = id) :
    ψ = χ := by
  Branch
    exfalso
    Hint (strict := true) "A left inverse and a right inverse can coexist. Undo `exfalso`. Compare the two maps at one input and look at the result of applying all three maps in succession."
  funext b
  Hint "Compute `{ψ} ({φ} ({χ} {b}))` in two ways. An equation between maps gives an equation at every point:
  `have e1 : {ψ} ({φ} ({χ} {b})) = {χ} {b} := congrFun {h} ({χ} {b})`."
  have e1 : ψ (φ (χ b)) = χ b := congrFun h (χ b)
  have e2 : φ (χ b) = b := congrFun k b
  rw [e2] at e1
  exact e1

Conclusion "This is associativity at work: `ψ = ψ ∘ (φ ∘ χ) = (ψ ∘ φ) ∘ χ = χ`."

NewTheorem congrFun

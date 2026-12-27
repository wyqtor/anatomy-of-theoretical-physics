import Game.Metadata

World "Maps"
Level 3
Title "A bijection has an inverse"

Introduction "*Injective* means that different elements have different images: `φ a₁ = φ a₂ → a₁ = a₂`. *Surjective* means that every `b` is hit:
`∃ a, φ a = b`."

/-- If $\varphi : A \to B$ is injective and surjective, there is a map $\psi$ with $\psi \circ \varphi = \mathrm{id}_A$ and
$\varphi \circ \psi = \mathrm{id}_B$. -/
Statement inverse_exists {A B : Type} (φ : A → B) (hi : Function.Injective φ)
    (hs : Function.Surjective φ) : ∃ ψ : B → A, ψ ∘ φ = id ∧ φ ∘ ψ = id := by
  Hint "Where should `ψ` send `b`? Which hypothesis promises that there is something suitable? You know the tactic that collects promises."
  choose ψ hψ using hs
  refine ⟨ψ, ?_, ?_⟩
  · funext a
    Hint "You know something about `{φ} ({ψ} b)`, but the goal has them the other way round. `apply {hi}` lets you compare images instead."
    Branch
      exfalso
      Hint (strict := true) "A bijection can have a right inverse, for instance the identity. Retry `exfalso`. What does injectivity let you apply to both sides of the goal?"
    apply hi
    exact hψ (φ a)
  · funext b
    exact hψ b

Conclusion "Surjectivity gave the map, injectivity made it the inverse on the other side as well."

NewDefinition Function.Injective Function.Surjective id

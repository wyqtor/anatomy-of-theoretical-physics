import Game.Metadata

World "TangentSpace"
Level 1
Title "The commutator of derivations"

variable {K A : Type} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- If $D_1, D_2$ are derivations, so is $[D_1, D_2] = D_1 \circ D_2 - D_2 \circ D_1$. -/
Statement commutator_isDerivation (D₁ D₂ : A →ₗ[K] A)
    (h₁ : IsDerivation D₁) (h₂ : IsDerivation D₂) :
    IsDerivation (D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁) := by
  Hint "Unfold `IsDerivation` everywhere so you can rewrite with the Leibniz rules."
  Branch
    unfold IsDerivation
    Hint (strict := true) "Only the goal has been expanded. To rewrite with both Leibniz rules, also unfold `IsDerivation` at `{h₁}` and `{h₂}`, or undo `unfold` and use `unfold IsDerivation at *`."
  Branch
    exfalso
    Hint (strict := true) "Both maps could be zero derivations. There is no contradiction here. Undo `exfalso`. Expand the Leibniz rule in the goal and both hypotheses."
  unfold IsDerivation at *
  intro v w
  Hint "Expand: `simp only` with the Leibniz rules, `map_add`, and the distributive laws."
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, h₁, h₂, map_add, mul_sub, sub_mul]
  Hint "Four cross terms cancel in pairs, as in the notes. `abel` does the bookkeeping."
  abel

Conclusion "No associativity was used: Schuller's algebras are general, and so is `NonUnitalNonAssocRing`."

NewTactic abel unfold
NewTheorem map_add mul_sub sub_mul LinearMap.sub_apply LinearMap.comp_apply
NewDefinition IsDerivation

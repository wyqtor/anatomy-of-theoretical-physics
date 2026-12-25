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
  unfold IsDerivation at *
  intro v w
  Hint "Expand: `simp only` with the Leibniz rules, `map_add`, and the distributive laws."
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, h₁, h₂, map_add, mul_sub, sub_mul]
  Hint "Four cross terms cancel in pairs, as in the notes. `abel` does the bookkeeping."
  abel

Conclusion "No associativity was used: Schuller's algebras are general, and so is `NonUnitalNonAssocRing`."

NewTactic unfold abel
NewTheorem map_add mul_sub sub_mul LinearMap.sub_apply LinearMap.comp_apply
NewDefinition IsDerivation

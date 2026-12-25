import Game.Metadata

World "Maps"
Level 11
Title "Finite sets are not infinite"

Introduction "It would be embarrassing if Hilbert's trick worked for a hotel with ten rooms. In Lean, `[Finite A]` says that `A` can be numbered `1, …, N`.

Suppose `φ` is an injective map from a finite `A` into a subset `B`. Then `B` is not a proper subset."

/-- If $A$ is finite and $\varphi : A \to B \subseteq A$ is injective, then $B = A$. -/
Statement finite_not_infinite {A : Type} [Finite A] (B : Set A) (φ : A → A) (hB : ∀ a, φ a ∈ B)
    (hi : Function.Injective φ) : B = Set.univ := by
  Hint "The pigeonhole principle for maps from a finite set to itself: `Finite.injective_iff_surjective`. Use its direction `.1` on `{hi}`."
  have hs := Finite.injective_iff_surjective.1 hi
  ext a
  constructor
  · intro ha
    exact trivial
  · intro ha
    Hint "Where does `{a}` come from?"
    obtain ⟨a', ha'⟩ := hs a
    rw [← ha']
    exact hB a'

NewTheorem Finite.injective_iff_surjective

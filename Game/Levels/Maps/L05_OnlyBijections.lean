import Game.Metadata

World "Maps"
Level 5
Title "Only bijections have inverses"

/-- A map with a two-sided inverse is injective and surjective. -/
Statement only_bijections {A B : Type} (φ : A → B) (ψ : B → A) (h : ψ ∘ φ = id) (k : φ ∘ ψ = id) :
    Function.Injective φ ∧ Function.Surjective φ := by
  constructor
  · intro a a' haa
    Hint "Undo `{φ}` on both sides. First note the two instances of `{h}` that you need."
    have e1 : ψ (φ a) = a := congrFun h a
    have e2 : ψ (φ a') = a' := congrFun h a'
    rw [← e1, haa, e2]
  · intro b
    Hint "Which element is sent to `{b}`?"
    exact ⟨ψ b, congrFun k b⟩

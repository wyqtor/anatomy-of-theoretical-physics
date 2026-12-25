import Game.Metadata

World "Maps"
Level 2
Title "Composition is associative"

Introduction "`(ψ ∘ φ) a` means `ψ (φ a)`: first `φ`, then `ψ`."

/-- $\xi \circ (\psi \circ \varphi) = (\xi \circ \psi) \circ \varphi$. -/
Statement comp_associative {A B C D : Type} (φ : A → B) (ψ : B → C) (ξ : C → D) :
    ξ ∘ (ψ ∘ φ) = (ξ ∘ ψ) ∘ φ := by
  Hint "When are two maps equal? If they agree on every element: `funext a`."
  funext a
  Hint "Write out both sides in your head, as in the notes. What do you get?"
  rfl

Conclusion "Both sides send `a` to `ξ(ψ(φ(a)))`."

NewTactic funext

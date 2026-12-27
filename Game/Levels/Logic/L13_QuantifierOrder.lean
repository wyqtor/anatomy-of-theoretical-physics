import Game.Metadata

World "Logic"
Level 13
Title "One for all, or one for each"

Introduction "Compare *there is a key that opens every door* with *every door has a key that opens it*. One of them is stronger."

/-- $(\exists y : \forall x : P(x,y)) \Rightarrow (\forall x : \exists y : P(x,y))$. -/
Statement exists_forall_swap {X Y : Type} (P : X → Y → Prop) (h : ∃ y, ∀ x, P x y) :
    ∀ x, ∃ y, P x y := by
  Hint "Get hold of the master key first."
  obtain ⟨y, hy⟩ := h
  intro x
  Hint "Which `y` do you offer for `{x}`?"
  Hint (hidden := true) "`{hy} {x}` is a proof of `{P} {x} {y}`, so `exact ⟨{y}, {hy} {x}⟩`."
  exact ⟨y, hy x⟩

Conclusion "The witness you gave did not depend on `x`. That is exactly what the stronger statement promises."

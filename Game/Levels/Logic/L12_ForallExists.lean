import Game.Metadata

World "Logic"
Level 12
Title "For all, from there exists"

/-- $(\forall x : P(x)) \Leftrightarrow \neg(\exists x : \neg P(x))$. -/
Statement forall_iff_not_exists {X : Type} (P : X → Prop) : (∀ x, P x) ↔ ¬ ∃ x, ¬ P x := by
  constructor
  · rintro h ⟨x, hx⟩
    exact hx (h x)
  · Hint "Take an arbitrary `x`. What would `¬ {P} x` hand you?"
    intro h x
    by_contra hx
    exact h ⟨x, hx⟩

Conclusion "This is the corollary in the notes. In words: *all swans are white* means *there is no swan that is not white*."

import Game.Metadata

World "Equivalence"
Level 1
Title "Are you your own sibling?"

Introduction "An equivalence relation is reflexive, symmetric and transitive. The notes offer an example that is supposed to be symmetric and transitive but *not* reflexive:
`p` is a sibling of `q`.

Take two siblings, Ann and Bob. Ann is a sibling of Bob, Bob is a sibling of Ann. What does transitivity say now?"

/-- If a relation is symmetric and transitive, and nobody is related to themselves, then nobody is related to anybody. -/
Statement siblings {M : Type} (r : M → M → Prop) (hsymm : ∀ p q, r p q → r q p)
    (htrans : ∀ p q s, r p q ∧ r q s → r p s) (hirr : ∀ p, ¬ r p p) : ¬ ∃ p q, r p q := by
  Branch
    intro packed
    Hint (strict := true) "Who are the two siblings? Unpack `{packed}` to get both people and the relation between them."
    Hint (strict := true) (hidden := true) "`obtain ⟨p, q, h⟩ := {packed}`"
    obtain ⟨p, q, h⟩ := packed
  rintro ⟨p, q, h⟩
  Hint "Who objects to `{r} {p} {p}`?"
  apply hirr p
  exact htrans p q p ⟨h, hsymm p q h⟩

Conclusion "So the example in the notes is wrong: *sibling* is not transitive. Symmetric and transitive relations *can* fail to be reflexive, but only because of elements that are
related to nothing at all."

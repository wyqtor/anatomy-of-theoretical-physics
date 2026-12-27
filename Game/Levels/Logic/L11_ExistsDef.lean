import Game.Metadata

World "Logic"
Level 11
Title "What *there exists* means"

Introduction "Schuller takes `∀` as basic and *defines* `∃ x : P(x)` as `¬ ∀ x : ¬ P(x)`. Lean does it differently: a proof of
`∃ x, P x` is a pair `⟨x, hx⟩` made of a *witness* and a proof that it works. Show that the two agree."

/-- $(\exists x : P(x)) \Leftrightarrow \neg(\forall x : \neg P(x))$. -/
Statement exists_def {X : Type} (P : X → Prop) : (∃ x, P x) ↔ ¬ ∀ x, ¬ P x := by
  constructor
  · Hint "Take the witness apart in the same breath: `rintro ⟨x, hx⟩ h`."
    rintro ⟨x, hx⟩ h
    Hint "`{h}` holds for every element. Try it on your witness."
    Hint (hidden := true) "A *for all* is a function too. `{h} {x}` is a proof of `¬ {P} {x}`, and that one waits for `{hx}`. So `exact {h} {x} {hx}`: two inputs, one
    after the other, and no parentheses."
    exact h x hx
  · intro h
    Hint "You have no witness to offer. So suppose there is none."
    by_contra hne
    Hint "`{h}` turns a proof of `∀ x, ¬ {P} x` into a contradiction. `apply {h}` asks you for that proof."
    apply h
    intro x hx
    Hint "Now you do have a witness. Who said there is none?"
    Hint (hidden := true) "`exact {hne} ⟨{x}, {hx}⟩`"
    exact hne ⟨x, hx⟩

Conclusion "From here on, `∃` is the same thing in the notes and in Lean."

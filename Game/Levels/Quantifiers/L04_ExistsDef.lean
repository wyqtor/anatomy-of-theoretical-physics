import Game.Metadata

World "Quantifiers"
Level 4
Title "What existence means"

Introduction "Schuller defines existence by ruling out universal failure. Lean lets you present a witness. Show that these accounts agree in classical logic.

Read `¬ ∀ x, ¬ P x` from the outside in. It denies the claim that every candidate fails."

/-- $(\exists x,\ P(x)) \Leftrightarrow \neg(\forall x,\ \neg P(x))$. -/
Statement exists_def {X : Type} (P : X → Prop) : (∃ x, P x) ↔ ¬ ∀ x, ¬ P x := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "How many successes does it take to refute universal failure?"
    Hint (hidden := true) "`rintro ⟨x, hx⟩ h`"
    Branch
      intro packed
      Hint (strict := true) "Unpack `{packed}` to name the successful candidate and the proof of success."
      Hint (strict := true) (hidden := true) "`obtain ⟨x, hx⟩ := {packed}`"
      obtain ⟨x, hx⟩ := packed
      Hint (strict := true) "Now introduce the claim of universal failure."
      Hint (strict := true) (hidden := true) "`intro h`"
      intro h
    Branch
      intro packed h
      Hint (strict := true) "Unpack `{packed}` to name the successful candidate and the proof of success."
      Hint (strict := true) (hidden := true) "`obtain ⟨x, hx⟩ := {packed}`"
      obtain ⟨x, hx⟩ := packed
    rintro ⟨x, hx⟩ h
    Hint "Test the universal claim on the witness."
    Hint (hidden := true) "`exact {h} {x} {hx}`. The first input produces a denial that takes the second input."
    exact h x hx
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint "You have no candidate to offer. Could there be none?"
    Hint (hidden := true) "`by_contra hne`"
    by_contra hne
    Hint "What input would make `{h}` produce a contradiction?"
    Hint (hidden := true) "`apply {h}`"
    apply h
    Hint (hidden := true) "`intro x hx`"
    intro x hx
    Hint "You can now build exactly what `{hne}` forbids."
    Hint (hidden := true) "`exact {hne} ⟨{x}, {hx}⟩`"
    exact hne ⟨x, hx⟩

Conclusion "The forward proof can point to a successful candidate. The reverse proof used classical reasoning to establish existence without giving an algorithm for finding one."

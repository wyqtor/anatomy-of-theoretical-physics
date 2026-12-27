import Game.Metadata

World "Logic"
Level 24
Title "No counterexample"

Introduction "“Every swan is white” and “There is no swan that is not white.” Prove the equivalence for any predicate.

Lean lets a quantifier reach as far to the right as possible. Compare `(∀ x, P x) ↔ R` with `∀ x, (P x ↔ R)`. The parentheses on the left of this level matter."

/-- $(\forall x,\ P(x)) \Leftrightarrow \neg(\exists x,\ \neg P(x))$. -/
Statement forall_iff_not_exists {X : Type} (P : X → Prop) : (∀ x, P x) ↔ ¬ ∃ x, ¬ P x := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "Accept a universal proof and a counterexample with `rintro h ⟨x, hx⟩`."
    rintro h ⟨x, hx⟩
    Hint (strict := true) "Put both claims to the test on the very same object."
    Hint (strict := true) (hidden := true) "`exact {hx} ({h} {x})`. The parentheses make the result of `{h} {x}` the input to `{hx}`."
    Branch
      have h1 := h x
      Hint (hidden := true) "`exact {hx} {h1}`"
      exact hx h1
    Branch
      apply hx
      Hint (hidden := true) "`exact {h} {x}`"
      exact h x
    exact hx (h x)
  · Hint "What would one failure give you?"
    Hint (hidden := true) "`intro h x`"
    intro h x
    Hint (hidden := true) "`by_contra hx`"
    by_contra hx
    Hint (hidden := true) "`exact {h} ⟨{x}, {hx}⟩`"
    exact h ⟨x, hx⟩

Conclusion "The counterexample carries an object together with a reason the claim fails there. This is the same structure as a successful witness, with the predicate negated."

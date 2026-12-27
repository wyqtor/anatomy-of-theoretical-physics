import Game.Metadata

World "Logic"
Level 4
Title "Run an implication backwards"

Introduction "A fired detector triggers a log entry. The detector fired. Prove that the log entry exists.

If `f : p → q` and `a : p`, then `f a` is a proof of `q`. You can also work backwards. With goal `q`, `apply f` changes your task to supplying the input `p`. Predict the new goal before trying it."

/-- $(p \wedge (p \Rightarrow q)) \Rightarrow q$ (modus ponens). -/
Statement modus_ponens (p q : Prop) : (p ∧ (p → q)) → q := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint "One assumption contains a fact and a rule."
  Hint (hidden := true) "`obtain ⟨hp, hpq⟩ := {h}`"
  obtain ⟨hp, hpq⟩ := h
  Hint "Which rule produces `{q}`?"
  Hint (hidden := true) "`apply {hpq}`. To supply the input directly, use `exact {hpq} {hp}`."
  apply hpq
  Hint "The rule is waiting for its input."
  Hint (hidden := true) "`exact {hp}`"
  exact hp

Conclusion "This inference is **modus ponens**, a special case of Schuller’s rule (M). Working backwards changed what you still had to prove. It did not reverse the implication."

NewTactic apply

import Game.Metadata

World "Logic"
Level 2
Title "From p and p → q to q"

Introduction "This is the engine inside rule (M) of Lecture 1: once `p` and `p → q` stand in a proof, `q` may follow."

/-- $(p \wedge (p \Rightarrow q)) \Rightarrow q$. -/
Statement modus_ponens (p q : Prop) (h : p ∧ (p → q)) : q := by
  Hint "`{h}` is one hypothesis holding two facts. `obtain ⟨hp, hpq⟩ := {h}` takes it apart."
  obtain ⟨hp, hpq⟩ := h
  Hint "What would be enough to get `{q}`? `apply {hpq}` replaces the goal `{q}` by whatever `{hpq}` needs."
  apply hpq
  exact hp

Conclusion "`hpq hp` would also have been a proof of `q`: in Lean, an implication is a function that turns
proofs of `p` into proofs of `q`. You write the function first, then its input, with a space between them. So `exact hpq hp`
would have closed the goal in one step."

NewTactic obtain apply

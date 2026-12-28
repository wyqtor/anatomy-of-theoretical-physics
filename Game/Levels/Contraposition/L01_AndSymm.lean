import Game.Metadata

World "Contraposition"
Level 1
Title "Both parts, in reverse"

Introduction "You know how to take an *and* apart. Now build one.

When the goal is `a ∧ b`, `constructor` opens two goals. Predict which one will be active first. Compare this with choosing a side of an or."

/-- $(p \wedge q) \Rightarrow (q \wedge p)$. -/
Statement logic_and_swap (p q : Prop) : p ∧ q → q ∧ p := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint "You need both pieces, in the opposite order."
  Hint (hidden := true) "`obtain ⟨hp, hq⟩ := {h}`"
  Branch
    constructor
    · Hint "You can select a component directly. Which one gives `{q}`?"
      Hint (hidden := true) "`exact {h}.2`"
      exact h.2
    · Hint (hidden := true) "`exact {h}.1`"
      exact h.1
  obtain ⟨hp, hq⟩ := h
  Hint "The goal asks for both proofs."
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`exact {hq}`"
    exact hq
  · Hint (hidden := true) "`exact {hp}`"
    exact hp

Conclusion "The term `⟨hq, hp⟩` builds a conjunction in one go. If you kept `h` intact, `exact ⟨h.2, h.1⟩` does the whole swap. One pair goes in and another comes out."

NewTactic constructor

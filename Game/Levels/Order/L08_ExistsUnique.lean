import Game.Metadata
import Game.Levels.Order.L07_UniqueLong

World "Order"
Level 8
Title "Two definitions, one meaning"

Introduction "Put the two halves together. `unique_long_short` and `unique_short_long` do the work, once you have unpacked what they need."

/-- $(\exists x,\ P(x)) \wedge (\forall y\, z,\ P(y) \wedge P(z) \Rightarrow y=z)$ is equivalent to $\exists x,\ \forall y,\ P(y) \Leftrightarrow x=y$. -/
Statement exists_unique_iff {X : Type} (P : X → Prop) :
    ((∃ x, P x) ∧ ∀ y z, P y ∧ P z → y = z) ↔ ∃ x, ∀ y, P y ↔ x = y := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "A *there-is* inside an *and*. Put brackets where the statement has them."
    Hint (hidden := true) "`rintro ⟨⟨x, hx⟩, hu⟩`"
    Branch
      intro h
      Hint (hidden := true) "`obtain ⟨⟨x, hx⟩, hu⟩ := {h}`"
      obtain ⟨⟨x, hx⟩, hu⟩ := h
    rintro ⟨⟨x, hx⟩, hu⟩
    Hint (hidden := true) "`exact unique_long_short {P} {x} {hx} {hu}`"
    exact unique_long_short P x hx hu
  · Hint (hidden := true) "`rintro ⟨x, hx⟩`"
    Branch
      intro h
      Hint (hidden := true) "`obtain ⟨x, hx⟩ := {h}`"
      obtain ⟨x, hx⟩ := h
    rintro ⟨x, hx⟩
    Hint "`unique_short_long {P} {x} {hx}` proves an *and*. You need both parts."
    Hint (strict := true) (hidden := true) "`obtain ⟨h1, h2⟩ := unique_short_long {P} {x} {hx}`"
    obtain ⟨h1, h2⟩ := unique_short_long P x hx
    Hint (hidden := true) "`exact ⟨⟨{x}, {h1}⟩, {h2}⟩`"
    exact ⟨⟨x, h1⟩, h2⟩

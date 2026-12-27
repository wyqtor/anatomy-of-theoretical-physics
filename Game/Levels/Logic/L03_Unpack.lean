import Game.Metadata

World "Logic"
Level 3
Title "Two facts in one"

Introduction "An instrument is powered (`p`) **and** calibrated (`q`). You need the calibration record.

Lean can unpack `h : p ∧ q` with `obtain ⟨hp, hq⟩ := h`. The names follow the order inside `∧`. For the brackets, type `\\<` and `\\>` followed by a space, or copy `⟨⟩`."

/-- $p \wedge q \Rightarrow q$. -/
Statement logic_take_second (p q : Prop) : p ∧ q → q := by
  Hint "Which assumption would give you both facts?"
  Hint (hidden := true) "`intro h`"
  intro h
  Hint "Give the two parts of `{h}` separate names."
  Hint (hidden := true) "`obtain ⟨hp, hq⟩ := {h}`"
  obtain ⟨hp, hq⟩ := h
  Hint (hidden := true) "`exact {hq}`"
  exact hq

Conclusion "The pair gave you both proofs at once. If you only need one component, `h.1` and `h.2` select them directly. After `intro h`, `exact h.2` would also work."

NewTactic obtain

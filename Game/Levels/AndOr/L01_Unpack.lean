import Game.Metadata

World "AndOr"
Level 1
Title "Use an and"

Introduction "`h : A ∧ B` packs two proofs into one. `obtain ⟨ha, hb⟩ := h` takes it apart. The names follow the order around `∧`.

Type `\\<` and `\\>` followed by a space for the brackets `⟨` and `⟩`.

**Worked example.**

```
-- h : r ∧ s ⊢ r
obtain ⟨hr, hs⟩ := h
-- hr : r, hs : s ⊢ r
exact hr
```"

/-- $p \wedge q \Rightarrow q$. -/
Statement logic_take_second (p q : Prop) : p ∧ q → q := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint "`{h}` holds two proofs. Take it apart."
  Hint (hidden := true) "`obtain ⟨hp, hq⟩ := {h}`"
  obtain ⟨hp, hq⟩ := h
  Hint (hidden := true) "`exact {hq}`"
  exact hq

Conclusion "For a single part you can also write `h.1` or `h.2`. Here `exact h.2` would have been enough."

NewTactic obtain

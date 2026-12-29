import Game.Metadata
import Game.Levels.Comprehension.L05_Keep

World "Comprehension"
Level 6
Title "Replace the bad ones: both cases"

Introduction "Now for every `x`. If `x` is a good one, the last level does it: `keep_good P w x hx`. If not, the answer is `w`, and the proof has the same shape."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- The relation $R(x,y) := (P(x) \wedge x = y) \vee (\neg P(x) \wedge w = y)$ is functional. -/
Statement keep_or_send (P : V → Prop) (w : V) :
    ∀ x : V, ∃! y : V, (P x ∧ x = y) ∨ (¬ P x ∧ w = y) := by
  Hint (hidden := true) "`intro x`"
  intro x
  Hint "Is `{x}` a good one?"
  Hint (strict := true) (hidden := true) "`by_cases hx : {P} {x}`"
  by_cases hx : P x
  · Hint (hidden := true) "`exact keep_good {P} {w} {x} {hx}`"
    Branch
      refine ⟨x, Or.inl ⟨hx, rfl⟩, ?_⟩
      rintro y (⟨-, h⟩ | ⟨h, -⟩)
      · exact h.symm
      · exact absurd hx h
    exact keep_good P w x hx
  · Hint "What is `{x}` replaced by?"
    Hint (hidden := true) "`refine ⟨{w}, ?_, ?_⟩`"
    Branch
      refine ⟨x, ?_, ?_⟩
      Hint (strict := true) "`{x}` failed the test, so it isn't kept. Press *Retry* and offer the replacement."
    Branch
      refine ⟨w, Or.inr ⟨hx, rfl⟩, ?_⟩
    refine ⟨w, ?_, ?_⟩
    · Hint (hidden := true) "`right`, then `exact ⟨{hx}, rfl⟩`"
      right
      Hint (hidden := true) "`exact ⟨{hx}, rfl⟩`"
      exact ⟨hx, rfl⟩
    · Hint (hidden := true) "`rintro y (h | h)`"
      Branch
        Branch
          intro y
          Hint (hidden := true) "`intro h`"
          intro h
        intro y h
        Hint (hidden := true) "`rcases {h} with h | h`"
        rcases h with h | h
      rintro y (h | h)
      · Hint (hidden := true) "`exact absurd {h}.1 {hx}`"
        exact absurd h.1 hx
      · Hint (hidden := true) "`exact {h}.2.symm`"
        exact h.2.symm

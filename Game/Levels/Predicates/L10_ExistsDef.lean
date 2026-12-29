import Game.Metadata
import Game.Levels.Predicates.L09_ThereMustBeOne

World "Predicates"
Level 10
Title "Schuller's definition of there-is"

Introduction "The notes don't take `∃` as a new symbol. They *define* `∃ x : P(x)` as `¬ (∀ x : ¬ P(x))`. Lean's `∃` is defined by examples. Show that the two agree.

One half is your last theorem, `logic_some`."

/-- $(\exists x,\ P(x)) \Leftrightarrow \neg(\forall x,\ \neg P(x))$. -/
Statement exists_def {X : Type} (P : X → Prop) : (∃ x, P x) ↔ ¬ ∀ x, ¬ P x := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`rintro ⟨a, ha⟩`"
    Branch
      intro k
      Hint (hidden := true) "`obtain ⟨a, ha⟩ := {k}`"
      Branch
        intro h
        Hint (hidden := true) "`obtain ⟨a, ha⟩ := {k}`"
        obtain ⟨a, ha⟩ := k
      obtain ⟨a, ha⟩ := k
    rintro ⟨a, ha⟩
    Hint "The goal is still a *not*."
    Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "`exact {h} {a} {ha}`"
    exact h a ha
  · Hint (hidden := true) "`exact logic_some {P}`"
    Branch
      intro h
      Hint (hidden := true) "`exact logic_some {P} {h}`"
      exact logic_some P h
    exact logic_some P

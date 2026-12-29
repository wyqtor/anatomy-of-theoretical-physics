import Game.Metadata
import Game.Levels.Predicates.L07_Rintro

World "Predicates"
Level 8
Title "No example at all"

Introduction "How do you prove that something does *not* exist? As with every *not*: assume that it does, take it apart, and find the contradiction."

/-- $(\forall x,\ \neg P(x)) \Rightarrow \neg(\exists x,\ P(x))$. -/
Statement logic_none {X : Type} (P : X → Prop) (h : ∀ x, ¬ P x) : ¬ ∃ x, P x := by
  Hint "Behind the `¬` stands an *exists*. Introduce and unpack it at once."
  Hint (hidden := true) "`rintro ⟨a, ha⟩`"
  Branch
    intro k
    Hint (hidden := true) "`obtain ⟨a, ha⟩ := {k}`"
    obtain ⟨a, ha⟩ := k
  rintro ⟨a, ha⟩
  Hint "What does `{h}` say about `{a}`?"
  Hint (hidden := true) "`exact {h} {a} {ha}`"
  exact h a ha

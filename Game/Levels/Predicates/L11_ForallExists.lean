import Game.Metadata
import Game.Levels.Predicates.L10_ExistsDef

World "Predicates"
Level 11
Title "Boss · No counterexample"

Introduction "The corollary in the notes: *all swans are white* means *there is no swan that isn't white*.

**Careful when you read it.** The notes write `∀ x : P(x) ⇔ …`, and mean that the `∀` ends before the `⇔`. In Lean, `∀` reaches as far as it can, so this level needs the parentheses in `(∀ x, P x) ↔ …`."

/-- $(\forall x,\ P(x)) \Leftrightarrow \neg(\exists x,\ \neg P(x))$. -/
Statement forall_iff_not_exists {X : Type} (P : X → Prop) : (∀ x, P x) ↔ ¬ ∃ x, ¬ P x := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "Assume a counterexample and unpack it (level 8). `rintro ⟨a, ha⟩`"
    Branch
      intro k
      Hint (hidden := true) "`obtain ⟨a, ha⟩ := {k}`"
      obtain ⟨a, ha⟩ := k
    rintro ⟨a, ha⟩
    Hint (hidden := true) "`exact {ha} ({h} {a})`"
    Branch
      have h1 := h a
      Hint (hidden := true) "`exact {ha} {h1}`"
      Branch
        apply ha
        Hint (hidden := true) "`exact {h1}`"
        exact h1
      exact ha h1
    Branch
      apply ha
      Hint (hidden := true) "`exact {h} {a}`"
      exact h a
    exact ha (h a)
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "Take any object (level 2). `intro x`"
    intro x
    Hint (hidden := true) "Suppose it fails. `by_contra hx`"
    by_contra hx
    Hint (hidden := true) "Then it is a counterexample. `exact {h} ⟨{x}, {hx}⟩`"
    Branch
      apply h
      Hint (hidden := true) "`exact ⟨{x}, {hx}⟩`"
      exact ⟨x, hx⟩
    exact h ⟨x, hx⟩

Conclusion "Pulling a `¬` through a quantifier turns `∀` into `∃` and back."

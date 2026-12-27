import Game.Metadata

World "Logic"
Level 12
Title "For all, from there exists"

Introduction "The notes write this as `∀ x : P(x) ⇔ ¬ (∃ x : ¬ P(x))`. How far does the `∀ x` reach? Their list of binding strengths does not mention
quantifiers. Here, `∀ x : P(x)` ends before the `⇔`. In the short definition of `∃!`, which you will meet in three levels, `∀ y : P(y) ⇔ x = y` goes on to the
end.

Lean has one rule for this: a quantifier reaches as far to the right as it can. So the left side of this level needs parentheses, `(∀ x, P x) ↔ …`,
or the `∀ x` would swallow the `↔` as well."

/-- $(\forall x : P(x)) \Leftrightarrow \neg(\exists x : \neg P(x))$. -/
Statement forall_iff_not_exists {X : Type} (P : X → Prop) : (∀ x, P x) ↔ ¬ ∃ x, ¬ P x := by
  constructor
  · Hint "Assume the left side, and then take the *there exists* apart: `rintro h ⟨x, hx⟩`."
    rintro h ⟨x, hx⟩
    Hint "`{hx}` waits for a proof of `{P} {x}`. Who can deliver one?"
    Hint (hidden := true) "`{h} {x}` is a proof of `{P} {x}`.

    **In one line:** `exact {hx} ({h} {x})`. The parentheses are needed, because `{hx}` should get the result of `{h} {x}`, and not `{h}` itself.

    **Step by step:** `have h1 := {h} {x}`, then `exact {hx} h1`. Or `apply {hx}`, then `exact {h} {x}`."
    Branch
      have h1 := h x
      Hint (hidden := true) "`exact {hx} {h1}`"
      exact hx h1
    Branch
      apply hx
      Hint (hidden := true) "`exact {h} {x}`"
      exact h x
    exact hx (h x)
  · Hint "Take an arbitrary `x`. What would `¬ {P} x` hand you?"
    intro h x
    by_contra hx
    Hint (hidden := true) "`{hx}` makes `{x}` a witness for the *there exists* that `{h}` forbids: `exact {h} ⟨{x}, {hx}⟩`."
    exact h ⟨x, hx⟩

Conclusion "This is the corollary in the notes. In words: *all swans are white* means *there is no swan that is not white*."

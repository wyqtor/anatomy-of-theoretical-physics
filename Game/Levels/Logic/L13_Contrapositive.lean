import Game.Metadata
import Game.Levels.Logic.L11_ForwardContra

World "Logic"
Level 13
Title "The contrapositive"

Introduction "Schuller compares two truth-table columns. You will build a proof that goes in both directions. For a goal `A ↔ B`, `constructor` asks first for `A → B` and then `B → A`.

The notes give the binding order `¬`, `∧`, `∨`, `⇒`, `⇔`. Lean reads `¬ q → ¬ p` as `(¬ q) → (¬ p)`."

/-- $(p \Rightarrow q) \Leftrightarrow (\neg q \Rightarrow \neg p)$. -/
Statement contrapositive (p q : Prop) : (p → q) ↔ (¬ q → ¬ p) := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "Which half did you prove for the missing log entry?"
    Hint (hidden := true) "Rebuild it with `intro f hnq hp`, or reuse `exact logic_contra_forward {p} {q}`."
    intro f hnq hp
    Hint (strict := true) (hidden := true) "`exact {hnq} ({f} {hp})`. The result of `{f} {hp}` is the input to `{hnq}`."
    Branch
      have hq := f hp
      Hint (hidden := true) "`exact {hnq} {hq}`"
      exact hnq hq
    Branch
      apply hnq
      Hint (hidden := true) "`apply {f}`"
      apply f
      Hint (hidden := true) "`exact {hp}`"
      exact hp
    exact hnq (f hp)
  · Hint "Start with the rule about denials and a proof of the premise."
    Hint (hidden := true) "`intro g hp`"
    intro g hp
    Hint "What assumption would make the rule usable?"
    Hint (hidden := true) "`by_contra hnq`"
    by_contra hnq
    Hint "First build a denial of `{p}`. Then give it the evidence it rules out."
    Hint (hidden := true) "`exact {g} {hnq} {hp}`. Lean reads this as `({g} {hnq}) {hp}`."
    exact g hnq hp

Conclusion "Compare `hnq (f hp)` with `g hnq hp`. In the first, the inner function runs first. In the second, `g hnq` returns another function. This is called **currying**. Only the reverse implication required classical reasoning."

import Game.Metadata
import Game.Levels.Contraposition.L02_ForwardContra

World "Contraposition"
Level 4
Title "The contrapositive"

Introduction "Schuller compares two truth-table columns. You will build a proof that goes in both directions. For a goal `A ↔ B`, `constructor` asks first for `A → B` and then `B → A`.

The notes give the binding order `¬`, `∧`, `∨`, `⇒`, `⇔`. Lean reads `¬ q → ¬ p` as `(¬ q) → (¬ p)`.

Applying a function by writing its input next to it binds more tightly than all five operators. So `¬ P x` means `¬ (P x)`. A row of applications groups from the left. Lean reads `a_1 a a_2` as `(a_1 a) a_2`. To give `a_1` the **result** of `a a_2`, you need the parentheses in `a_1 (a a_2)`."

/-- $(p \Rightarrow q) \Leftrightarrow (\neg q \Rightarrow \neg p)$. -/
Statement contrapositive (p q : Prop) : (p → q) ↔ (¬ q → ¬ p) := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "Which half did you prove for the missing log entry?"
    Hint (hidden := true) "Rebuild it with `intro f hnq hp`, or reuse `exact logic_contra_forward {p} {q}`."
    intro f
    Hint "You have the forward rule. Take the denial of `{q}` next."
    intro hnq
    Hint "To prove `¬ {p}`, introduce a proof of `{p}` and aim for a contradiction."
    intro hp
    Hint (strict := true) "Which result can you feed to `{hnq}`? Group that application in parentheses."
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
    intro g
    Hint "You have the rule about denials. Use `intro hp` to take the premise of the implication."
    intro hp
    Hint "What assumption would make the rule usable?"
    Hint (hidden := true) "`by_contra hnq`"
    by_contra hnq
    Hint "First build a denial of `{p}`. Then give it the evidence it rules out."
    Hint (hidden := true) "`exact {g} {hnq} {hp}`. Lean reads this as `({g} {hnq}) {hp}`."
    exact g hnq hp

Conclusion "Compare `hnq (f hp)` with `g hnq hp`. In the first, the inner function runs first. In the second, `g hnq` returns another function. This is called **currying**. Only the reverse implication required classical reasoning."

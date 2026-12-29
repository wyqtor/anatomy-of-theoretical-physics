import Game.Metadata
import Game.Levels.Classical.L05_BackwardContra

World "Classical"
Level 6
Title "The contrapositive"

Introduction "The first theorem of the notes. Schuller proves it by comparing two columns:

| `p` | `q` | `p → q` | `¬ q → ¬ p` |
|---|---|---|---|
| F | F | T | T |
| F | T | T | T |
| T | F | F | F |
| T | T | T | T |

You already have both halves as theorems: `logic_contra_forward` and `logic_contra_backward`. Put them together, or prove them again from memory.

**Reading without parentheses.** The notes let the symbols bind in this order, strongest first: `¬`, `∧`, `∨`, `⇒`, `⇔`. Lean does the same. So `¬ q → ¬ p` means `(¬ q) → (¬ p)`. A rule with its input, like `f hp`, binds even more strongly than `¬`."

/-- $(p \Rightarrow q) \Leftrightarrow (\neg q \Rightarrow \neg p)$. -/
Statement contrapositive (p q : Prop) : (p → q) ↔ (¬ q → ¬ p) := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`exact logic_contra_forward {p} {q}`. Or by hand: `intro f`, `intro hnq`, `intro hp`."
    Branch
      intro f
      Hint (hidden := true) "`intro hnq`"
      Branch
        intro hnq
      intro hnq
      Hint (hidden := true) "`intro hp`"
      Branch
        intro hp
      intro hp
      Hint (strict := true) "Feed `{hnq}` a proof of `{q}`."
      Hint (strict := true) (hidden := true) "`exact {hnq} ({f} {hp})`. The parentheses make the result of `{f} {hp}` the input of `{hnq}`."
      Branch
        have hq := f hp
        Hint (hidden := true) "`exact {hnq} {hq}`"
        exact hnq hq
      Branch
        apply hnq
        Hint (hidden := true) "`exact {f} {hp}`"
        exact f hp
      exact hnq (f hp)
    exact logic_contra_forward p q
  · Hint (hidden := true) "`exact logic_contra_backward {p} {q}`. Or by hand: `intro g`, `intro hp`, `by_contra hnq`."
    Branch
      intro g
      Hint (hidden := true) "`intro hp`"
      Branch
        intro hp
      intro hp
      Hint (hidden := true) "`by_contra hnq`"
      by_contra hnq
      Hint "`{g}` turns `{hnq}` into a proof of `¬ {p}`."
      Hint (hidden := true) "`exact {g} {hnq} {hp}`. Lean reads this as `({g} {hnq}) {hp}`."
      exact g hnq hp
    exact logic_contra_backward p q

Conclusion "Only the second half needed a classical step."

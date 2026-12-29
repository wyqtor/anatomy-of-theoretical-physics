import Game.Metadata
import Game.Levels.Classical.L07_Split

World "Classical"
Level 8
Title "An implication in disguise"

Introduction "Why is `p → q` true whenever `p` is false? Because in classical logic it says the same as *not `p`, or `q`*.

| `p` | `q` | `p → q` | `¬ p ∨ q` |
|---|---|---|---|
| F | F | T | T |
| F | T | T | T |
| T | F | F | F |
| T | T | T | T |

In the first half, go through the values of `p`."

/-- $(p \Rightarrow q) \Leftrightarrow (\neg p \vee q)$. -/
Statement logic_imp_or (p q : Prop) : (p → q) ↔ (¬ p ∨ q) := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro f`"
    intro f
    Hint "Which side holds depends on `{p}`."
    Hint (strict := true) (hidden := true) "`by_cases hp : {p}`"
    Branch
      left
      Hint "That is only right in the rows where `{p}` is false. Press *Retry* and use `by_cases` first."
    Branch
      right
      Hint "That is only right in the rows where `{p}` is true. Press *Retry* and use `by_cases` first."
    by_cases hp : p
    · Hint (hidden := true) "`right`, then `exact {f} {hp}`"
      right
      Hint (hidden := true) "`exact {f} {hp}`"
      Branch
        apply f
        Hint (hidden := true) "`exact {hp}`"
        exact hp
      exact f hp
    · Hint (hidden := true) "`left`, then `exact {hp}`"
      left
      Hint (hidden := true) "`exact {hp}`"
      exact hp
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "`intro hp`"
    Branch
      intro hp
    intro hp
    Hint "Here you *have* an *or*."
    Hint (hidden := true) "`rcases {h} with hnp | hq`"
    rcases h with hnp | hq
    · Hint "This case can't occur together with `{hp}`."
      Hint (hidden := true) "`exact absurd {hp} {hnp}`, or `exfalso` first."
      Branch
        exfalso
        Hint (hidden := true) "`exact {hnp} {hp}`"
        Branch
          apply hnp
          Hint (hidden := true) "`exact {hp}`"
          exact hp
        exact hnp hp
      exact absurd hp hnp
    · Hint (hidden := true) "`exact {hq}`"
      exact hq

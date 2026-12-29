import Game.Metadata
import Game.Levels.Implication.L03_UseRule

World "Implication"
Level 4
Title "A rule with two inputs"

Introduction "`f : A → B → C` takes two proofs, one after the other. Write them in a row: `f a b`. The order is the order of the arrows."

/-- From $p \Rightarrow (q \Rightarrow r)$, $p$ and $q$ follows $r$. -/
Statement (p q r : Prop) (f : p → q → r) (hq : q) (hp : p) : r := by
  Hint (hidden := true) "`exact {f} {hp} {hq}`. The proof of `{p}` comes first, because `{p}` is the first input of `{f}`."
  Branch
    have g := f hp
    Hint "`{g}` is what is left of the rule after its first input."
    Hint (hidden := true) "`exact {g} {hq}`"
    exact g hq
  Branch
    apply f
    · Hint (hidden := true) "`exact {hp}`"
      exact hp
    · Hint (hidden := true) "`exact {hq}`"
      exact hq
  exact f hp hq

Conclusion "`f hp` alone is a proof of `q → r`. It is still waiting for its second input."

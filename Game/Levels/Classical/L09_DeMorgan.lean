import Game.Metadata
import Game.Levels.Classical.L08_ImpliesAsOr

World "Classical"
Level 9
Title "Boss · Not both"

Introduction "If `p` and `q` don't hold together, then at least one of them fails. One half needs a classical step, the other doesn't."

/-- $\neg(p \wedge q) \Leftrightarrow (\neg p \vee \neg q)$ (de Morgan). -/
Statement (p q : Prop) : ¬ (p ∧ q) ↔ (¬ p ∨ ¬ q) := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (strict := true) (hidden := true) "Which side holds depends on `{p}` (level 8). `by_cases hp : {p}`"
    Branch
      left
      Hint "You can't know yet that it is `{p}` that fails. Press *Retry* and use `by_cases` first."
    Branch
      right
      Hint "You can't know yet that it is `{q}` that fails. Press *Retry* and use `by_cases` first."
    by_cases hp : p
    · Hint (hidden := true) "`right`"
      right
      Hint (hidden := true) "Prove a *not* (Not, level 3). `intro hq`"
      Branch
        intro hq
      intro hq
      Hint (hidden := true) "`exact {h} ⟨{hp}, {hq}⟩`"
      Branch
        apply h
        Hint (hidden := true) "`exact ⟨{hp}, {hq}⟩`"
        exact ⟨hp, hq⟩
      exact h ⟨hp, hq⟩
    · Hint (hidden := true) "`left`, then `exact {hp}`"
      left
      Hint (hidden := true) "`exact {hp}`"
      exact hp
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "The goal is a *not*. `intro hpq`"
    Branch
      intro hpq
    intro hpq
    Hint (hidden := true) "Take both assumptions apart: `obtain ⟨hp, hq⟩ := {hpq}`, then `rcases {h} with hnp | hnq`."
    obtain ⟨hp, hq⟩ := hpq
    Hint (hidden := true) "`rcases {h} with hnp | hnq`"
    rcases h with hnp | hnq
    · Branch
        apply hnp
        exact hp
      exact hnp hp
    · Hint (hidden := true) "`exact {hnq} {hq}`"
      Branch
        apply hnq
        Hint (hidden := true) "`exact {hq}`"
        exact hq
      exact hnq hq

Conclusion "`¬ (p ∧ q)` is the gate that the notes call *nand*. If you like, build all of logic from it in the world *NAND gates*. It is not needed for Lecture 2."

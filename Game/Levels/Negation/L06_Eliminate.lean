import Game.Metadata
import Game.Levels.Negation.L05_NeitherNor

World "Negation"
Level 6
Title "Boss · The silent port"

Introduction "The fault is in the cable (`p`) or in the port (`q`). A second test clears the cable. Prove that the port is faulty."

/-- $((p \vee q) \wedge \neg p) \Rightarrow q$ (disjunctive syllogism). -/
Statement logic_eliminate (p q : Prop) : ((p ∨ q) ∧ ¬ p) → q := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint (hidden := true) "The outer symbol is *and* (And, or, level 1). `obtain ⟨hpq, hnp⟩ := {h}`"
  obtain ⟨hpq, hnp⟩ := h
  Hint (hidden := true) "You have an *or* (And, or, level 7). `rcases {hpq} with hp | hq`"
  rcases hpq with hp | hq
  · Hint (hidden := true) "This case can't happen (level 2). `exfalso`"
    exfalso
    Hint (hidden := true) "`exact {hnp} {hp}`"
    exact hnp hp
  · Hint (hidden := true) "`exact {hq}`"
    exact hq

Conclusion "Only one case was impossible. That is what contradictions are good for: they close the cases that can't occur, and the remaining one does the work."

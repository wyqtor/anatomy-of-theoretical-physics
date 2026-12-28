import Game.Metadata

World "Cases"
Level 1
Title "Which side can you prove?"

Introduction "A lamp is green. Prove that it is red or green. Schuller’s `∨` is inclusive. At least one side must hold, and both are allowed.

For a goal `a ∨ b`, `left` asks you to prove `a` and `right` asks you to prove `b`. Try a side and read the new goal."

/-- $q \Rightarrow (p \vee q)$. -/
Statement logic_offer_right (p q : Prop) : q → p ∨ q := by
  Hint (hidden := true) "`intro hq`"
  intro hq
  Hint "Find the proposition you already have in the goal."
  Hint (hidden := true) "`right`"
  Branch
    left
    Hint "Lean accepted your choice. Now it wants `{p}`, and `{hq}` only proves `{q}`. Use Retry on `left` or delete that line. Choose the side supported by your evidence."
  right
  Hint (hidden := true) "`exact {hq}`"
  exact hq

Conclusion "A legal move can leave you with an impossible task. `left` and `right` make a commitment. Lean checks whether you can keep it."

NewTactic left right

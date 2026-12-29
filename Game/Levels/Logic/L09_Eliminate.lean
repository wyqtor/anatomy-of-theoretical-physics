import Game.Metadata

World "Logic"
Level 9
Title "Boss · The silent port"

Introduction "The fault is in the cable (`p`) or the port (`q`). A second test clears the cable. Prove that the port is faulty.

No new tools. Plan the argument before typing. Extra help is available one move at a time."

/-- $((p \vee q) \wedge \neg p) \Rightarrow q$ (disjunctive syllogism). -/
Statement logic_eliminate (p q : Prop) : ((p ∨ q) ∧ ¬ p) → q := by
  Hint (hidden := true) "Take the whole report as one assumption with `intro h`."
  intro h
  Hint (hidden := true) "Look at the outer connective. `obtain ⟨hor, hnp⟩ := {h}`."
  obtain ⟨hor, hnp⟩ := h
  Hint (hidden := true) "What can the first test mean? `rcases {hor} with hp | hq`."
  rcases hor with hp | hq
  · Hint (hidden := true) "This branch cannot occur. Use `exfalso`."
    exfalso
    Hint (hidden := true) "`exact {hnp} {hp}`"
    exact hnp hp
  · Hint (hidden := true) "Read the surviving assumption. `exact {hq}`."
    exact hq

Conclusion "Only the cable branch was impossible. In the port branch you had direct evidence. That is how explosion helps us reason about a perfectly consistent report."

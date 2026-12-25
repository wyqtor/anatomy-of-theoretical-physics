import Game.Metadata

World "Logic"
Level 5
Title "The contrapositive"

Introduction "Schuller proves this theorem by comparing two columns of a truth table. It is also the answer to the
question why `⇒` is defined the way it is."

/-- $(p \Rightarrow q) \Leftrightarrow (\neg q \Rightarrow \neg p)$. -/
Statement contrapositive (p q : Prop) : (p → q) ↔ (¬ q → ¬ p) := by
  Hint "An equivalence is two implications. `constructor` gives you one goal for each."
  constructor
  · Hint "Assume everything you are allowed to assume. How many times can you `intro`? Remember what `¬ {p}` means."
    intro hpq hnq hp
    Hint "You have `{hp}` and the way from `{p}` to `{q}`. Who objects to `{q}`?"
    exact hnq (hpq hp)
  · intro h hp
    Hint "There is no direct way to `{q}`. A proposition is true or false and nothing else, so suppose it is false: `by_contra hnq`."
    by_contra hnq
    exact h hnq hp

Conclusion "Only the second half needed `by_contra`, that is, the rule that every proposition is true or false.
Schuller builds that rule into the definition of a proposition."

NewTactic constructor by_contra

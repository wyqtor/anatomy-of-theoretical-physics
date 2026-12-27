import Game.Metadata

World "Logic"
Level 7
Title "Or does not care about order"

Introduction "Now the *assumption* is an or. Picking a favourite would throw away a possibility. You must cover both cases.

`rcases h with hp | hq` is pattern matching. It creates two goals, each with its own evidence. Work on the active goal first. Lean switches to the second when the first is done."

/-- $(p \vee q) \Rightarrow (q \vee p)$. -/
Statement or_swap (p q : Prop) (h : p ∨ q) : q ∨ p := by
  Hint "The assumption is already in place. Which possibilities does it leave open?"
  Hint (hidden := true) "`rcases {h} with hp | hq`"
  Branch
    left
    Hint "You committed to `{q}` before learning which case holds. Retry that choice and split `{h}` first."
  Branch
    right
    Hint "You committed to `{p}` too soon. Retry that choice and inspect `{h}` first."
  rcases h with hp | hq
  · Hint "Look at the order in the **goal**. Where does `{p}` occur?"
    Hint (hidden := true) "`right`"
    Branch
      left
      Hint "This case gives you `{hp} : {p}`, but your choice demands `{q}`. Retry the choice. The case comes from the assumption and the side comes from the goal."
    right
    Hint (hidden := true) "`exact {hp}`"
    exact hp
  · Hint "The goal looks familiar. Check what changed in Assumptions."
    Hint (hidden := true) "`left`"
    left
    exact hq

Conclusion "An or in your assumptions calls for **both cases**. An or in your goal takes **one proof**. The terms `Or.inl` and `Or.inr` package the choice with its evidence, as in `exact Or.inr hp`."

NewTactic rcases
NewTheorem Or.inl Or.inr

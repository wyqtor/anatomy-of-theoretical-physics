import Game.Metadata

World "Logic"
Level 3
Title "Or does not care about order"

/-- $(p \vee q) \Rightarrow (q \vee p)$. -/
Statement or_swap (p q : Prop) (h : p ∨ q) : q ∨ p := by
  Hint "You know that one of the two holds, but not which. `rcases {h} with hp | hq` gives you one goal per case."
  rcases h with hp | hq
  · Hint "Which side of `{q} ∨ {p}` can you prove here? Announce it with `left` or `right`."
    right
    exact hp
  · left
    exact hq

Conclusion "`left` and `right` also exist as terms: `Or.inl` turns a proof of `p` into a proof of `p ∨ q`, and
`Or.inr` does the same with a proof of `q`. So `exact Or.inr hp` would have closed the first case in one step."

NewTactic rcases left right
NewTheorem Or.inl Or.inr

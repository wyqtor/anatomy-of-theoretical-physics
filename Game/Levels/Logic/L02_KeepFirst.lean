import Game.Metadata

World "Logic"
Level 2
Title "Which proof fits?"

Introduction "Read `p → q → p` as `p → (q → p)`. You can assume one thing, then another. Give each a different name.

This time try to finish without opening the extra help."

/-- $p \Rightarrow (q \Rightarrow p)$. -/
Statement logic_keep_first (p q : Prop) : p → q → p := by
  Hint (hidden := true) "Start as before with `intro hp`."
  intro hp
  Hint "There is still an arrow in the goal."
  Hint (hidden := true) "Try `intro hq`."
  intro hq
  Hint "Compare the type of each assumption with the goal. The newest assumption can be irrelevant."
  Hint (hidden := true) "`exact {hp}`. Writing `exact {p}` would hand in the proposition itself."
  exact hp

Conclusion "You may ignore an input. In programming terms you just wrote a function that always returns its first argument. Lean accepts `intro hp hq` as shorthand for two introductions."

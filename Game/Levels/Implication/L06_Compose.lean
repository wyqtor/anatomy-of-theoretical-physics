import Game.Metadata
import Game.Levels.Implication.L05_Parentheses

World "Implication"
Level 6
Title "Two links in a chain"

Introduction "Nothing new, but now you have to collect the rules yourself. The part after the last arrow is what you prove. Everything before it can be assumed.

Read it as a story if you like: a pulse fires a detector, a fired detector writes a log entry."

/-- $(p \Rightarrow q) \Rightarrow (q \Rightarrow r) \Rightarrow p \Rightarrow r$. -/
Statement logic_compose (p q r : Prop) : (p → q) → (q → r) → p → r := by
  Hint (hidden := true) "`intro f`. You will need three introductions."
  intro f
  Hint (hidden := true) "`intro g`"
  intro g
  Hint (hidden := true) "`intro hp`"
  Branch
    intro hp
  intro hp
  Hint (strict := true) "This is the situation of the last level."
  Hint (strict := true) (hidden := true) "`exact {g} ({f} {hp})`"
  Branch
    have hq := f hp
    Hint (hidden := true) "`exact {g} {hq}`"
    exact g hq
  Branch
    apply g
    Hint (hidden := true) "`apply {f}`, or finish with `exact {f} {hp}`."
    apply f
    Hint (hidden := true) "`exact {hp}`"
    exact hp
  exact g (f hp)

Conclusion "You just composed two functions."

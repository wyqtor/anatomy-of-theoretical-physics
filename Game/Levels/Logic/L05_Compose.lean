import Game.Metadata

World "Logic"
Level 5
Title "Two links in a chain"

Introduction "A pulse fires a detector. A fired detector triggers a log entry. Follow one pulse all the way to the log.

You can work backwards as before, or name an intermediate result. For instance, `have b := f a` adds the result of `f a` to your assumptions."

/-- $(p \Rightarrow q) \Rightarrow (q \Rightarrow r) \Rightarrow p \Rightarrow r$. -/
Statement logic_compose (p q r : Prop) : (p → q) → (q → r) → p → r := by
  Hint (hidden := true) "`intro f g hp`"
  intro f
  Hint "You have the detector rule. Take the next rule with `intro g`."
  intro g
  Hint "Both rules are ready. What starts the chain? Use `intro hp`."
  intro hp
  Hint (strict := true) "Which rule can give you the final result?"
  Hint (strict := true) (hidden := true) "Work backwards with `apply {g}`, or forwards with `have hq := {f} {hp}`."
  Branch
    have hq := f hp
    Hint "Which rule accepts your new fact?"
    Hint (hidden := true) "`exact {g} {hq}`"
    exact g hq
  apply g
  Hint (hidden := true) "`apply {f}`"
  apply f
  Hint (hidden := true) "`exact {hp}`"
  exact hp

Conclusion "The one-line finish is `exact g (f hp)`. Lean reads `g f hp` as `(g f) hp`, which would pass a function to `g` instead of the result it expects. You just composed two functions."

NewTactic «have»

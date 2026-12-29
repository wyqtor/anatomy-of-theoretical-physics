import Game.Metadata

World "Contraposition"
Level 7
Title "The unknown switch"

Introduction "The switch position is unknown. A technician can get a reading if it is on, and another can get a reading if it is off. Can you guarantee a reading?

There is no or to unpack. Classical reasoning lets you split on a proposition with `by_cases hp : p`. You get two goals, one with `hp : p` and one with `hp : ¬ p`."

/-- Given $p \Rightarrow r$ and $\neg p \Rightarrow r$, prove $r$ by cases. -/
Statement logic_switch (p r : Prop) (onCase : p → r) (offCase : ¬ p → r) : r := by
  Hint (strict := true) "Which proposition distinguishes the two available routes?"
  Hint (strict := true) (hidden := true) "`by_cases hp : {p}`"
  Branch
    apply onCase
    Hint (strict := true) "You picked the on route with no evidence about the switch. Retry and consider both settings before choosing a rule."
  Branch
    apply offCase
    Hint (strict := true) "You cannot infer the switch is off just because its position is unknown. Retry and consider both settings."
  by_cases hp : p
  · Hint (hidden := true) "`exact {onCase} {hp}`"
    exact onCase hp
  · Hint "Look at the type of the new assumption in this branch."
    Hint (hidden := true) "`exact {offCase} {hp}`"
    exact offCase hp

Conclusion "`rcases` inspects evidence you already have. `by_cases` invokes a decision between a proposition and its negation. Neither technician needed to know the actual switch position in advance."

NewTactic by_cases

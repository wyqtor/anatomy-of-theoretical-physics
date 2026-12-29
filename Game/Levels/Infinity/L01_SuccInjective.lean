import Game.Metadata
import Game.Levels.PowerSets

World "Infinity"
Level 1
Title "The successor is injective"

Introduction "Different numbers have different successors. Said the other way round: if `{a} = {b}`, then `a = b`.

A trick you will need often: find an element that is **certainly** in one of the sets, and carry it over with `rw`. For that you have to say which membership you mean:

```
have ha : a ∈ Single a := mem_Single.2 rfl
```"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\{a\} = \{b\} \Rightarrow a = b$. -/
Statement single_injective {a b : V} (h : Single a = Single b) : a = b := by
  Hint "Which element does `Single {a}` have for sure?"
  Hint (strict := true) (hidden := true) "`have ha : {a} ∈ Single {a} := mem_Single.2 rfl`"
  have ha : a ∈ Single a := mem_Single.2 rfl
  Hint "Carry it over to the other set."
  Hint (hidden := true) "`rw [{h}] at {ha}`"
  rw [h] at ha
  Hint "What does it mean to lie in `Single {b}`?"
  Hint (hidden := true) "`exact mem_Single.1 {ha}`"
  exact mem_Single.1 ha

Conclusion "This also shows that the predecessor map is well defined: the `m` with `m ∈ {n}` is unique."

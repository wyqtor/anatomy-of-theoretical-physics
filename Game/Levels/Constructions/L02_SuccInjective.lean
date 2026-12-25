import Game.Metadata

World "Constructions"
Level 2
Title "The successor is injective"

Introduction "In the notes, `S(n) = {n}`. So `S` is `Single`."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\{a\} = \{b\} \Rightarrow a = b$. -/
Statement single_injective {a b : V} (h : Single a = Single b) : a = b := by
  Hint "Which element does `Single {a}` have for sure? `mem_Single.2 rfl` proves `{a} ∈ Single {a}`."
  have ha : a ∈ Single a := mem_Single.2 rfl
  Hint "Move this fact to the other side with `{h}`."
  rw [h] at ha
  exact mem_Single.1 ha

Conclusion "This also shows that the predecessor map is well defined: the `m` with `m ∈ {n}` is unique."

NewTheorem SchullerZF.mem_Single
NewDefinition SchullerZF.Single

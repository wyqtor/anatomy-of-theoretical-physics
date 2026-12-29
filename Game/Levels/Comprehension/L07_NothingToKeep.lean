import Game.Metadata
import Game.Levels.Comprehension.L06_FunctionalRelation

World "Comprehension"
Level 7
Title "Nothing to keep"

Introduction "The goal of this world is the *principle of restricted comprehension*: for a set `m` and a property `P` there is a set `{z ∈ m | P z}`, with the rule

`z ∈ s ↔ (z ∈ m ∧ P z)`.

There are two cases. In this level nothing in `m` has the property. Then there is no `w` to send the others to. But then you know the answer anyway."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If no element of $m$ has the property $P$, then $\{z \in m \mid P(z)\}$ is a set. -/
Statement comprehension_none (P : V → Prop) (m : V) (h : ¬ ∃ w : V, w ∈ m ∧ P w) :
    ∃ s : V, ∀ z : V, z ∈ s ↔ (z ∈ m ∧ P z) := by
  Hint "Which set should it be? Get it from an axiom."
  Hint (strict := true) (hidden := true) "`obtain ⟨e, he⟩ := empty' V`"
  obtain ⟨e, he⟩ := empty' V
  Hint (hidden := true) "`refine ⟨{e}, ?_⟩`"
  refine ⟨e, ?_⟩
  Hint (hidden := true) "`intro z`"
  intro z
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro hz`"
    Branch
      intro hz
    intro hz
    Hint (hidden := true) "`exact absurd {hz} ({he} {z})`"
    exact absurd hz (he z)
  · Hint (hidden := true) "`intro hz`"
    Branch
      intro hz
    intro hz
    Hint "`{z}` would be an example, and `{h}` says that there is none."
    Hint (hidden := true) "`exact absurd ⟨{z}, {hz}⟩ {h}`"
    exact absurd ⟨z, hz⟩ h

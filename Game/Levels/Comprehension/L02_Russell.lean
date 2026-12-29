import Game.Metadata
import Game.Levels.Comprehension.L01_SelfDenial

World "Comprehension"
Level 2
Title "Russell's paradox"

Introduction "Suppose there is a set `u` that contains exactly those sets that don't contain themselves:

`hu : ∀ x, x ∉ x ↔ x ∈ u`.

This holds for *every* set `x`. So it holds for `u` too."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- There is no set $u$ with $\forall x : (x \notin x \Leftrightarrow x \in u)$. -/
Statement russell : ¬ ∃ u : V, ∀ x : V, x ∉ x ↔ x ∈ u := by
  Hint (hidden := true) "`rintro ⟨u, hu⟩`"
  Branch
    intro h
    Hint (hidden := true) "`obtain ⟨u, hu⟩ := {h}`"
    obtain ⟨u, hu⟩ := h
  rintro ⟨u, hu⟩
  Hint "Which `x` hurts?"
  Hint (strict := true) (hidden := true) "`have h := {hu} {u}`"
  have h := hu u
  Hint "`{h}` is a sentence that denies itself. The last level needs to know which one: `{u} ∈ {u}`."
  Hint (hidden := true) "`exact no_self_denial ({u} ∈ {u}) {h}`"
  Branch
    by_cases hu' : u ∈ u
    · Hint (hidden := true) "`exact {h}.2 {hu'} {hu'}`"
      exact h.2 hu' hu'
    · Hint (hidden := true) "`exact {hu'} ({h}.1 {hu'})`"
      exact hu' (h.1 hu')
  exact no_self_denial (u ∈ u) h

Conclusion "**What died here?** Not the equivalence `hu`. It is what it *means* to be this `u`, so it is true by assumption. What dies is the assumption that there is such a set.

You will see this again and again: the rule holds, and the set doesn't exist."

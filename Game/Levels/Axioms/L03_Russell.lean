import Game.Metadata

World "Axioms"
Level 3
Title "Russell's paradox"

Introduction "Suppose some set `u` contained exactly those sets that are not elements of themselves.

Start concretely. Is `u` an element of `u`? The condition for being in `u`, applied to `u` itself, reads
`u ∉ u ↔ u ∈ u`."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- There is no set $u$ with $\forall x : (x \notin x \Leftrightarrow x \in u)$. -/
Statement russell : ¬ ∃ u : V, ∀ x : V, x ∉ x ↔ x ∈ u := by
  Hint "A goal `¬ P` is the implication `P → False`. Assume such a `u` exists and take it apart."
  Branch
    intro packed
    Hint (strict := true) "Unpack `{packed}` to name the proposed set and its membership rule."
    Hint (strict := true) (hidden := true) "`obtain ⟨u, hu⟩ := {packed}`"
    obtain ⟨u, hu⟩ := packed
  rintro ⟨u, hu⟩
  Hint "`{hu}` holds for *every* `x`. Substitute the one that hurts."
  Hint (hidden := true) "`have h := {hu} {u}`"
  have h := hu u
  Hint "Decide whether `{u} ∈ {u}`: `by_cases hu' : {u} ∈ {u}`. What does `{h}` say in each case?"
  by_cases hu' : u ∈ u
  · exact h.2 hu' hu'
  · exact hu' (h.1 hu')

Conclusion "What died here? Not the equivalence: `hu` is what it *means* to be this `u`, so it is true by assumption. It is the
assumption itself that dies: there is no such set.

You used none of the axioms. This pattern, a condition applied to the very thing it defines, comes back three levels from now."

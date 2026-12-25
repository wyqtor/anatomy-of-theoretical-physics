import Game.Metadata

World "Axioms"
Level 2
Title "No set of all sets"

variable {V : Type} [SchullerZF V]

/-- There is no set $u$ with $\forall x,\ x \in u$. -/
Statement russell : ¬ ∃ u : V, ∀ x : V, x ∈ u := by
  Hint "A goal `¬ P` is the implication `P → False`. Assume such a `u` exists and take it apart."
  rintro ⟨u, hu⟩
  Hint "Restricted comprehension carves a subset out of `{u}`, given a predicate. Which predicate did Russell pick?"
  obtain ⟨r, hr⟩ := SchullerZF.sep' (fun x : V => x ∉ x) u
  Hint "Now ask Russell's question: is `{r}` a member of itself? Specialise `{hr}` to `{r}`."
  have h := hr r
  Hint (hidden := true) "`{hu} {r}` proves `{r} ∈ {u}`. `simp only [{hu} {r}, true_and] at {h}` removes it."
  simp only [hu r, true_and] at h
  Hint "`{h}` has the shape `P ↔ ¬P`."
  exact iff_not_self h

Conclusion "This is why comprehension has to be *restricted*: carving `{x | x ∉ x}` out of nothing would
rebuild Russell's set. The notes derive the restricted principle from the axiom of replacement. This
game takes it as an axiom instead."

NewTactic rintro «have» simp
NewTheorem SchullerZF.sep' iff_not_self true_and

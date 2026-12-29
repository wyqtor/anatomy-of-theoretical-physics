import Game.Metadata
import Game.Levels.Axioms.L03_Russell
import Game.Levels.Axioms.L07_Comprehension

World "Axioms"
Level 8
Title "No set of all sets"

Introduction "Restricted comprehension only carves subsets out of a set you already have. If there were a set of *all* sets, the restriction would be no
restriction at all."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- There is no set $u$ with $\forall x,\ x \in u$. -/
Statement no_universe : ¬ ∃ u : V, ∀ x : V, x ∈ u := by
  Branch
    intro packed
    Hint (strict := true) "Unpack `{packed}` to name the universal set and its promise about every element."
    Hint (strict := true) (hidden := true) "`obtain ⟨u, hu⟩ := {packed}`"
    obtain ⟨u, hu⟩ := packed
  rintro ⟨u, hu⟩
  Hint "Carve something out of `{u}`. Which predicate would bring Russell back?"
  Hint (hidden := true) "`obtain ⟨r, hr⟩ := comprehension (fun x : V => x ∉ x) {u}`"
  obtain ⟨r, hr⟩ := comprehension (fun x : V => x ∉ x) u
  Hint "You already know that Russell's set does not exist: `apply russell (V := V)`. The bracket tells Lean which
  universe of sets you mean."
  apply russell (V := V)
  refine ⟨r, ?_⟩
  intro x
  rw [hr x]
  Hint "One half of the right side comes for free. Why?"
  exact ⟨fun h => ⟨hu x, h⟩, fun h => h.2⟩

Conclusion "Again the equivalence `hr` is true, because comprehension grants it. What dies is the assumption that `u` exists."

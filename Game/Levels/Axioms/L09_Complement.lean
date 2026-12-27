import Game.Metadata
import Game.Levels.Axioms.L07_Comprehension

World "Axioms"
Level 9
Title "The complement"

Introduction "For `u ⊆ m`, the notes define `m \\ u := {x ∈ m | x ∉ u}` and add that this is a set. Say why."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $m \setminus u$ is a set. -/
Statement complement (m u : V) : ∃ c : V, ∀ z : V, z ∈ c ↔ z ∈ m ∧ z ∉ u := by
  Hint "Which predicate, and which set to carve from?"
  Branch
    refine ⟨m, ?_⟩
    Hint (strict := true) "The two sets may overlap. The original set keeps every element of the overlap. Undo `refine` and filter by nonmembership in the second set."
  exact comprehension (fun z => z ∉ u) m

import Game.Metadata
import Game.Levels.Axioms.L07_Comprehension

World "Axioms"
Level 10
Title "The intersection"

Introduction "`⋂ x` is supposed to contain what lies in *every* element of `x`. The notes define it as `{a ∈ ⋃ x | ∀ b ∈ x : a ∈ b}`.

Why carve it from `⋃ x`? And is the condition `a ∈ ⋃ x` a real restriction? Not if `x` has an element."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $x$ is non-empty, there is a set whose elements are exactly the common elements of all $b \in x$. -/
Statement intersection (x : V) (hx : ∃ b : V, b ∈ x) :
    ∃ i : V, ∀ a : V, a ∈ i ↔ ∀ b : V, b ∈ x → a ∈ b := by
  Hint "Get the union first, then carve."
  obtain ⟨u, hu⟩ := union' x
  Branch
    refine ⟨u, ?_⟩
    Hint (strict := true) "The union asks for membership in *some* member. You need *every* member. Undo `refine` and use the union as the set to filter."
  obtain ⟨i, hi⟩ := comprehension (fun a => ∀ b : V, b ∈ x → a ∈ b) u
  refine ⟨i, ?_⟩
  intro a
  rw [hi a]
  constructor
  · intro h
    exact h.2
  · intro h
    Hint "It remains to see that `{a}` lies in the union. Here `{hx}` comes in."
    refine ⟨?_, h⟩
    rw [hu a]
    obtain ⟨b, hb⟩ := hx
    exact ⟨b, hb, h b hb⟩

Conclusion "For `x = ∅` the condition `∀ b ∈ x : a ∈ b` is true for *every* `a`. A set of all such `a` would be the set of all sets. That is why the
notes carve from `⋃ x`: their `⋂ ∅` is simply `∅`."

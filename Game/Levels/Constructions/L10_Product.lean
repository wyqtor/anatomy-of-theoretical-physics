import Game.Metadata
import Game.Levels.Axioms

World "Constructions"
Level 10
Title "The Cartesian product"

Introduction "`x × y` should be the set of all `(a, b)` with `a ∈ x` and `b ∈ y`. To get it by comprehension, you need a big set that contains all these
pairs. Suppose `U` contains all elements of `x` and of `y`; the set `⋃ {x, y}` does. In which set built from `U` does `(a, b) = {a, {a, b}}` lie?"

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $x \times y$ is a set. -/
Statement product_exists (x y U : V) (hx : x ⊆ U) (hy : y ⊆ U) :
    ∃ p : V, ∀ z : V, z ∈ p ↔ ∃ a b : V, a ∈ x ∧ b ∈ y ∧ z = OPair a b := by
  Hint "The first element `a` of the pair lies in `U`, the second element `\{a, b}` lies in `P(U)`. So the pair is a subset of `U ∪ P(U)`, and an element
  of the power set of that."
  Hint (hidden := true) "`obtain ⟨p, hp⟩ := comprehension (fun z => ∃ a b : V, a ∈ {x} ∧ b ∈ {y} ∧ z = OPair a b) (Power (BigUnion (Pair {U} (Power {U}))))`"
  Branch
    refine ⟨U, ?_⟩
    Hint (strict := true) "The bound contains the coordinates. It need not contain the ordered pairs. Retry `refine`. What set contains both a coordinate and a pair of coordinates as elements?"
  obtain ⟨p, hp⟩ := comprehension (fun z => ∃ a b : V, a ∈ x ∧ b ∈ y ∧ z = OPair a b)
    (Power (BigUnion (Pair U (Power U))))
  refine ⟨p, ?_⟩
  intro z
  rw [hp z]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨a, b, ha, hb, e⟩ := h
    rw [e, mem_Power]
    Hint "An inclusion: take an element `c` of the pair and see which of the two it is."
    intro c hc
    rw [mem_BigUnion]
    rcases mem_OPair.1 hc with e' | e'
    · rw [e']
      exact ⟨U, mem_Pair.2 (Or.inl rfl), hx a ha⟩
    · rw [e']
      refine ⟨Power U, mem_Pair.2 (Or.inr rfl), ?_⟩
      rw [mem_Power]
      intro d hd
      rcases mem_Pair.1 hd with e'' | e''
      · rw [e'']
        exact hx a ha
      · rw [e'']
        exact hy b hb

NewTheorem SchullerZF.mem_Power SchullerZF.mem_BigUnion
NewDefinition SchullerZF.Power SchullerZF.BigUnion

import Game.Metadata

World "Convergence"
Level 1
Title "Everything converges to everything"

Introduction "A sequence is a map `q : ℕ → M`. It converges against `a` if

`∀ U ∈ O, a ∈ U → ∃ N, ∀ n > N, q n ∈ U`

This is `ConvergesTo O q a`. No distance, no `ε`, only open sets."

open Schuller Set

/-- In the chaotic topology, every sequence converges to every point. -/
Statement chaotic_converges {M : Type} (q : ℕ → M) (a : M) :
    ConvergesTo ({∅, univ} : Set (Set M)) q a := by
  Hint "An open set `U`, a proof that it is in the list, a proof that `{a} ∈ U`: `rintro U (rfl | rfl) ha`."
  Branch
    intro U hU ha
    exfalso
    Hint (strict := true) "The whole space does contain the limit, so these assumptions can all hold. Undo `exfalso`. Split the open-set membership into the empty and whole cases."
  Branch
    intro U hU
    Hint (strict := true) "Split `{hU}` into the two possible open sets. Take the membership of the limit in each case."
    Hint (strict := true) (hidden := true) "`rcases {hU} with rfl | rfl <;> intro ha`"
    intro ha
    Hint (strict := true) "Which of the two open sets could contain the limit? Split `{hU}`."
    Hint (strict := true) (hidden := true) "`rcases {hU} with rfl | rfl`"
    rcases hU with rfl | rfl
  rintro U (rfl | rfl) ha
  · Hint "`{ha}` says that `{a}` is an element of the empty set."
    exact ha.elim
  · refine ⟨0, ?_⟩
    intro n hn
    exact trivial

Conclusion "A sequence can have many limits. Whether it does is up to the topology."

NewDefinition Schuller.ConvergesTo

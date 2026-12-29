import Game.Metadata

World "Topology"
Level 3
Title "The coarsest and the finest"

Introduction "`O₁` is *coarser* than `O₂` if `O₁ ⊆ O₂`. The notes: *clearly, the chaotic topology is the coarsest topology on any given set, while the discrete
topology is the finest.*"

open Set

/-- $\{\emptyset, M\} \subseteq \mathcal O \subseteq \mathcal P(M)$ for every topology $\mathcal O$ on $M$. -/
Statement coarsest_finest {M : Type} (O : Set (Set M)) (hO : IsTopology O) :
    {∅, univ} ⊆ O ∧ O ⊆ univ := by
  Hint "Which of the three axioms do you need? Take them out of `{hO}`."
  Branch
    exfalso
    Hint (strict := true) "The chaotic and discrete examples show these axioms are consistent. Undo `exfalso`. Which two sets must every topology contain?"
  obtain ⟨h0, h1, h2, h3⟩ := hO
  constructor
  · Branch
      intro U packed
      Hint (strict := true) "Use `{packed}` to split into the empty set and the whole space."
      Hint (strict := true) (hidden := true) "`rcases {packed} with rfl | rfl`"
      rcases packed with rfl | rfl
    rintro U (rfl | rfl)
    · exact h0
    · exact h1
  · intro U hU
    exact trivial

import Game.Metadata

World "NewTopologies"
Level 1
Title "The induced topology"

Introduction "In the notes, `N ⊆ M` is a set and `O|_N = {U ∩ N | U ∈ O}`. In Lean, `N : Set M` becomes
the *type* `↥N`, and `U ∩ N` becomes the pre-image `Subtype.val ⁻¹' U` under the inclusion. The mathematics is the same;
the bookkeeping is not."

open Set

variable {M : Type}

/-- If $\mathcal O$ is a topology on $M$ and $N \subseteq M$, then $\mathcal O|_N$ is a topology on $N$. -/
Statement induced_isTopology (O : Set (Set M)) (hO : IsTopology O) (N : Set M) :
    IsTopology (induced N O) := by
  obtain ⟨h0, h1, h2, h3⟩ := hO
  Hint "`∅` and `N` are the restrictions of `∅` and `M`. Intersections restrict to intersections."
  refine ⟨⟨∅, h0, rfl⟩, ⟨univ, h1, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
    exact ⟨S ∩ T, h2 S hS T hT, rfl⟩
  · intro C hC
    Hint "The notes pick one `U_α` for each `α`. That is a *choice*, one per member of `{C}`.
    Can you avoid choosing? Take *every* open `U` whose restriction lies in `{C}`."
    Branch
      refine ⟨univ, h1, ?_⟩
      Hint (strict := true) "The whole space restricts to the whole subtype, but the union might cover only part of it. Undo `refine` and collect just the opens whose restrictions belong to the family."
    refine ⟨⋃₀ {U | U ∈ O ∧ Subtype.val ⁻¹' U ∈ C}, h3 _ (fun U hU => hU.1), ?_⟩
    ext x
    simp only [mem_sUnion, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨V, hV, hx⟩
      obtain ⟨U, hU, rfl⟩ := hC hV
      exact ⟨U, ⟨hU, hV⟩, hx⟩
    · rintro ⟨U, ⟨-, hUC⟩, hx⟩
      exact ⟨_, hUC, hx⟩

Conclusion "You proved it without the axiom of choice: the union of *all* witnesses works as well as a chosen one."

NewTheorem Set.mem_ofPred_eq
NewDefinition induced Subtype.val

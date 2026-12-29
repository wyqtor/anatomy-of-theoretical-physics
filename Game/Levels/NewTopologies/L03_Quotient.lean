import Game.Metadata
import Game.Levels.Maps

World "NewTopologies"
Level 3
Title "The quotient topology"

Introduction "Let `q m = [m]` be the map that sends a point to its class. A set `U` of classes is open if `q ⁻¹' U` is open. That this is a topology is not proved in the notes.

You know everything that is needed: it is how pre-images treat `∅`, `M`, `∩` and `⋃`. The proof does not even use that `q` comes from an equivalence relation."

open Set

/-- If $\mathcal O$ is a topology on $M$, then $\{U \mid \mathrm{preim}_q(U) \in \mathcal O\}$ is a topology on $M/\sim$. -/
Statement quotient_isTopology {M Q : Type} (q : M → Q) (O : Set (Set M)) (hO : IsTopology O) :
    IsTopology (Schuller.quotientTop q O) := by
  Branch
    unfold Schuller.quotientTop
    Hint (strict := true) "An open set in the quotient has an open pre-image in the source. You can keep this expansion, or Retry `unfold` for the shorter display. Unpack the four original topology axioms next."
  obtain ⟨h0, h1, h2, h3⟩ := hO
  Hint "The pre-images of `∅` and of everything are `∅` and `M`, by definition. So the first two goals are `{h0}` and `{h1}`."
  refine ⟨h0, h1, ?_, ?_⟩
  · intro U hU V hV
    exact h2 _ hU _ hV
  · intro C hC
    Hint "The family of the pre-images is `\{S | ∃ V ∈ {C}, S = {q} ⁻¹' V}`. Its union is open, by `{h3}`."
    Branch
      unfold Schuller.quotientTop
      Hint (strict := true) "The union lives in the target. The union axiom you have lives in the source. Undo `unfold` to return to the shorter display, then use `{h3}` on the family of pre-images. What does `preim_union` say about its union?"
    have h := h3 {S | ∃ V ∈ C, S = q ⁻¹' V} (by
      Branch
        intro S packed
        Hint (strict := true) "Unpack `{packed}` to recover the target set and replace the source set by its pre-image."
        Hint (strict := true) (hidden := true) "`obtain ⟨V, hV, rfl⟩ := {packed}`"
        obtain ⟨V, hV, rfl⟩ := packed
      rintro S ⟨V, hV, rfl⟩
      exact hC hV)
    Hint "And its union is the pre-image of the union: `preim_union`, read from right to left."
    rw [← preim_union] at h
    exact h

NewTactic unfold
NewDefinition Schuller.quotientTop

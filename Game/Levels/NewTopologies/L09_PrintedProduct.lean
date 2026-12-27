import Game.Metadata

World "NewTopologies"
Level 9
Title "A missing condition"

Introduction "The notes define the product topology like this: `U` is open if for all `p ∈ U` there are open sets `S` and `T` with `S × T ⊆ U`.

Read this again, slowly. What is `p` doing there? `printedProductTop` is this definition, letter by letter. In Lean, `S × T` is written `S ×ˢ T`."

open Schuller Set

/-- With the definition as printed, *every* subset of $A \times B$ is open. -/
Statement printed_product {A B : Type} (OA : Set (Set A)) (OB : Set (Set B)) (hA : IsTopology OA)
    (hB : IsTopology OB) : printedProductTop OA OB = univ := by
  ext U
  constructor
  · intro h
    exact trivial
  · intro h p hp
    Hint "Nobody asks for `{p} ∈ S × T`. Which `S` and `T` always work?"
    Branch
      refine ⟨univ, hA.2.1, univ, hB.2.1, ?_⟩
      Hint (strict := true) "The entire product need not fit inside this set. Undo `refine`. The printed definition forgot to require the box to contain the point. How small could the box be?"
    exact ⟨∅, hA.1, ∅, hB.1, by simp⟩

Conclusion "The condition should be `p ∈ S × T` *and* `S × T ⊆ U`. Without the first part, you would get the discrete topology, on `ℝ × ℝ` as well."

NewDefinition Schuller.printedProductTop

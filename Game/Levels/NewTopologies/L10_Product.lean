import Game.Metadata

World "NewTopologies"
Level 10
Title "The product topology"

Introduction "`productTop OA OB` is the corrected definition: for every `p ∈ U` there are open sets `S` and `T` with `p ∈ S × T` and `S × T ⊆ U`."

open Schuller Set

/-- The product topology is a topology. -/
Statement product_isTopology {A B : Type} (OA : Set (Set A)) (OB : Set (Set B)) (hA : IsTopology OA)
    (hB : IsTopology OB) : IsTopology (productTop OA OB) := by
  obtain ⟨a0, a1, a2, a3⟩ := hA
  obtain ⟨b0, b1, b2, b3⟩ := hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hp.elim
  · intro p hp
    Branch
      refine ⟨∅, a0, ∅, b0, ?_⟩
      Hint (strict := true) "Last level’s empty box misses this point. Undo `refine`. In the corrected definition the two sides must contain the two coordinates."
    exact ⟨univ, a1, univ, b1, ⟨trivial, trivial⟩, by simp⟩
  · Branch
      intro U hU V hV p packed
      Hint (strict := true) "Unpack `{packed}`. Membership in the intersection lets you ask each open set for a box."
      Hint (strict := true) (hidden := true) "`obtain ⟨hpU, hpV⟩ := {packed}`"
      obtain ⟨hpU, hpV⟩ := packed
    rintro U hU V hV p ⟨hpU, hpV⟩
    Hint "Around `{p}`, you have a box in `{U}` and a box in `{V}`. Draw two overlapping boxes. What is their intersection?"
    obtain ⟨S, hS, T, hT, hp, h⟩ := hU p hpU
    obtain ⟨S', hS', T', hT', hp', h'⟩ := hV p hpV
    Branch
      refine ⟨S, hS, T, hT, hp, ?_⟩
      Hint (strict := true) "The first box might stick out of the second open set. Retry `refine` and intersect the corresponding sides of both boxes."
    refine ⟨S ∩ S', a2 S hS S' hS', T ∩ T', b2 T hT T' hT', ⟨⟨hp.1, hp'.1⟩, ⟨hp.2, hp'.2⟩⟩, ?_⟩
    Branch
      intro x packed
      Hint (strict := true) "Unpack `{packed}` into the two coordinate conditions. Each contains information about both boxes."
      Hint (strict := true) (hidden := true) "`obtain ⟨hx, hx'⟩ := {packed}`"
      obtain ⟨hx, hx'⟩ := packed
    rintro x ⟨hx, hx'⟩
    exact ⟨h ⟨hx.1, hx'.1⟩, h' ⟨hx.2, hx'.2⟩⟩
  · Branch
      intro C hC p packed
      Hint (strict := true) "Which open set supplies the box? Unpack `{packed}` to find a member of the family containing the point."
      Hint (strict := true) (hidden := true) "`obtain ⟨U, hU, hp⟩ := {packed}`"
      obtain ⟨U, hU, hp⟩ := packed
    rintro C hC p ⟨U, hU, hp⟩
    obtain ⟨S, hS, T, hT, hpST, h⟩ := hC hU p hp
    refine ⟨S, hS, T, hT, hpST, ?_⟩
    intro x hx
    exact ⟨U, hU, h hx⟩

NewDefinition Schuller.productTop

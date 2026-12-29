import Game.Metadata
import Game.Levels.Equivalence

World "NewTopologies"
Level 4
Title "Two definitions, one topology"

Introduction "The notes define the quotient topology twice. First: a set `U` of classes is open if `⋃ U` is open. Second: `U` is open if `q ⁻¹' U` is open. They call these definitions equivalent.
They are, because the two sets are the same.

Here `cls r` is the map `m ↦ [m]`, and `hU` says that `U` really consists of classes."

open Schuller

/-- $\bigcup U = \mathrm{preim}_q(U)$ for every set $U$ of equivalence classes. -/
Statement two_definitions {M : Type} {r : M → M → Prop} (h : Equivalence r) (U : Set (Set M))
    (hU : ∀ c ∈ U, ∃ m, c = cls r m) : ⋃₀ U = cls r ⁻¹' U := by
  ext x
  constructor
  · Branch
      intro packed
      Hint (strict := true) "Unpack `{packed}` to name the class that contains the point and belongs to the family."
      Hint (strict := true) (hidden := true) "`obtain ⟨c, hc, hx⟩ := {packed}`"
      obtain ⟨c, hc, hx⟩ := packed
    rintro ⟨c, hc, hx⟩
    obtain ⟨m, rfl⟩ := hU c hc
    Hint "The goal is `[{x}] ∈ U`. You know `[{m}] ∈ U` and `{x} ∈ [{m}]`. Which theorem about classes helps?"
    rw [Set.mem_preimage, class_eq h hx]
    exact hc
  · intro hx
    Hint "Which class contains `{x}`?"
    exact ⟨cls r x, hx, h.refl x⟩

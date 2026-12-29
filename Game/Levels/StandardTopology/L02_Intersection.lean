import Game.Metadata

World "StandardTopology"
Level 2
Title "Axiom (ii)"

Introduction "You have a ball of radius `r₁` inside `U` and a ball of radius `r₂` inside `V`. You need one ball inside both."

open Schuller

/-- $U, V \in \mathcal O_{\mathrm{std}} \Rightarrow U \cap V \in \mathcal O_{\mathrm{std}}$. -/
Statement std_inter {X : Type} [MetricSpace X] (U : Set X) (hU : U ∈ Ostd X) (V : Set X) (hV : V ∈ Ostd X) :
    U ∩ V ∈ Ostd X := by
  rw [mem_Ostd] at *
  Branch
    intro p packed
    Hint (strict := true) "Unpack `{packed}` into the two membership proofs. Each one lets you ask for a radius."
    Hint (strict := true) (hidden := true) "`obtain ⟨hpU, hpV⟩ := {packed}`"
    obtain ⟨hpU, hpV⟩ := packed
  rintro p ⟨hpU, hpV⟩
  Hint "Get the two radii."
  obtain ⟨r₁, hr₁, h₁⟩ := hU p hpU
  obtain ⟨r₂, hr₂, h₂⟩ := hV p hpV
  Hint "What does the proof in the notes do with `{r₁}` and `{r₂}`? The fact you need is `lt_min {hr₁} {hr₂}`."
  Branch
    refine ⟨r₁, hr₁, ?_⟩
    Hint (strict := true) "This radius protects just one side of the intersection. The other radius may be smaller. Retry `refine` with a bound that respects both."
  Branch
    refine ⟨r₂, hr₂, ?_⟩
    Hint (strict := true) "This radius protects just one side of the intersection. The other radius may be smaller. Retry `refine` with a bound that respects both."
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro x hx
  Hint "`{hx}` gives you both, by `lt_min_iff : a < min b c ↔ a < b ∧ a < c`."
  rw [lt_min_iff] at hx
  exact ⟨h₁ x hx.1, h₂ x hx.2⟩

Conclusion "With infinitely many sets there would be infinitely many radii, and their minimum need not exist. That is why axiom (ii) only speaks about two sets."

NewTheorem lt_min lt_min_iff
NewDefinition Min.min

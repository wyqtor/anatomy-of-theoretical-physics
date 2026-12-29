import Game.Metadata

World "StandardTopology"
Level 3
Title "Axiom (iii)"

open Schuller

/-- $C \subseteq \mathcal O_{\mathrm{std}} \Rightarrow \bigcup C \in \mathcal O_{\mathrm{std}}$. -/
Statement std_union {X : Type} [MetricSpace X] (C : Set (Set X)) (hC : C ⊆ Ostd X) :
    ⋃₀ C ∈ Ostd X := by
  rw [mem_Ostd]
  Hint "A point of the union lies in some member of `{C}`: `rintro p ⟨U, hUC, hpU⟩`."
  Branch
    intro p packed
    Hint (strict := true) "Which open set contains the point? Unpack `{packed}` into a set, its place in the family and the point’s membership in it."
    Hint (strict := true) (hidden := true) "`obtain ⟨U, hUC, hpU⟩ := {packed}`"
    obtain ⟨U, hUC, hpU⟩ := packed
  rintro p ⟨U, hUC, hpU⟩
  Hint "`{hC}` turns a member of `{C}` into an open set."
  Branch
    refine ⟨1, ?_⟩
    Hint (strict := true) "An open set can be much narrower than that. Undo `refine` and borrow a radius from the member of the union containing this point."
  have hU := hC hUC
  rw [mem_Ostd] at hU
  obtain ⟨r, hr, h⟩ := hU p hpU
  refine ⟨r, hr, ?_⟩
  intro x hx
  exact ⟨U, hUC, h x hx⟩

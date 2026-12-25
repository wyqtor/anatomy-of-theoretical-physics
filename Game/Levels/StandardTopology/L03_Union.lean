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
  rintro p ⟨U, hUC, hpU⟩
  Hint "`{hC}` turns a member of `{C}` into an open set."
  have hU := hC hUC
  rw [mem_Ostd] at hU
  obtain ⟨r, hr, h⟩ := hU p hpU
  refine ⟨r, hr, ?_⟩
  intro x hx
  exact ⟨U, hUC, h x hx⟩

import Game.Metadata

World "Maps"
Level 8
Title "Pre-images respect unions"

Introduction "`⋃₀ C` is the union of a family `C` of sets. A proof of `b ∈ ⋃₀ C` is a triple `⟨V, hV, hb⟩`: a set `V`, a proof of `V ∈ C`, and a proof of `b ∈ V`."

/-- $\mathrm{preim}_\varphi(\bigcup C) = \bigcup_{V \in C} \mathrm{preim}_\varphi(V)$. -/
Statement preim_union {A B : Type} (φ : A → B) (C : Set (Set B)) :
    φ ⁻¹' (⋃₀ C) = ⋃₀ {S | ∃ V ∈ C, S = φ ⁻¹' V} := by
  ext a
  constructor
  · rintro ⟨V, hV, ha⟩
    Hint "Which member of the family on the right contains `{a}`?"
    Branch
      refine ⟨∅, ?_⟩
      Hint (strict := true) "The set you supply must contain the point. The empty set never does. Undo `refine`. Which pre-image contains the point by the evidence you unpacked?"
    exact ⟨φ ⁻¹' V, ⟨V, hV, rfl⟩, ha⟩
  · Hint "`rintro ⟨S, ⟨V, hV, rfl⟩, ha⟩` unpacks everything, including where `S` came from."
    rintro ⟨S, ⟨V, hV, rfl⟩, ha⟩
    exact ⟨V, hV, ha⟩

NewTheorem Set.mem_sUnion

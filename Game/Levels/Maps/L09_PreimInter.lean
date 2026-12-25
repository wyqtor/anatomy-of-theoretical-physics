import Game.Metadata

World "Maps"
Level 9
Title "Pre-images respect intersections"

Introduction "`b ∈ ⋂₀ C` means `∀ V ∈ C, b ∈ V`, so a proof of it is a function: feed it `V` and a proof of `V ∈ C`. The notes say *similarly*. Is it?"

/-- $\mathrm{preim}_\varphi(\bigcap C) = \bigcap_{V \in C} \mathrm{preim}_\varphi(V)$. -/
Statement preim_inter {A B : Type} (φ : A → B) (C : Set (Set B)) :
    φ ⁻¹' (⋂₀ C) = ⋂₀ {S | ∃ V ∈ C, S = φ ⁻¹' V} := by
  ext a
  constructor
  · rintro h S ⟨V, hV, rfl⟩
    exact h V hV
  · intro h V hV
    Hint "Feed `{h}` the right member of the family."
    exact h (φ ⁻¹' V) ⟨V, hV, rfl⟩

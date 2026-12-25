import Game.Metadata

World "Maps"
Level 7
Title "Pre-images respect differences"

/-- $\mathrm{preim}_\varphi(U \setminus V) = \mathrm{preim}_\varphi(U) \setminus \mathrm{preim}_\varphi(V)$. -/
Statement preim_diff {A B : Type} (φ : A → B) (U V : Set B) :
    φ ⁻¹' (U \ V) = φ ⁻¹' U \ φ ⁻¹' V := by
  Hint "Two sets are equal if they have the same elements: `ext a`."
  ext a
  Hint "Membership in `{U} \\ {V}` is a pair: a proof of `∈ {U}` and a proof of `∉ {V}`."
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2⟩

Conclusion "Every step in the chain of equivalences in the notes just unfolds a definition, and so does yours. `rfl` would have done it too."

NewTactic ext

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
  · Branch
      intro packed
      Hint (strict := true) "Which set contains the image of the point? Unpack `{packed}` to expose that set and both membership proofs."
      Hint (strict := true) (hidden := true) "`obtain ⟨V, hV, ha⟩ := {packed}`"
      obtain ⟨V, hV, ha⟩ := packed
    rintro ⟨V, hV, ha⟩
    Hint "Which member of the family on the right contains `{a}`?"
    Branch
      refine ⟨∅, ?_⟩
      Hint (strict := true) "The set you supply must contain the point. The empty set never does. Undo `refine`. Which pre-image contains the point by the evidence you unpacked?"
    exact ⟨φ ⁻¹' V, ⟨V, hV, rfl⟩, ha⟩
  · Hint "`rintro ⟨S, ⟨V, hV, rfl⟩, ha⟩` unpacks everything, including where `S` came from."
    Branch
      intro packed
      Hint (strict := true) "Unpack `{packed}` twice in one pattern. Recover a pre-image, the set it came from and the evidence about the point."
      Hint (strict := true) (hidden := true) "`obtain ⟨S, ⟨V, hV, rfl⟩, ha⟩ := {packed}`"
      obtain ⟨S, ⟨V, hV, rfl⟩, ha⟩ := packed
    rintro ⟨S, ⟨V, hV, rfl⟩, ha⟩
    Hint "Which set in the original family contains the image? Reuse the membership proof you just recovered."
    Hint (hidden := true) "`exact ⟨{V}, {hV}, {ha}⟩`"
    exact ⟨V, hV, ha⟩

NewTheorem Set.mem_sUnion

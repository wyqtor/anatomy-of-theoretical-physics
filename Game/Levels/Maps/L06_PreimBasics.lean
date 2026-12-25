import Game.Metadata

World "Maps"
Level 6
Title "Pre-images of nothing and everything"

Introduction "`φ ⁻¹' V` is Lean's notation for the pre-image `{a | φ a ∈ V}`. It exists for *every* map, bijection or not. Topology is full of it, so the next four
levels are worth knowing by heart."

/-- $\mathrm{preim}_\varphi(\emptyset) = \emptyset$ and $\mathrm{preim}_\varphi(B) = A$. -/
Statement preim_empty_univ {A B : Type} (φ : A → B) :
    φ ⁻¹' (∅ : Set B) = ∅ ∧ φ ⁻¹' (Set.univ : Set B) = Set.univ := by
  Hint "Which `a` satisfy `{φ} a ∈ ∅`? Which satisfy `{φ} a ∈ B`? Once you unfold the definitions, both sides are the same."
  constructor
  · rfl
  · rfl

NewTheorem Set.mem_preimage
NewDefinition Set Set.univ

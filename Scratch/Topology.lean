import Mathlib

open Set

/-- Schuller, Def. 4.1, verbatim: `O ⊆ P(M)` with (i) `∅, M ∈ O`, (ii) binary intersections, (iii) arbitrary unions. -/
def IsTopology {M : Type*} (O : Set (Set M)) : Prop :=
  ∅ ∈ O ∧ univ ∈ O ∧ (∀ U ∈ O, ∀ V ∈ O, U ∩ V ∈ O) ∧ (∀ C ⊆ O, ⋃₀ C ∈ O)

variable {M N : Type*}

/-- Example: the chaotic topology. -/
theorem chaotic : IsTopology ({∅, univ} : Set (Set M)) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · rintro U (rfl | rfl) V (rfl | rfl) <;> simp
  · intro C hC
    by_cases h : (univ : Set M) ∈ C
    · right; exact eq_univ_of_univ_subset (subset_sUnion_of_mem h)
    · left
      apply sUnion_eq_empty.2
      intro t ht
      rcases hC ht with rfl | rfl
      · rfl
      · exact absurd ht h

/-- Example: the discrete topology `P(M)`. -/
theorem discrete : IsTopology (𝒫 (univ : Set M)) :=
  ⟨empty_subset _, subset_univ _, fun _ _ _ _ => subset_univ _, fun _ _ => subset_univ _⟩

/-- Schuller's axiom (i) is half-redundant: `∅ = ⋃ ∅`. Mathlib's `TopologicalSpace` drops it. -/
theorem empty_mem_of {O : Set (Set M)} (h : ∀ C ⊆ O, ⋃₀ C ∈ O) : ∅ ∈ O := by
  simpa using h ∅ (empty_subset _)

/-- Proposition: induced (subset) topology. In Lean, `N ⊆ M` becomes the *type* `↥N`. -/
def induced (N : Set M) (O : Set (Set M)) : Set (Set N) := {V | ∃ U ∈ O, V = Subtype.val ⁻¹' U}

theorem induced_isTopology {O : Set (Set M)} (hO : IsTopology O) (N : Set M) :
    IsTopology (induced N O) := by
  obtain ⟨h0, h1, h2, h3⟩ := hO
  refine ⟨⟨∅, h0, rfl⟩, ⟨univ, h1, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
    exact ⟨S ∩ T, h2 S hS T hT, rfl⟩
  · -- Schuller picks a U_α for every α (a choice!). Here: take *all* witnesses at once.
    intro C hC
    refine ⟨⋃₀ {U | U ∈ O ∧ Subtype.val ⁻¹' U ∈ C}, h3 _ (fun U hU => hU.1), ?_⟩
    ext x
    simp only [mem_sUnion, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨V, hV, hx⟩
      obtain ⟨U, hU, rfl⟩ := hC hV
      exact ⟨U, ⟨hU, hV⟩, hx⟩
    · rintro ⟨U, ⟨-, hUC⟩, hx⟩
      exact ⟨_, hUC, hx⟩

/-- Quotient topology. Rea's transcription writes `{U ∈ M/∼ | …}`; Lean forces `U : Set (M/∼)`. -/
def quotientTop (s : Setoid M) (O : Set (Set M)) : Set (Set (Quotient s)) :=
  {U | Quotient.mk s ⁻¹' U ∈ O}

theorem quotientTop_isTopology {O : Set (Set M)} (hO : IsTopology O) (s : Setoid M) :
    IsTopology (quotientTop s O) := by
  obtain ⟨h0, h1, h2, h3⟩ := hO
  refine ⟨h0, h1, fun U hU V hV => h2 _ hU _ hV, fun C hC => ?_⟩
  show Quotient.mk s ⁻¹' ⋃₀ C ∈ O
  rw [preimage_sUnion, ← sUnion_image]
  exact h3 _ (by rintro _ ⟨U, hU, rfl⟩; exact hC hU)

/-- Continuity, Schuller-style, and composition. -/
def SContinuous (OM : Set (Set M)) (ON : Set (Set N)) (φ : M → N) : Prop := ∀ S ∈ ON, φ ⁻¹' S ∈ OM

theorem cont_comp {P : Type*} {OM : Set (Set M)} {ON : Set (Set N)} {OP : Set (Set P)}
    {φ : M → N} {ψ : N → P} (hφ : SContinuous OM ON φ) (hψ : SContinuous ON OP ψ) : SContinuous OM OP (ψ ∘ φ) :=
  fun S hS => hφ _ (hψ S hS)

/-- The standard topology on ℝ^d via open balls. -/
def Ostd (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {U | ∀ p ∈ U, ∃ r > 0, Metric.ball p r ⊆ U}

theorem Ostd_isTopology (d : ℕ) : IsTopology (Ostd d) := by
  refine ⟨fun p hp => hp.elim, fun p _ => ⟨1, one_pos, subset_univ _⟩, ?_, ?_⟩
  · intro U hU V hV p ⟨hpU, hpV⟩
    obtain ⟨r₁, hr₁, h₁⟩ := hU p hpU
    obtain ⟨r₂, hr₂, h₂⟩ := hV p hpV
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q hq => ⟨h₁ ?_, h₂ ?_⟩⟩
    · exact Metric.ball_subset_ball (min_le_left _ _) hq
    · exact Metric.ball_subset_ball (min_le_right _ _) hq
  · rintro C hC p ⟨U, hUC, hpU⟩
    obtain ⟨r, hr, h⟩ := hC hUC p hpU
    exact ⟨r, hr, h.trans (subset_sUnion_of_mem hUC)⟩

/-- Bridge to Mathlib: Schuller's topology *is* a `TopologicalSpace`, and O_std is Mathlib's. -/
@[instance_reducible] def IsTopology.toTopologicalSpace {O : Set (Set M)} (hO : IsTopology O) : TopologicalSpace M where
  IsOpen U := U ∈ O
  isOpen_univ := hO.2.1
  isOpen_inter U V hU hV := hO.2.2.1 U hU V hV
  isOpen_sUnion C hC := hO.2.2.2 C hC

theorem Ostd_eq_isOpen (d : ℕ) : Ostd d = {U | IsOpen U} := by
  ext U; exact Metric.isOpen_iff.symm

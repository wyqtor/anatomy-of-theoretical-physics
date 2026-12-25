import Mathlib

/-! Lecture 9 on a genuine Mathlib manifold: closure of Schuller's `T_pM` under `⊕`,
with the chart `(U, x)` = `extChartAt 𝓘(ℝ, E) p`.

`Xm_add` is the computation, `sigma_mdifferentiableAt` says that `σ` is a legitimate curve near `p`,
and `Xm_closed` puts the two together. Curves are only required to be differentiable at `0`, and `σ`
is only controlled near `0`; Schuller asks for smooth curves. -/

open Manifold Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- `X_{γ,p}(f) := (f ∘ γ)'(0)` -/
noncomputable def Xm (γ : ℝ → M) (f : M → ℝ) : ℝ := deriv (f ∘ γ) 0

theorem Xm_add (p : M) (γ δ : ℝ → M) (hγ0 : γ 0 = p) (hδ0 : δ 0 = p)
    (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) γ 0) (hδ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) δ 0)
    (f : M → ℝ) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f p) :
    let x := extChartAt 𝓘(ℝ, E) p
    let σ : ℝ → M := fun t => x.symm (x (γ t) + x (δ t) - x p)
    σ 0 = p ∧ Xm σ f = Xm γ f + Xm δ f := by
  intro x σ
  -- (1) `f ∘ x⁻¹ : ℝ^d → ℝ` is differentiable at `x(p)`
  have hg : DifferentiableAt ℝ (f ∘ x.symm) (x p) := by
    have h := ((mdifferentiableAt_iff f p).1 hf).2
    simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, differentiableWithinAt_univ, x] using h
  -- (2) the coordinate expressions `x ∘ γ`, `x ∘ δ` are differentiable at 0
  have hcoord : ∀ η : ℝ → M, η 0 = p → MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) η 0 →
      DifferentiableAt ℝ (x ∘ η) 0 := by
    intro η hη0 hη
    have h := ((mdifferentiableAt_iff η 0).1 hη).2
    simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, differentiableWithinAt_univ, hη0, x] using h
  -- (3) locality, which the notes wave through: near 0, `f ∘ η = (f ∘ x⁻¹) ∘ (x ∘ η)`
  have hloc : ∀ η : ℝ → M, η 0 = p → ContinuousAt η 0 →
      f ∘ η =ᶠ[𝓝 0] (f ∘ x.symm) ∘ (x ∘ η) := by
    intro η hη0 hηc
    have hsrc : x.source ∈ 𝓝 (η 0) := hη0 ▸ extChartAt_source_mem_nhds p
    filter_upwards [hηc.preimage_mem_nhds hsrc] with t ht
    simp only [Function.comp_apply, x.left_inv ht]
  -- (4) chain rule along a coordinate curve
  have hchain : ∀ η : ℝ → M, η 0 = p → MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) η 0 →
      deriv (f ∘ η) 0 = fderiv ℝ (f ∘ x.symm) (x p) (deriv (x ∘ η) 0) := by
    intro η hη0 hη
    rw [(hloc η hη0 hη.continuousAt).deriv_eq]
    exact (hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hcoord η hη0 hη).hasDerivAt
      (by rw [Function.comp_apply, hη0])).deriv
  refine ⟨?_, ?_⟩
  · show x.symm (x (γ 0) + x (δ 0) - x p) = p
    rw [hγ0, hδ0, add_sub_cancel_right]; exact extChartAt_to_inv p
  · -- (5) Schuller's computation: `f ∘ σ = (f ∘ x⁻¹) ∘ c` with `c = x∘γ + x∘δ - x(p)`
    have hc : HasDerivAt (fun t => x (γ t) + x (δ t) - x p)
        (deriv (x ∘ γ) 0 + deriv (x ∘ δ) 0) 0 :=
      ((hcoord γ hγ0 hγ).hasDerivAt.add (hcoord δ hδ0 hδ).hasDerivAt).sub_const _
    have hσ : HasDerivAt (f ∘ σ)
        (fderiv ℝ (f ∘ x.symm) (x p) (deriv (x ∘ γ) 0 + deriv (x ∘ δ) 0)) 0 :=
      hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by rw [hγ0, hδ0, add_sub_cancel_right])
    unfold Xm
    rw [hσ.deriv, map_add, hchain γ hγ0 hγ, hchain δ hδ0 hδ]

/-- The coordinate expression `x ∘ η` of a differentiable curve through `p` is differentiable. -/
theorem coord_differentiableAt (p : M) (η : ℝ → M) (hη0 : η 0 = p)
    (hη : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) η 0) :
    DifferentiableAt ℝ (extChartAt 𝓘(ℝ, E) p ∘ η) 0 := by
  have h := ((mdifferentiableAt_iff η 0).1 hη).2
  simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, differentiableWithinAt_univ, hη0] using h

/-- "Note that `σ` is smooth since it is constructed via addition and composition of smooth maps":
the step of the notes that `Xm_add` does not cover. This is where the charts have to be compatible. -/
theorem sigma_mdifferentiableAt [IsManifold 𝓘(ℝ, E) 1 M] (p : M) (γ δ : ℝ → M)
    (hγ0 : γ 0 = p) (hδ0 : δ 0 = p)
    (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) γ 0) (hδ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) δ 0) :
    let x := extChartAt 𝓘(ℝ, E) p
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun t => x.symm (x (γ t) + x (δ t) - x p)) 0 := by
  intro x
  -- the curve `c = x∘γ + x∘δ - x(p)` in `E` is differentiable at `0`, and `c(0) = x(p)`
  have hc : DifferentiableAt ℝ (fun t => x (γ t) + x (δ t) - x p) 0 :=
    ((coord_differentiableAt p γ hγ0 hγ).add (coord_differentiableAt p δ hδ0 hδ)).sub_const _
  have hc0 : x (γ 0) + x (δ 0) - x p = x p := by rw [hγ0, hδ0, add_sub_cancel_right]
  -- `x⁻¹` is differentiable at `x(p)`
  have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) x.symm (x p) :=
    (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target p)).mdifferentiableAt
      (by rw [modelWithCornersSelf_coe, range_id]; exact univ_mem)
  exact MDifferentiableAt.comp (0 : ℝ) (g := x.symm) (hc0.symm ▸ hs) hc.mdifferentiableAt

/-- Closure of `T_pM` under `⊕`: one curve `σ` through `p`, differentiable at `0`, realises
`X_γ ⊕ X_δ` on every `f`. -/
theorem Xm_closed [IsManifold 𝓘(ℝ, E) 1 M] (p : M) (γ δ : ℝ → M) (hγ0 : γ 0 = p) (hδ0 : δ 0 = p)
    (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) γ 0) (hδ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) δ 0) :
    ∃ σ : ℝ → M, σ 0 = p ∧ MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) σ 0 ∧
      ∀ f : M → ℝ, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f p → Xm σ f = Xm γ f + Xm δ f := by
  refine ⟨_, ?_, sigma_mdifferentiableAt p γ δ hγ0 hδ0 hγ hδ,
    fun f hf => (Xm_add p γ δ hγ0 hδ0 hγ hδ f hf).2⟩
  exact (Xm_add p γ δ hγ0 hδ0 hγ hδ (fun _ => 0) mdifferentiableAt_const).1

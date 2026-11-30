import Mathlib

/-! Lecture 9, tangent vectors as directional-derivative operators, in the chart-free case
`M = E` (a real normed space, e.g. ℝ^d with the identity chart). -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `X_{γ,p}(f) := (f ∘ γ)'(0)`. -/
noncomputable def X (γ : ℝ → E) (f : E → ℝ) : ℝ := deriv (f ∘ γ) 0

/-- Closure of `T_pM` under `⊕`: the curve `σ(t) = γ(t) + δ(t) - p` realises `X_γ ⊕ X_δ`. -/
theorem X_add (p : E) (γ δ : ℝ → E) (hγ0 : γ 0 = p) (hδ0 : δ 0 = p)
    (hγ : DifferentiableAt ℝ γ 0) (hδ : DifferentiableAt ℝ δ 0)
    (f : E → ℝ) (hf : DifferentiableAt ℝ f p) :
    X (fun t => γ t + δ t - p) f = X γ f + X δ f := by
  have hσ0 : γ 0 + δ 0 - p = p := by rw [hγ0, hδ0, add_sub_cancel_right]
  have h1 : HasDerivAt (f ∘ fun t => γ t + δ t - p) (fderiv ℝ f p (deriv γ 0 + deriv δ 0)) 0 := by
    have hc : HasDerivAt (fun t => γ t + δ t - p) (deriv γ 0 + deriv δ 0) 0 :=
      (hγ.hasDerivAt.add hδ.hasDerivAt).sub_const p
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc hσ0.symm
  have h2 : HasDerivAt (f ∘ γ) (fderiv ℝ f p (deriv γ 0)) 0 := by
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ.hasDerivAt hγ0.symm
  have h3 : HasDerivAt (f ∘ δ) (fderiv ℝ f p (deriv δ 0)) 0 := by
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hδ.hasDerivAt hδ0.symm
  unfold X
  rw [h1.deriv, h2.deriv, h3.deriv, map_add]

/-- Closure under `⊙`: the curve `t ↦ γ(λt)`. -/
theorem X_smul (γ : ℝ → E) (hγ : DifferentiableAt ℝ γ 0) (lam : ℝ)
    (f : E → ℝ) (hf : DifferentiableAt ℝ f (γ 0)) :
    X (fun t => γ (lam * t)) f = lam * X γ f := by
  have hl : HasDerivAt (fun t : ℝ => lam * t) lam 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul lam
  have hγ' : HasDerivAt γ (deriv γ 0) (lam * 0) := by rw [mul_zero]; exact hγ.hasDerivAt
  have h1 : HasDerivAt (fun t => γ (lam * t)) (lam • deriv γ 0) 0 := hγ'.scomp (0 : ℝ) hl
  have h2 : HasDerivAt (f ∘ fun t => γ (lam * t)) (fderiv ℝ f (γ 0) (lam • deriv γ 0)) 0 := by
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [mul_zero])
  have h3 : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ 0) (deriv γ 0)) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ.hasDerivAt
  unfold X
  rw [h2.deriv, h3.deriv, map_smul, smul_eq_mul]

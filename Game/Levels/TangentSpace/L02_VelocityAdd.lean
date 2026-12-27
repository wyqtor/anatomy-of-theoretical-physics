import Game.Metadata

World "TangentSpace"
Level 2
Title "Adding velocities"

Introduction "Proposition (Lecture 9): $X_{\\gamma,p} \\oplus X_{\\delta,p} = X_{\\sigma,p}$ for
$\\sigma(t) = \\gamma(t) + \\delta(t) - p$. Here in a chart-free setting $M = E$."

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- $X_{\sigma,p} = X_{\gamma,p} \oplus X_{\delta,p}$ on every differentiable $f$. -/
Statement velocity_add (p : E) (γ δ : ℝ → E) (hγ0 : γ 0 = p) (hδ0 : δ 0 = p)
    (hγ : DifferentiableAt ℝ γ 0) (hδ : DifferentiableAt ℝ δ 0)
    (f : E → ℝ) (hf : DifferentiableAt ℝ f p) :
    velocity (fun t => γ t + δ t - p) f = velocity γ f + velocity δ f := by
  Hint (strict := true) "Plan: compute each of the three derivatives with the chain rule, then compare.
  First, what is the velocity of `σ` itself at `0`?"
  Branch
    unfold velocity
    Hint (strict := true) "These are derivatives of compositions. You still need the chain rule. Undo `unfold` for a shorter display and first find the derivative of the sum curve before composing with `{f}`."
  Branch
    exfalso
    Hint (strict := true) "Two constant curves satisfy the hypotheses. Undo `exfalso`. Which derivative rule handles the constant shift by the common base point?"
  have hc : HasDerivAt (fun t => γ t + δ t - p) (deriv γ 0 + deriv δ 0) 0 :=
    (hγ.hasDerivAt.add hδ.hasDerivAt).sub_const p
  Hint (strict := true) "Chain rule for `f ∘ σ`. It needs `σ(0) = p`, which is the `y = f x` argument of the chain rule."
  have h1 : HasDerivAt (f ∘ fun t => γ t + δ t - p) (fderiv ℝ f p (deriv γ 0 + deriv δ 0)) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by rw [hγ0, hδ0, add_sub_cancel_right])
  have h2 : HasDerivAt (f ∘ γ) (fderiv ℝ f p (deriv γ 0)) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ.hasDerivAt hγ0.symm
  have h3 : HasDerivAt (f ∘ δ) (fderiv ℝ f p (deriv δ 0)) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hδ.hasDerivAt hδ0.symm
  Hint "Now unfold `velocity` and rewrite all three derivatives. What property of the derivative `Df(p)` finishes it?"
  unfold velocity
  rw [h1.deriv, h2.deriv, h3.deriv, map_add]

NewTheorem HasDerivAt.deriv HasDerivAt.add HasDerivAt.sub_const HasFDerivAt.comp_hasDerivAt_of_eq
  DifferentiableAt.hasFDerivAt DifferentiableAt.hasDerivAt add_sub_cancel_right
NewDefinition velocity deriv fderiv HasDerivAt

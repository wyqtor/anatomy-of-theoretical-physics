import Game.Metadata

World "Numbers"
Level 12
Title "Fractions: transitivity"

Introduction "A rational number is a class of pairs `(p, q)` of integers with `q ≠ 0`, where `(p, q) ~ (r, s)` if `p * s = q * r`. Reflexivity and symmetry are quick. Transitivity is where `≠ 0` is needed, so do
that."

/-- If $(p,q) \sim (r,s)$ and $(r,s) \sim (t,u)$ with $s \neq 0$, then $(p,q) \sim (t,u)$. -/
Statement rat_trans {p q r s t u : ℤ} (hs : s ≠ 0) (h : p * s = q * r) (k : r * u = s * t) :
    p * u = q * t := by
  Hint "You cannot divide by `{s}`, but you can cancel it: `apply mul_left_cancel₀ {hs}` asks you to prove the equation multiplied by `{s}`."
  Branch
    exfalso
    Hint (strict := true) "All six entries could be one. Retry `exfalso`. Which nonzero factor can you introduce on both sides to bring the two given equations into play?"
  apply mul_left_cancel₀ hs
  Hint "Now combine the hypotheses. `linear_combination a * {h} + b * {k}` checks that the goal is `a` times the first equation plus `b` times the second. Which factors `a`, `b`?"
  Hint (hidden := true) "Multiply `{h}` by `{u}` and `{k}` by `{q}`."
  linear_combination u * h + q * k

Conclusion "Without `s ≠ 0`, the pair `(0, 0)` would be related to everything, and the whole of `ℚ` would collapse into one class."

NewTactic linear_combination
NewTheorem mul_left_cancel₀

import Game.Metadata

World "Numbers"
Level 14
Title "Multiplying fractions"

/-- If $(p,q) \sim (p',q')$ and $(r,s) \sim (r',s')$, then $(pr, qs) \sim (p'r', q's')$. -/
Statement rat_mul_well_defined {p q r s p' q' r' s' : ℤ} (h : p * q' = q * p') (k : r * s' = s * r') :
    (p * r) * (q' * s') = (q * s) * (p' * r') := by
  Hint "Exchange one fraction at a time: from `p r` to `p' r`, and from there to `p' r'`."
  Hint (hidden := true) "The factor of `{h}` is `{r} * {s'}`. What is left over needs the factor `{q} * {p'}`."
  linear_combination (r * s') * h + (q * p') * k

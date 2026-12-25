import Game.Metadata

World "Numbers"
Level 13
Title "Adding fractions"

Introduction "`[(p, q)] + [(r, s)] := [(p s + r q, q s)]`. The notes: *it is again necessary (but easy) to check that this is well-defined.*"

/-- If $(p,q) \sim (p',q')$ and $(r,s) \sim (r',s')$, then $(ps + rq, qs) \sim (p's' + r'q', q's')$. -/
Statement rat_add_well_defined {p q r s p' q' r' s' : ℤ} (h : p * q' = q * p') (k : r * s' = s * r') :
    (p * s + r * q) * (q' * s') = (q * s) * (p' * s' + r' * q') := by
  Hint "Multiply out in your head. The terms with `{p}` need a multiple of `{h}`, the terms with `{r}` a multiple of `{k}`."
  Hint (hidden := true) "The factors are `{s} * {s'}` and `{q} * {q'}`."
  linear_combination (s * s') * h + (q * q') * k

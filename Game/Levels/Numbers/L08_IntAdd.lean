import Game.Metadata

World "Numbers"
Level 8
Title "Adding integers"

Introduction "`[(m, n)] + [(p, q)] := [(m + p, n + q)]`. The notes: *Since we used representatives, we would need to check that this is well-defined. It is an easy exercise.*"

open Schuller

/-- If $(m,n) \sim (m',n')$ and $(p,q) \sim (p',q')$, then $(m+p, n+q) \sim (m'+p', n'+q')$. -/
Statement int_add_well_defined {m n m' n' p q p' q' : ℕ} (h : SameDiff (m, n) (m', n'))
    (k : SameDiff (p, q) (p', q')) : SameDiff (m + p, n + q) (m' + p', n' + q') := by
  Hint "`simp only [SameDiff] at *` writes out what the three relations say."
  simp only [SameDiff] at *
  omega

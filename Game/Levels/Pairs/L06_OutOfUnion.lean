import Game.Metadata
import Game.Levels.Pairs.L05_IntoUnion

World "Pairs"
Level 6
Title "Out of a union"

Introduction "The other direction. If `z` lies in the union, it lies in some member of `r`. Take that member out:

```
-- hz : z ∈ u
obtain ⟨y, hy, hzy⟩ := (hu z).1 hz
-- hy : y ∈ r, hzy : z ∈ y
```

**Your turn.** If every member of `r` is a subset of `c`, then so is the union."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If every $y \in r$ is a subset of $c$, then $\bigcup r \subseteq c$. -/
Statement (r u c : V) (hu : ∀ z : V, z ∈ u ↔ ∃ y : V, y ∈ r ∧ z ∈ y) (hc : ∀ y : V, y ∈ r → y ⊆ c) :
    u ⊆ c := by
  Hint (hidden := true) "`intro z hz`"
  Branch
    intro z
    Hint (hidden := true) "`intro hz`"
    intro hz
  intro z hz
  Hint (hidden := true) "`obtain ⟨y, hy, hzy⟩ := ({hu} {z}).1 {hz}`"
  obtain ⟨y, hy, hzy⟩ := (hu z).1 hz
  Hint "`{hc} {y} {hy}` says `{y} ⊆ {c}`."
  Hint (hidden := true) "`exact {hc} {y} {hy} {z} {hzy}`"
  Branch
    apply hc y hy
    Hint (hidden := true) "`exact {hzy}`"
    exact hzy
  exact hc y hy z hzy

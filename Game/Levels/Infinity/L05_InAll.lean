import Game.Metadata
import Game.Levels.Infinity.L04_CommonPart

World "Infinity"
Level 5
Title "What all inductive sets have in common"

Introduction "Now take *all* inductive sets at once, not just two. The rule `hN` says: `z` lies in `N` if it lies in `I` **and** in every inductive set `J`.

**Worked example.** What such a rule gives you:

```
-- hx : x ∈ I ∧ ∀ J, IsInductive J → x ∈ J
-- hK : IsInductive K
have h := hx.2 K hK
-- h : x ∈ K
```

**Your turn.** If `y` lies in `N`, so does its successor `{y}`. In each inductive set you take one step, as in the last level."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- Let $N$ consist of what lies in every inductive set. If $y \in N$, then $\{y\} \in N$. -/
Statement (I N y : V) (hI : IsInductive I)
    (hN : ∀ z : V, z ∈ N ↔ z ∈ I ∧ ∀ J : V, IsInductive J → z ∈ J) (hy : y ∈ N) : Single y ∈ N := by
  Hint "Replace both memberships by the rule."
  Hint (hidden := true) "`rw [{hN}] at {hy}`, then `rw [{hN}]`"
  Branch
    rw [hN]
    Hint (hidden := true) "`rw [{hN}] at {hy}`"
    rw [hN] at hy
  rw [hN] at hy
  Hint (hidden := true) "`rw [{hN}]`"
  rw [hN]
  Hint "Two parts. The one about `{I}` is a step in `{I}`."
  Hint (hidden := true) "`refine ⟨{hI}.2 {y} {hy}.1, ?_⟩`"
  Branch
    obtain ⟨hyI, hyJ⟩ := hy
    Hint (hidden := true) "`refine ⟨{hI}.2 {y} {hyI}, ?_⟩`"
    refine ⟨hI.2 y hyI, ?_⟩
    Hint (hidden := true) "`intro J hJ`"
    intro J hJ
    Hint (hidden := true) "`exact {hJ}.2 {y} ({hyJ} {J} {hJ})`"
    exact hJ.2 y (hyJ J hJ)
  Branch
    constructor
    · Hint (hidden := true) "`exact {hI}.2 {y} {hy}.1`"
      exact hI.2 y hy.1
    intro J hJ
    exact hJ.2 y (hy.2 J hJ)
  refine ⟨hI.2 y hy.1, ?_⟩
  Hint (hidden := true) "`intro J hJ`"
  Branch
    intro J
    Hint (hidden := true) "`intro hJ`"
    intro hJ
  intro J hJ
  Hint "`{hy}.2 {J} {hJ}` says `{y} ∈ {J}`. Now take a step in `{J}`."
  Hint (hidden := true) "`exact {hJ}.2 {y} ({hy}.2 {J} {hJ})`"
  Branch
    apply hJ.2
    Hint (hidden := true) "`exact {hy}.2 {J} {hJ}`"
    exact hy.2 J hJ
  exact hJ.2 y (hy.2 J hJ)

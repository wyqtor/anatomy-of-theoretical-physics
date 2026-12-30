import Game.Metadata
import Game.Levels.Pairs.L06_OutOfUnion

World "Pairs"
Level 7
Title "Which member was it?"

Introduction "`p` is the pair of `a` and `b`, and `u` is the union of `p`. If `z` lies in `u`, it lies in some member of `p`. Which one? The rule of the pair leaves two possibilities.

**Worked example.**

```
-- hr : r ∈ p,  hx : x ∈ r
rcases (hp r).1 hr with h | h
-- first case, h : r = a
rw [h] at hx
-- hx : x ∈ a
```

**Your turn.** Take the member out as in the last level, then ask which one it is."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $z \in \bigcup \{a, b\}$, then $z \in a$ or $z \in b$. -/
Statement (a b p u z : V) (hp : ∀ y : V, y ∈ p ↔ y = a ∨ y = b)
    (hu : ∀ z : V, z ∈ u ↔ ∃ y : V, y ∈ p ∧ z ∈ y) (hz : z ∈ u) : z ∈ a ∨ z ∈ b := by
  Hint (hidden := true) "`obtain ⟨y, hy, hzy⟩ := ({hu} {z}).1 {hz}`"
  Branch
    left
    Hint (strict := true) "Too early. `{z}` could come from `{b}`. Press *Retry* and take the member out first."
  Branch
    right
    Hint (strict := true) "Too early. `{z}` could come from `{a}`. Press *Retry* and take the member out first."
  Branch
    rw [hu z] at hz
    Hint (hidden := true) "`obtain ⟨y, hy, hzy⟩ := {hz}`"
    obtain ⟨y, hy, hzy⟩ := hz
  obtain ⟨y, hy, hzy⟩ := (hu z).1 hz
  Hint (strict := true) "Which sets can `{y}` be?"
  Hint (strict := true) (hidden := true) "`rcases ({hp} {y}).1 {hy} with h | h`"
  rcases (hp y).1 hy with h | h
  · Hint "`{y}` is `{a}`. Say so in `{hzy}`."
    Hint (hidden := true) "`rw [{h}] at {hzy}`"
    rw [h] at hzy
    Hint (hidden := true) "`exact Or.inl {hzy}`"
    Branch
      left
      Hint (hidden := true) "`exact {hzy}`"
      exact hzy
    exact Or.inl hzy
  · Hint (hidden := true) "`rw [{h}] at {hzy}`"
    rw [h] at hzy
    Hint (hidden := true) "`exact Or.inr {hzy}`"
    Branch
      right
      Hint (hidden := true) "`exact {hzy}`"
      exact hzy
    exact Or.inr hzy

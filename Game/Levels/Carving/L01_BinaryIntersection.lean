import Game.Metadata
import Game.Levels.Comprehension

World "Carving"
Level 1
Title "The common part of two sets"

Introduction "`comprehension P m` says that there is a set `s` with `z ∈ s ↔ z ∈ m ∧ P z`. You choose the set `m` to carve from and the property `P`.

**Worked example.** The elements of `m` that are equal to `a` or `b`:

```
-- ⊢ ∃ s, ∀ z, z ∈ s ↔ z ∈ m ∧ (z = a ∨ z = b)
exact comprehension (fun z => z = a ∨ z = b) m
```

**Your turn.** The elements that `a` and `b` have in common."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $a \cap b$ is a set. -/
Statement (a b : V) : ∃ i : V, ∀ z : V, z ∈ i ↔ z ∈ a ∧ z ∈ b := by
  Hint "Carve from `{a}`. Which property do you ask for?"
  Hint (hidden := true) "`exact comprehension (fun z => z ∈ {b}) {a}`"
  Branch
    obtain ⟨i, hi⟩ := comprehension (fun z => z ∈ b) a
    Hint (hidden := true) "`exact ⟨{i}, {hi}⟩`"
    exact ⟨i, hi⟩
  exact comprehension (fun z => z ∈ b) a

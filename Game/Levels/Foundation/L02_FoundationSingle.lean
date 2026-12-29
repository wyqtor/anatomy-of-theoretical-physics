import Game.Metadata
import Game.Levels.Foundation.L01_NothingInCommon

World "Foundation"
Level 2
Title "Force foundation's hand"

Introduction "Foundation doesn't tell you *which* element `y` it picks:

```
obtain ⟨y, hy, hdisj⟩ := foundation' s h
-- hy : y ∈ s
-- hdisj : ¬ ∃ z, z ∈ y ∧ z ∈ s
```

Here `h` is the proof that `s` isn't empty: an element and why it is in there.

So feed it a set with a **single** element. Then there is no choice. In this level `s` is `Single x`, and `h` is `⟨x, mem_Single.2 rfl⟩`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $x$ and $\{x\}$ have no common element. -/
Statement foundation_single (x : V) : ¬ ∃ z : V, z ∈ x ∧ z ∈ Single x := by
  Hint (strict := true) (hidden := true) "`obtain ⟨y, hy, hdisj⟩ := foundation' (Single {x}) ⟨{x}, mem_Single.2 rfl⟩`"
  Branch
    intro h
    Hint (strict := true) "Before you assume a common element, ask foundation. `obtain ⟨y, hy, hdisj⟩ := foundation' (Single {x}) ⟨{x}, mem_Single.2 rfl⟩`"
    obtain ⟨y, hy, hdisj⟩ := foundation' (Single x) ⟨x, mem_Single.2 rfl⟩
    Hint (hidden := true) "`rw [mem_Single] at {hy}`"
    rw [mem_Single] at hy
    Hint (hidden := true) "`rw [{hy}] at {hdisj}`"
    rw [hy] at hdisj
    Hint (hidden := true) "`exact {hdisj} {h}`"
    exact hdisj h
  obtain ⟨y, hy, hdisj⟩ := foundation' (Single x) ⟨x, mem_Single.2 rfl⟩
  Hint "Which element is `{y}`?"
  Hint (hidden := true) "`rw [mem_Single] at {hy}`"
  Branch
    have e := mem_Single.1 hy
    Hint (hidden := true) "`rw [{e}] at {hdisj}`"
    rw [e] at hdisj
    Hint (hidden := true) "`exact {hdisj}`"
    exact hdisj
  rw [mem_Single] at hy
  Hint "Write `{x}` instead of `{y}` in `{hdisj}`."
  Hint (hidden := true) "`rw [{hy}] at {hdisj}`"
  rw [hy] at hdisj
  Hint (hidden := true) "`exact {hdisj}`"
  exact hdisj

NewTheorem SchullerZF.foundation'

import Game.Metadata
import Game.Levels.Foundation.L03_NoSelfMember

World "Foundation"
Level 4
Title "Two possible picks"

Introduction "Next, feed foundation the pair `{a, b}`. Now it has a choice, and you don't know what it picks. But there are only two possibilities:

- it picks `a`, and then `a` has nothing in common with `{a, b}`,
- or it picks `b`, and then `b` has nothing in common with `{a, b}`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $a$ or $b$ has no element in common with $\{a, b\}$. -/
Statement foundation_pair (a b : V) :
    (¬ ∃ z : V, z ∈ a ∧ z ∈ Pair a b) ∨ (¬ ∃ z : V, z ∈ b ∧ z ∈ Pair a b) := by
  Hint "The set is `Pair {a} {b}`. It isn't empty, because `{a}` is in it."
  Hint (strict := true) (hidden := true) "`obtain ⟨y, hy, hdisj⟩ := foundation' (Pair {a} {b}) ⟨{a}, mem_Pair.2 (Or.inl rfl)⟩`"
  Branch
    left
    Hint (strict := true) "You don't know yet what foundation picks. Press *Retry* and ask it first."
  Branch
    right
    Hint (strict := true) "You don't know yet what foundation picks. Press *Retry* and ask it first."
  obtain ⟨y, hy, hdisj⟩ := foundation' (Pair a b) ⟨a, mem_Pair.2 (Or.inl rfl)⟩
  Hint "What did it pick?"
  Hint (strict := true) (hidden := true) "`rcases mem_Pair.1 {hy} with e | e`"
  rcases mem_Pair.1 hy with e | e
  · Hint (hidden := true) "`rw [{e}] at {hdisj}`"
    rw [e] at hdisj
    Hint (hidden := true) "`exact Or.inl {hdisj}`"
    exact Or.inl hdisj
  · Hint (hidden := true) "`rw [{e}] at {hdisj}`"
    rw [e] at hdisj
    Hint (hidden := true) "`exact Or.inr {hdisj}`"
    exact Or.inr hdisj

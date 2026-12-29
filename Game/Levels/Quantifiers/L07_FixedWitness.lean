import Game.Metadata

World "Quantifiers"
Level 7
Title "Commit before the input"

Introduction "In the echo game you could copy my move. Now I will give you a real number. Before you see it, pick a single number to add that always leaves my number unchanged.

`simp` simplifies expressions using standard identities. Make the mathematical choice yourself, then let Lean check the arithmetic."

/-- $\exists y \in \mathbb{R},\ \forall x \in \mathbb{R},\ x + y = x$. -/
Statement logic_fixed_addend : ∃ y : ℝ, ∀ x : ℝ, x + y = x := by
  Hint "There is no `x` in scope yet. Your witness must stand on its own."
  Hint (hidden := true) "`refine ⟨0, ?_⟩`"
  Branch
    refine ⟨1, ?_⟩
    Hint "Try zero as the future input. Would adding one leave it unchanged? Retry your witness."
  refine ⟨0, ?_⟩
  Hint (hidden := true) "`intro x`"
  intro x
  Hint (hidden := true) "`simp`"
  simp

Conclusion "Zero works for every input. An existential quantifier before a universal one is a strong demand, but it can be true."

NewTactic simp

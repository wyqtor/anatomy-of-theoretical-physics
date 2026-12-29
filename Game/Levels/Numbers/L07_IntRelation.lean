import Game.Metadata

World "Numbers"
Level 7
Title "Differences without subtraction"

Introduction "An integer will be a class of pairs, where `(m, n)` stands for `m - n`. But we cannot subtract yet. When do `(m, n)` and `(p, q)` have the same difference? If `m + q = p + n`. That is
`SameDiff`.

From here on, `ℕ` is Lean's own type of natural numbers. For a pair `a`, the parts are `a.1` and `a.2`."

open Schuller

/-- $(m,n) \sim (p,q) :\Leftrightarrow m + q = p + n$ is an equivalence relation on $\mathbb N \times \mathbb N$. -/
Statement same_diff_equiv : Equivalence SameDiff := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rfl
  · intro a b h
    exact h.symm
  · Hint "Transitivity: add the two equations and cancel what appears on both sides."
    intro a b c h1 h2
    Hint (hidden := true) "First replace the name by what it stands for: `unfold SameDiff at *`. Then `omega`."
    unfold SameDiff at *
    Hint "`omega` does linear arithmetic with whole numbers, cancelling included."
    omega

NewTactic unfold
NewDefinition Schuller.SameDiff

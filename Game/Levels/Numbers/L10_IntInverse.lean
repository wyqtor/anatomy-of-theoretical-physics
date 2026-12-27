import Game.Metadata

World "Numbers"
Level 10
Title "Now there are inverses"

Introduction "What `ℕ` could not do. Which integer is the inverse of `[(m, n)]`?"

open Schuller

/-- Every integer $[(m, n)]$ has an additive inverse. -/
Statement int_inverse (m n : ℕ) : ∃ p q : ℕ, ZZ.mk m n + ZZ.mk p q = ZZ.mk 0 0 := by
  Hint "Think of `[(m, n)]` as `m - n`."
  Branch
    refine ⟨m, n, ?_⟩
    Hint (strict := true) "Repeating the pair doubles the difference. Try the pair `(1, 0)` on paper. Retry `refine` with a pair representing the opposite difference."
  refine ⟨n, m, ?_⟩
  rw [ZZ.mk_add_mk, ZZ.mk_eq_mk]
  omega

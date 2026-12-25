import Game.Metadata

World "Numbers"
Level 9
Title "2 + (−3) = −1"

Introduction "`ZZ` is the quotient of `ℕ × ℕ` by `SameDiff`, and `ZZ.mk m n` is the class `[(m, n)]`. So `ZZ.mk 2 0` is `2`, and `ZZ.mk 0 3` is `-3`.

Two rules: `ZZ.mk_add_mk` adds classes, and `ZZ.mk_eq_mk` says when two classes are equal."

open Schuller

/-- $2 +_{\mathbb Z} (-3) = -1$. -/
Statement hallelujah : ZZ.mk 2 0 + ZZ.mk 0 3 = ZZ.mk 0 1 := by
  rw [ZZ.mk_add_mk, ZZ.mk_eq_mk]

Conclusion "Hallelujah! (The notes agree.)"

NewTheorem Schuller.ZZ.mk_add_mk Schuller.ZZ.mk_eq_mk
NewDefinition Schuller.ZZ Schuller.ZZ.mk

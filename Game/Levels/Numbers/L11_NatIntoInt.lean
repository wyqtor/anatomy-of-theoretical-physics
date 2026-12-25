import Game.Metadata

World "Numbers"
Level 11
Title "ℕ inside ℤ"

Introduction "According to our definition, `ℕ ⊆ ℤ` is nonsense: the elements of `ℤ` are classes of pairs. What is true is that `ι : n ↦ [(n, 0)]` puts a faithful copy of `ℕ` into `ℤ`."

open Schuller

/-- The map $\iota(n) = [(n, 0)]$ is injective and respects addition. -/
Statement nat_into_int : (∀ m n : ℕ, ZZ.mk m 0 = ZZ.mk n 0 → m = n) ∧
    ∀ m n : ℕ, ZZ.mk m 0 + ZZ.mk n 0 = ZZ.mk (m + n) 0 := by
  constructor
  · intro m n h
    rw [ZZ.mk_eq_mk] at h
    omega
  · intro m n
    rw [ZZ.mk_add_mk]

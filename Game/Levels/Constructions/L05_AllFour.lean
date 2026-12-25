import Game.Metadata

World "Constructions"
Level 5
Title "All four are subsets"

Introduction "And the other direction: each of the four sets really is a subset of `{a, b}`. With the last level, `P({a, b})` has exactly these four elements."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\emptyset$, $\{a\}$, $\{b\}$ and $\{a, b\}$ are subsets of $\{a, b\}$. -/
Statement all_four (a b c : V) (h : c = ∅ ∨ c = Single a ∨ c = Single b ∨ c = Pair a b) : c ⊆ Pair a b := by
  Hint "Four cases, and in each the set `{c}` is known: `rcases {h} with rfl | rfl | rfl | rfl`."
  rcases h with rfl | rfl | rfl | rfl
  · intro z hz
    exact absurd hz (not_mem_empty z)
  · intro z hz
    exact mem_Pair.2 (Or.inl (mem_Single.1 hz))
  · intro z hz
    exact mem_Pair.2 (Or.inr (mem_Single.1 hz))
  · intro z hz
    exact hz

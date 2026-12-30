import Game.Metadata
import Game.Levels.PowerSets.L03_SingleInPower

World "PowerSets"
Level 4
Title "Four candidates"

Introduction "The example from the notes: `P({a, b}) = {∅, {a}, {b}, {a, b}}`. In this level: each of the four really is a subset of `{a, b}`. (If `a = b`, some of them are the same set under two names. That does no harm.)

`rcases h with rfl | rfl | rfl | rfl` makes four cases, and in each of them writes the known set in place of `c`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\emptyset$, $\{a\}$, $\{b\}$ and $\{a, b\}$ are subsets of $\{a, b\}$. -/
Statement all_four (a b c : V) (h : c = ∅ ∨ c = Single a ∨ c = Single b ∨ c = Pair a b) : c ⊆ Pair a b := by
  Hint (hidden := true) "`rcases {h} with rfl | rfl | rfl | rfl`"
  rcases h with rfl | rfl | rfl | rfl
  · Hint (hidden := true) "`intro z hz`"
    Branch
      intro z
      Hint (hidden := true) "`intro hz`"
      intro hz
    intro z hz
    Hint (hidden := true) "`exact absurd {hz} (not_mem_empty {z})`"
    exact absurd hz (not_mem_empty z)
  · Hint (hidden := true) "`intro z hz`"
    Branch
      intro z
      Hint (hidden := true) "`intro hz`"
      intro hz
    intro z hz
    Hint "`mem_Single.1 {hz}` says what `{z}` is. That is one side of the *or* that you need."
    Hint (hidden := true) "`exact mem_Pair.2 (Or.inl (mem_Single.1 {hz}))`"
    exact mem_Pair.2 (Or.inl (mem_Single.1 hz))
  · Hint (hidden := true) "`intro z hz`"
    Branch
      intro z
      Hint (hidden := true) "`intro hz`"
      intro hz
    intro z hz
    Hint (hidden := true) "`exact mem_Pair.2 (Or.inr (mem_Single.1 {hz}))`"
    exact mem_Pair.2 (Or.inr (mem_Single.1 hz))
  · Hint (hidden := true) "`intro z hz`"
    Branch
      intro z
      Hint (hidden := true) "`intro hz`"
      intro hz
    intro z hz
    Hint (hidden := true) "`exact {hz}`"
    exact hz

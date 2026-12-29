import Game.Metadata
import Game.Levels.Foundation

World "Products"
Level 1
Title "A pair in the power set"

Introduction "Suppose `a` and `b` are elements of `U`. Then `{a, b}` is a *subset* of `U`, so it is an *element* of the power set."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $a, b \in U$, then $\{a, b\} \in \mathcal P(U)$. -/
Statement pair_mem_power {a b U : V} (ha : a ∈ U) (hb : b ∈ U) : Pair a b ∈ Power U := by
  Hint (hidden := true) "`rw [mem_Power]`"
  rw [mem_Power]
  Hint (hidden := true) "`intro z hz`"
  Branch
    intro z
    Hint (hidden := true) "`intro hz`"
    intro hz
  intro z hz
  Hint (strict := true) (hidden := true) "`rcases mem_Pair.1 {hz} with e | e`"
  rcases mem_Pair.1 hz with e | e
  · Hint (hidden := true) "`rw [{e}]`, then `exact {ha}`"
    rw [e]
    Hint (hidden := true) "`exact {ha}`"
    exact ha
  · Hint (hidden := true) "`rw [{e}]`, then `exact {hb}`"
    rw [e]
    Hint (hidden := true) "`exact {hb}`"
    exact hb

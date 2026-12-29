import Game.Metadata
import Game.Levels.PowerSets.L05_OnlyOne

World "PowerSets"
Level 6
Title "Recognise a pair"

Introduction "If `c` is a subset of `{a, b}` and contains both, it is the whole pair.

One inclusion you have already. With `eq_of_subsets h ?_` only the other one is left."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $c \subseteq \{a, b\}$ contains $a$ and $b$, then $c = \{a, b\}$. -/
Statement eq_pair {a b c : V} (h : c ⊆ Pair a b) (ha : a ∈ c) (hb : b ∈ c) : c = Pair a b := by
  Hint (hidden := true) "`refine eq_of_subsets {h} ?_`"
  Branch
    apply ext'
    Hint (hidden := true) "`intro z`"
    intro z
    Hint (hidden := true) "`refine ⟨{h} {z}, ?_⟩`"
    refine ⟨h z, ?_⟩
  refine eq_of_subsets h ?_
  Hint (hidden := true) "`intro z hz`"
  Branch
    intro z
    Hint (hidden := true) "`intro hz`"
    intro hz
  intro z hz
  Hint "What can `{z}` be?"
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

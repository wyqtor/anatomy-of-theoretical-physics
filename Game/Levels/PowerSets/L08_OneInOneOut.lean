import Game.Metadata
import Game.Levels.PowerSets.L07_PowerOfSingle

World "PowerSets"
Level 8
Title "One in, one out"

Introduction "Now `c` is a subset of `{a, b}`, and you have asked both questions already: `a` is in, `b` is not. Then `c` is `{a}`.

Every `z ∈ c` is `a` or `b`. One of the two cases can't happen: write `b` in place of `z`, and you have a contradiction to `hb`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $c \subseteq \{a, b\}$ contains $a$ but not $b$, then $c = \{a\}$. -/
Statement eq_single_left {a b c : V} (h : c ⊆ Pair a b) (ha : a ∈ c) (hb : b ∉ c) : c = Single a := by
  Hint "Recognise the singleton, as in the last level."
  Hint (hidden := true) "`refine eq_single {ha} ?_`"
  refine eq_single ha ?_
  Hint (hidden := true) "`intro z hz`"
  Branch
    intro z
    Hint (hidden := true) "`intro hz`"
    intro hz
  intro z hz
  Hint (strict := true) "`{h} {z} {hz}` says `{z} ∈ Pair {a} {b}`. What can `{z}` be?"
  Hint (strict := true) (hidden := true) "`rcases mem_Pair.1 ({h} {z} {hz}) with e | e`"
  rcases mem_Pair.1 (h z hz) with e | e
  · Hint (hidden := true) "`exact {e}`"
    exact e
  · Hint "This is the case that can't happen. `{z}` is `{b}`, so say so in `{hz}`."
    Hint (hidden := true) "`rw [{e}] at {hz}`"
    rw [e] at hz
    Hint (hidden := true) "`exact absurd {hz} {hb}`"
    Branch
      exfalso
      Hint (hidden := true) "`exact {hb} {hz}`"
      exact hb hz
    exact absurd hz hb

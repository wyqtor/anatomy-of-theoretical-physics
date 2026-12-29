import Game.Metadata
import Game.Levels.Products.L01_PairInPower

World "Products"
Level 2
Title "Where ordered pairs live"

Introduction "The ordered pair is `(a, b) = {a, {a, b}}`. If `a, b ∈ U`, then

- its element `a` lies in `U`,
- its element `{a, b}` lies in `P(U)`, by the last level.

So `(a, b)` is a subset of `U ∪ P(U)`, which in this game is `BigUnion (Pair U (Power U))`. The rule of `BigUnion` asks for the set in the middle:

`mem_BigUnion : z ∈ BigUnion r ↔ ∃ y, y ∈ r ∧ z ∈ y`"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $a, b \in U$, then $(a, b) \subseteq U \cup \mathcal P(U)$. -/
Statement opair_subset {a b U : V} (ha : a ∈ U) (hb : b ∈ U) :
    OPair a b ⊆ BigUnion (Pair U (Power U)) := by
  Hint (hidden := true) "`intro c hc`"
  Branch
    intro c
    Hint (hidden := true) "`intro hc`"
    intro hc
  intro c hc
  Hint (hidden := true) "`rw [mem_BigUnion]`"
  rw [mem_BigUnion]
  Hint "Which element of the ordered pair is `{c}`?"
  Hint (strict := true) (hidden := true) "`rcases mem_OPair.1 {hc} with e | e`"
  rcases mem_OPair.1 hc with e | e
  · Hint (hidden := true) "`rw [{e}]`"
    rw [e]
    Hint "It is `{a}`, so the set in the middle is `{U}`."
    Hint (hidden := true) "`exact ⟨{U}, mem_Pair.2 (Or.inl rfl), {ha}⟩`"
    exact ⟨U, mem_Pair.2 (Or.inl rfl), ha⟩
  · Hint (hidden := true) "`rw [{e}]`"
    rw [e]
    Hint "It is `\{{a}, {b}}`, so the set in the middle is `Power {U}`."
    Hint (hidden := true) "`exact ⟨Power {U}, mem_Pair.2 (Or.inr rfl), pair_mem_power {ha} {hb}⟩`"
    exact ⟨Power U, mem_Pair.2 (Or.inr rfl), pair_mem_power ha hb⟩

NewTheorem SchullerZF.mem_BigUnion
NewDefinition SchullerZF.BigUnion

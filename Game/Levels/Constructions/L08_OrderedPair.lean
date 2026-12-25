import Game.Metadata
import Game.Levels.Constructions.L05_NoSelfMember
import Game.Levels.Constructions.L06_NoTwoCycle
import Game.Levels.Constructions.L07_PairCancel

World "Constructions"
Level 8
Title "Ordered pairs"

Introduction "The notes propose `(x, y) := {x, {x, y}}` as *one candidate* for an ordered pair, and leave open whether it works. It has to satisfy
`(x, y) = (a, b) ⇔ x = a ∧ y = b`.

One direction is clear. In the other, think of the bad scenario: what if `x` is not matched with `a`, but with the set `{a, b}`?"

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- With $(x, y) := \{x, \{x, y\}\}$: if $(x, y) = (a, b)$, then $x = a$ and $y = b$. -/
Statement ordered_pair {x y a b : V} (h : OPair x y = OPair a b) : x = a ∧ y = b := by
  Hint "`(x, y)` has the two elements `{x}` and `Pair {x} {y}`. Record that both of them lie in `OPair {a} {b}`."
  have hx : x ∈ OPair x y := mem_OPair.2 (Or.inl rfl)
  have hp : Pair x y ∈ OPair x y := mem_OPair.2 (Or.inr rfl)
  rw [h] at hx hp
  Hint "What can `{x}` be?"
  rcases mem_OPair.1 hx with hxa | hxp
  · Hint "The good case. Now the same question for `Pair {x} {y}`."
    rcases mem_OPair.1 hp with hpa | hpp
    · Hint "`{x} = {a}` and `Pair {x} {y} = {a}`. Which set contains itself now?"
      exfalso
      have hm : x ∈ Pair x y := mem_Pair.2 (Or.inl rfl)
      rw [hpa, ← hxa] at hm
      exact no_self_member x hm
    · rw [hxa] at hpp
      exact ⟨hxa, pair_cancel hpp⟩
  · Hint "The bad scenario: `{x}` is the set `Pair {a} {b}`. Then `{a} ∈ {x}`. Where does that lead?"
    exfalso
    have ha : a ∈ Pair a b := mem_Pair.2 (Or.inl rfl)
    rw [← hxp] at ha
    have hm : x ∈ Pair x y := mem_Pair.2 (Or.inl rfl)
    rcases mem_OPair.1 hp with hpa | hpp
    · Hint "`{hm}` can be rewritten to `{x} ∈ {a}`. Look at the last but one level."
      rw [hpa] at hm
      exact no_two_cycle x a ⟨hm, ha⟩
    · rw [hpp, ← hxp] at hm
      exact no_self_member x hm

Conclusion "So the candidate works, but only thanks to the axiom of foundation. The more common choice `{{x}, {x, y}}` does without it."

NewTheorem SchullerZF.mem_OPair
NewDefinition SchullerZF.OPair

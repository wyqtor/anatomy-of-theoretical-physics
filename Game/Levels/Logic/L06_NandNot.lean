import Game.Metadata

World "Logic"
Level 6
Title "Negation from nand"

Introduction "`Nand p q` is Schuller's `p ↑ q`, defined as `¬ (p ∧ q)`. The notes claim that *every* logical operator can
be built from this one. Start with the smallest: feed it the same proposition twice."

open Schuller

/-- $\neg p \Leftrightarrow (p \uparrow p)$. -/
Statement nand_not (p : Prop) : ¬ p ↔ Nand p p := by
  Hint "`unfold Nand` replaces the operator by its definition."
  unfold Nand
  constructor
  · Hint "Assume `¬ {p}`, then assume `{p} ∧ {p}`. The parts of `h : {p} ∧ {p}` are `h.1` and `h.2`."
    intro hnp h
    Hint (hidden := true) "`{hnp}` waits for a proof of `{p}`: `exact {hnp} {h}.1`. The `.1` belongs to `{h}` alone, so this needs no parentheses."
    exact hnp h.1
  · intro h hp
    Hint "`{h}` waits for a proof of `{p} ∧ {p}`. Two proofs `a` and `b` are glued together as `⟨a, b⟩`."
    Hint (hidden := true) "`exact {h} ⟨{hp}, {hp}⟩`"
    exact h ⟨hp, hp⟩

NewTactic unfold
NewDefinition Schuller.Nand

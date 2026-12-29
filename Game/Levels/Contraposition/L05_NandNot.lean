import Game.Metadata

open Schuller

World "Contraposition"
Level 5
Title "One gate, two identical inputs"

Introduction "A NAND gate returns false precisely when both inputs are true. Schuller writes `p ↑ q`. In Lean, `Nand p q` is defined as `¬ (p ∧ q)`.

Wire the same signal to both inputs. Predict the output for each input value. Use `unfold Nand` to see the definition in the goal."

/-- $\neg p \Leftrightarrow (p \uparrow p)$. -/
Statement nand_not (p : Prop) : ¬ p ↔ Nand p p := by
  Hint (hidden := true) "`unfold Nand`"
  unfold Nand
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro hnp h`"
    intro hnp h
    Hint "How much of the pair does `{hnp}` actually need?"
    Hint (hidden := true) "`exact {hnp} {h}.1`"
    exact hnp h.1
  · Hint (hidden := true) "`intro h hp`"
    intro h hp
    Hint "Can a proof be used twice?"
    Hint (hidden := true) "`exact {h} ⟨{hp}, {hp}⟩`"
    exact h ⟨hp, hp⟩

Conclusion "A NAND gate with its inputs tied together is an inverter. Your theorem `nand_not` now lets you replace that whole circuit by a single negation."

NewTactic unfold
NewDefinition Schuller.Nand

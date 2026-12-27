import Game.Metadata
import Game.Levels.Logic.L14_NandNot

open Schuller

World "Logic"
Level 17
Title "Invert both inputs"

Introduction "Predict the output if you invert both inputs before sending them into a NAND gate. Replace the two inner gates by negations, keeping the outer one intact until the last moment.

A shortcut for familiar moves is `rintro`. For example, `rintro (ha | hb)` introduces an or and immediately splits it into cases."

/-- $p \vee q \Leftrightarrow (p \uparrow p) \uparrow (q \uparrow q)$. -/
Statement nand_or (p q : Prop) : (p ∨ q) ↔ Nand (Nand p p) (Nand q q) := by
  Hint "Use your inverter rule once for each input."
  Hint (hidden := true) "`rw [← nand_not {p}, ← nand_not {q}]`"
  Branch
    unfold Nand
    Hint (strict := true) "That also expanded both inner gates. You can still prove this by hand. For the shorter route, use Retry on `unfold Nand` and rewrite the two inverters while the gates are still visible."
    Hint (strict := true) (hidden := true) "`rw [← nand_not {p}, ← nand_not {q}]` before `unfold Nand`."
  rw [← nand_not p, ← nand_not q]
  Hint (hidden := true) "`unfold Nand`"
  unfold Nand
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "One of the inputs holds. The other assumption denies both. Split the or, then unpack the pair in each case."
    Hint (hidden := true) "`rintro (hp | hq) ⟨hnp, hnq⟩`"
    rintro (hp | hq) ⟨hnp, hnq⟩
    · Hint (hidden := true) "`exact {hnp} {hp}`"
      exact hnp hp
    · exact hnq hq
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint "You cannot commit to a side yet. Think of the unknown switch."
    Hint (hidden := true) "`by_cases hp : {p}`"
    by_cases hp : p
    · Hint (hidden := true) "`left` and then `exact {hp}`"
      left
      exact hp
    · Hint "The first input is false. What if the second were false too?"
      Hint (hidden := true) "`right` and then `by_contra hq`"
      right
      by_contra hq
      Hint (hidden := true) "`exact {h} ⟨{hp}, {hq}⟩`"
      exact h ⟨hp, hq⟩

Conclusion "You have proved the classical equivalence between `p ∨ q` and `¬ (¬ p ∧ ¬ q)`. Recognising a smaller circuit saved you from reasoning about four copies of the input wires."

NewTactic rintro

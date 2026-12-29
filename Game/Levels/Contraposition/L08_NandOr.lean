import Game.Metadata
import Game.Levels.Contraposition.L05_NandNot

open Schuller

World "Contraposition"
Level 8
Title "Invert both inputs"

Introduction "Predict the output if you invert both inputs before sending them into a NAND gate. Replace the two inner gates by negations, keeping the outer one intact until the last moment.

A shortcut for familiar moves is `rintro`. For example, `rintro (ha | hb)` introduces an or and immediately splits it into cases."

/-- $p \vee q \Leftrightarrow (p \uparrow p) \uparrow (q \uparrow q)$. -/
Statement nand_or (p q : Prop) : (p ∨ q) ↔ Nand (Nand p p) (Nand q q) := by
  Hint "Use your inverter rule once for each input."
  Hint (hidden := true) "`rw [← nand_not {p}, ← nand_not {q}]`"
  Branch
    unfold Nand
    Hint (strict := true) "You expanded both inner gates. Keep going with `constructor`. Each inner denial now takes two copies of one input."
    Hint (strict := true) (hidden := true) "For the shorter route, retry the expansion and first use `rw [← nand_not {p}, ← nand_not {q}]`."
    constructor
    · Hint (strict := true) "One input holds. The forbidden pair denies that either input can be supplied twice."
      Hint (strict := true) (hidden := true) "`intro signal blocked`"
      intro signal
      Hint (strict := true) "Assume both gates reject their inputs with `intro blocked`."
      intro blocked
      Hint (strict := true) "Unpack `{blocked}` to get one denial for each input."
      Hint (strict := true) (hidden := true) "`obtain ⟨hnp, hnq⟩ := {blocked}`"
      obtain ⟨hnp, hnq⟩ := blocked
      Hint (strict := true) "Which input can you duplicate? Split `{signal}` into cases."
      Hint (strict := true) (hidden := true) "`rcases {signal} with hp | hq`"
      rcases signal with hp | hq
      · Hint (strict := true) (hidden := true) "`exact {hnp} ⟨{hp}, {hp}⟩`"
        exact hnp ⟨hp, hp⟩
      · Hint (strict := true) (hidden := true) "`exact {hnq} ⟨{hq}, {hq}⟩`"
        exact hnq ⟨hq, hq⟩
    · Hint (strict := true) "Which input holds? Take the outer denial, then test the first input."
      Hint (strict := true) (hidden := true) "`intro h`"
      intro h
      Hint (strict := true) (hidden := true) "`by_cases hp : {p}`"
      by_cases hp : p
      · Hint (strict := true) (hidden := true) "`left` and then `exact {hp}`."
        left
        exact hp
      · Hint (strict := true) "If the second input also failed, both inner denials would hold."
        Hint (strict := true) (hidden := true) "`right` and then `by_contra hq`."
        right
        by_contra hq
        Hint (strict := true) "Build the pair that `{h}` forbids."
        Hint (strict := true) (hidden := true) "`apply {h}`"
        apply h
        Hint (strict := true) (hidden := true) "`constructor`"
        constructor
        · Hint (strict := true) "One copy is enough to contradict the first denial."
          Hint (strict := true) (hidden := true) "`intro pp` and then `exact {hp} pp.1`."
          intro pp
          exact hp pp.1
        · Hint (strict := true) (hidden := true) "`intro qq` and then `exact {hq} qq.1`."
          intro qq
          exact hq qq.1
  rw [← nand_not p, ← nand_not q]
  Hint (hidden := true) "`unfold Nand`"
  unfold Nand
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "One of the inputs holds. The other assumption denies both. Split the or, then unpack the pair in each case."
    Hint (hidden := true) "`rintro (hp | hq) ⟨hnp, hnq⟩`"
    Branch
      intro signal
      Hint (strict := true) "Take the pair of denials with `intro blocked`."
      intro blocked
      Hint (strict := true) "Unpack `{blocked}` to separate the denials."
      Hint (strict := true) (hidden := true) "`obtain ⟨hnp, hnq⟩ := {blocked}`"
      obtain ⟨hnp, hnq⟩ := blocked
      Hint (strict := true) (hidden := true) "`rcases {signal} with hp | hq`"
      rcases signal with hp | hq
    rintro (hp | hq) ⟨hnp, hnq⟩
    · Hint (hidden := true) "`exact {hnp} {hp}`"
      exact hnp hp
    · Hint (hidden := true) "`exact {hnq} {hq}`"
      exact hnq hq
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

Conclusion "You have proved the classical equivalence between `p ∨ q` and `¬ (¬ p ∧ ¬ q)`. The inverter rule saves work because a proof of either input can be copied to both its wires."

NewTactic rintro

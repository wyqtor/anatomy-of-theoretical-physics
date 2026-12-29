import Game.Metadata
import Game.Levels.Nand.L02_Unfold

World "Nand"
Level 3
Title "Not from nand"

Introduction "Feed the same input into both sides of the gate. Look at the first and the last row of the table: the result is `¬ p`."

open Schuller

/-- $\neg p \Leftrightarrow (p \uparrow p)$. -/
Statement nand_not (p : Prop) : ¬ p ↔ Nand p p := by
  Hint (hidden := true) "`unfold Nand`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, open the gate with `unfold Nand` first, and split after that."
  unfold Nand
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro hnp`"
    Branch
      intro hnp
    intro hnp
    Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "`exact {hnp} {h}.1`"
    Branch
      apply hnp
      Hint (hidden := true) "`exact {h}.1`"
      exact h.1
    exact hnp h.1
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "`intro hp`"
    Branch
      intro hp
    intro hp
    Hint "`{h}` wants a pair. You may use `{hp}` twice."
    Hint (hidden := true) "`exact {h} ⟨{hp}, {hp}⟩`"
    Branch
      apply h
      Hint (hidden := true) "`exact ⟨{hp}, {hp}⟩`"
      exact ⟨hp, hp⟩
    exact h ⟨hp, hp⟩

Conclusion "From now on, `nand_not` lets you replace this circuit by a plain `¬`."

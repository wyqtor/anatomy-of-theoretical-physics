import Game.Metadata
import Game.Levels.Nand.L04_NandAnd

World "Nand"
Level 5
Title "Or from nand"

Introduction "Invert both inputs, then apply the gate. Replace each inner circuit by a `¬` first. `rw [← nand_not p, ← nand_not q]` does two replacements in one line."

open Schuller

/-- $p \vee q \Leftrightarrow (p \uparrow p) \uparrow (q \uparrow q)$. -/
Statement nand_or (p q : Prop) : (p ∨ q) ↔ Nand (Nand p p) (Nand q q) := by
  Hint (hidden := true) "`rw [← nand_not {p}, ← nand_not {q}]`"
  Branch
    unfold Nand
    Hint (strict := true) "You opened the inner gates as well. Keep going with `constructor`, or press *Retry* and use `nand_not` first for a shorter proof."
    constructor
    · Hint (strict := true) (hidden := true) "`intro h`"
      intro h
      Hint (strict := true) (hidden := true) "`intro hn`"
      Branch
        intro hn
      intro hn
      Hint (strict := true) (hidden := true) "`obtain ⟨hnp, hnq⟩ := {hn}`"
      obtain ⟨hnp, hnq⟩ := hn
      Hint (strict := true) (hidden := true) "`rcases {h} with hp | hq`"
      rcases h with hp | hq
      · Branch
          apply hnp
          exact ⟨hp, hp⟩
        exact hnp ⟨hp, hp⟩
      · Hint (strict := true) (hidden := true) "`exact {hnq} ⟨{hq}, {hq}⟩`"
        Branch
          apply hnq
          Hint (hidden := true) "`exact ⟨{hq}, {hq}⟩`"
          exact ⟨hq, hq⟩
        exact hnq ⟨hq, hq⟩
    · Hint (strict := true) (hidden := true) "`intro h`"
      intro h
      Hint (strict := true) (hidden := true) "`by_cases hp : {p}`"
      by_cases hp : p
      · Hint (strict := true) (hidden := true) "`left`, then `exact {hp}`"
        left
        exact hp
      · Hint (strict := true) (hidden := true) "`right`"
        right
        Hint (strict := true) (hidden := true) "`by_contra hq`"
        by_contra hq
        Hint (strict := true) "Build the pair that `{h}` forbids."
        Hint (strict := true) (hidden := true) "`exact {h} ⟨fun a => {hp} a.1, fun a => {hq} a.1⟩`, or `apply {h}` and then `constructor`."
        Branch
          apply h
          Hint (strict := true) (hidden := true) "`constructor`"
          constructor
          · Hint (strict := true) (hidden := true) "`intro a`, then `exact {hp} a.1`"
            intro a
            Branch
              apply hp
              Hint (hidden := true) "`exact a.1`"
              exact a.1
            exact hp a.1
          · Hint (strict := true) (hidden := true) "`intro a`, then `exact {hq} a.1`"
            intro a
            Branch
              apply hq
              Hint (hidden := true) "`exact a.1`"
              exact a.1
            exact hq a.1
        exact h ⟨fun a => hp a.1, fun a => hq a.1⟩
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [← nand_not p, ← nand_not q]
  Hint (hidden := true) "`unfold Nand`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, open the gate with `unfold Nand` first, and split after that."
  unfold Nand
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "`intro hn`"
    Branch
      intro hn
    intro hn
    Hint (hidden := true) "`obtain ⟨hnp, hnq⟩ := {hn}`"
    obtain ⟨hnp, hnq⟩ := hn
    Hint (hidden := true) "`rcases {h} with hp | hq`"
    rcases h with hp | hq
    · Branch
        apply hnp
        exact hp
      exact hnp hp
    · Hint (hidden := true) "`exact {hnq} {hq}`"
      Branch
        apply hnq
        Hint (hidden := true) "`exact {hq}`"
        exact hq
      exact hnq hq
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint "Which side holds? Go through the values of `{p}`."
    Hint (strict := true) (hidden := true) "`by_cases hp : {p}`"
    by_cases hp : p
    · Hint (hidden := true) "`left`, then `exact {hp}`"
      left
      Hint (hidden := true) "`exact {hp}`"
      exact hp
    · Hint (hidden := true) "`right`"
      right
      Hint "Suppose `{q}` were false too."
      Hint (hidden := true) "`by_contra hq`"
      by_contra hq
      Hint (hidden := true) "`exact {h} ⟨{hp}, {hq}⟩`"
      Branch
        apply h
        Hint (hidden := true) "`exact ⟨{hp}, {hq}⟩`"
        exact ⟨hp, hq⟩
      exact h ⟨hp, hq⟩

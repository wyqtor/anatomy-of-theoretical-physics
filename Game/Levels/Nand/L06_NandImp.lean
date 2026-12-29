import Game.Metadata
import Game.Levels.Nand.L05_NandOr

World "Nand"
Level 6
Title "Boss · Implication from nand"

Introduction "`p → q` fails in one row only: `p` true, `q` false. Which gate is off in exactly that row? `p ↑ (q ↑ q)`."

open Schuller

/-- $(p \Rightarrow q) \Leftrightarrow p \uparrow (q \uparrow q)$. -/
Statement nand_imp (p q : Prop) : (p → q) ↔ Nand p (Nand q q) := by
  Hint (hidden := true) "Replace the inner circuit first (level 4). `rw [← nand_not {q}]`"
  Branch
    unfold Nand
    Hint (strict := true) "You opened the inner gate as well. Keep going with `constructor`, or press *Retry* and use `nand_not` first."
    constructor
    · Hint (strict := true) (hidden := true) "`intro f`"
      intro f
      Hint (strict := true) (hidden := true) "`intro hn`"
      Branch
        intro hn
      intro hn
      Hint (strict := true) (hidden := true) "`obtain ⟨hp, hnq⟩ := {hn}`"
      obtain ⟨hp, hnq⟩ := hn
      Hint (strict := true) (hidden := true) "`exact {hnq} ⟨{f} {hp}, {f} {hp}⟩`"
      Branch
        apply hnq
        Hint (hidden := true) "`exact ⟨{f} {hp}, {f} {hp}⟩`"
        exact ⟨f hp, f hp⟩
      exact hnq ⟨f hp, f hp⟩
    · Hint (strict := true) (hidden := true) "`intro h`"
      intro h
      Hint (strict := true) (hidden := true) "`intro hp`"
      Branch
        intro hp
      intro hp
      Hint (strict := true) (hidden := true) "`by_contra hnq`"
      by_contra hnq
      Hint (strict := true) (hidden := true) "`exact {h} ⟨{hp}, fun a => {hnq} a.1⟩`, or `apply {h}` and then `constructor`."
      Branch
        apply h
        Hint (strict := true) (hidden := true) "`constructor`"
        constructor
        · Hint (strict := true) (hidden := true) "`exact {hp}`"
          exact hp
        · Hint (strict := true) (hidden := true) "`intro a`, then `exact {hnq} a.1`"
          intro a
          Branch
            apply hnq
            Hint (hidden := true) "`exact a.1`"
            exact a.1
          exact hnq a.1
      exact h ⟨hp, fun a => hnq a.1⟩
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [← nand_not q]
  Hint (hidden := true) "`unfold Nand`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, open the gate with `unfold Nand` first, and split after that."
  unfold Nand
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro f`"
    intro f
    Hint (hidden := true) "`intro hn`"
    Branch
      intro hn
    intro hn
    Hint (hidden := true) "`obtain ⟨hp, hnq⟩ := {hn}`"
    obtain ⟨hp, hnq⟩ := hn
    Hint (hidden := true) "`exact {hnq} ({f} {hp})`"
    Branch
      apply hnq
      Hint (hidden := true) "`exact {f} {hp}`"
      exact f hp
    exact hnq (f hp)
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "`intro hp`"
    Branch
      intro hp
    intro hp
    Hint (hidden := true) "Argue by contradiction (If and only if, level 4). `by_contra hnq`"
    by_contra hnq
    Hint (hidden := true) "`exact {h} ⟨{hp}, {hnq}⟩`"
    Branch
      apply h
      Hint (hidden := true) "`exact ⟨{hp}, {hnq}⟩`"
      exact ⟨hp, hnq⟩
    exact h ⟨hp, hnq⟩

Conclusion "You have built `¬`, `∧`, `∨` and `→` from a single gate. The notes claim more: every operator, with any number of inputs, can be built this way."

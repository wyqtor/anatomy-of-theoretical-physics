import Game.Metadata
import Game.Levels.Contraposition.L05_NandNot

open Schuller

World "Contraposition"
Level 9
Title "Boss · The last gate"

Introduction "A control circuit must reject exactly the row where the detector fired and the log stayed empty. Predict which gate in `p ↑ (q ↑ q)` detects the missing entry.

Prove that this two-gate circuit implements implication. No new tools."

/-- $(p \Rightarrow q) \Leftrightarrow p \uparrow (q \uparrow q)$. -/
Statement nand_imp (p q : Prop) : (p → q) ↔ Nand p (Nand q q) := by
  Hint (hidden := true) "Simplify the repeated input with `rw [← nand_not {q}]`."
  Branch
    unfold Nand
    Hint (strict := true) "You expanded the inner gate too. You can continue from here. Both directions have optional help."
    Hint (strict := true) (hidden := true) "Keep the inner gate open and use `constructor`. For the shortcut, retry the expansion and use `rw [← nand_not {q}]` first."
    constructor
    · Hint (strict := true) (hidden := true) "Take the rule and the forbidden pair with `intro f blocked`. How many copies of the output does the inner gate need?"
      intro f
      Hint (strict := true) (hidden := true) "`intro blocked`"
      intro blocked
      Hint (strict := true) (hidden := true) "Unpack the input and the denial with `obtain ⟨hp, hnqq⟩ := {blocked}`."
      obtain ⟨hp, hnqq⟩ := blocked
      Hint (strict := true) (hidden := true) "Feed the same output to both wires. `exact {hnqq} ⟨{f} {hp}, {f} {hp}⟩`."
      exact hnqq ⟨f hp, f hp⟩
    · Hint (strict := true) (hidden := true) "Assume the outer denial and a firing detector with `intro h hp`. What would a missing output imply about a pair of outputs?"
      intro h
      Hint (strict := true) (hidden := true) "`intro hp`"
      intro hp
      Hint (strict := true) (hidden := true) "Assume the output is missing with `by_contra hnq`."
      by_contra hnq
      Hint (strict := true) (hidden := true) "Build the forbidden pair. `apply {h}`."
      apply h
      Hint (strict := true) (hidden := true) "`constructor`"
      constructor
      · Hint (strict := true) (hidden := true) "`exact {hp}`"
        exact hp
      · Hint (strict := true) (hidden := true) "One copy would already contradict `{hnq}`. Use `intro qq`, then `exact {hnq} qq.1`."
        intro qq
        exact hnq qq.1
  rw [← nand_not q]
  Hint (hidden := true) "Expose the forbidden pair with `unfold Nand`."
  unfold Nand
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "Assume the rule and unpack a failing row. `rintro f ⟨hp, hnq⟩`."
    Branch
      intro f blocked
      Hint (strict := true) (hidden := true) "Unpack the failing row with `obtain ⟨hp, hnq⟩ := {blocked}`."
      obtain ⟨hp, hnq⟩ := blocked
    rintro f ⟨hp, hnq⟩
    Hint (hidden := true) "What does `{f}` produce? `exact {hnq} ({f} {hp})`."
    Branch
      have hq := f hp
      Hint (hidden := true) "`exact {hnq} {hq}`"
      exact hnq hq
    exact hnq (f hp)
  · Hint (hidden := true) "`intro h hp`"
    intro h hp
    Hint (hidden := true) "What would complete the forbidden pair? `by_contra hnq`."
    by_contra hnq
    Hint (hidden := true) "`exact {h} ⟨{hp}, {hnq}⟩`"
    exact h ⟨hp, hnq⟩

Conclusion "The only failing row is true followed by false. You recovered Schuller’s implication directly from that fact. You have now built negation, conjunction, disjunction and implication from NAND. Schuller makes a stronger claim in the notes. Every truth table with any positive finite number of inputs can be implemented with NAND alone. These four circuits are examples of that general result."

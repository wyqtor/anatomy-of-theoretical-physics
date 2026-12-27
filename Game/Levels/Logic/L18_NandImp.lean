import Game.Metadata
import Game.Levels.Logic.L14_NandNot

open Schuller

World "Logic"
Level 18
Title "Boss · The last gate"

Introduction "A control circuit must reject exactly one input pattern. The detector fired and the log stayed empty. Predict which gate in `p ↑ (q ↑ q)` detects the missing entry.

Prove that this two-gate circuit implements implication. No new tools."

/-- $(p \Rightarrow q) \Leftrightarrow p \uparrow (q \uparrow q)$. -/
Statement nand_imp (p q : Prop) : (p → q) ↔ Nand p (Nand q q) := by
  Hint (hidden := true) "Simplify the repeated input with `rw [← nand_not {q}]`."
  rw [← nand_not q]
  Hint (hidden := true) "Expose the forbidden pair with `unfold Nand`."
  unfold Nand
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "Assume the rule and unpack a failing row. `rintro f ⟨hp, hnq⟩`."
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

Conclusion "The only failing row is true followed by false. You recovered Schuller’s implication directly from that fact. You have now built negation, conjunction, disjunction and implication from NAND."

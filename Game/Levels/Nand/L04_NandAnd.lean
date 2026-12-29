import Game.Metadata
import Game.Levels.Nand.L03_NandNot

World "Nand"
Level 4
Title "And from nand"

Introduction "`p ∧ q` is *not nand*. And you just built *not*.

To replace the circuit `Nand r r` by `¬ r`, use your theorem from right to left. In `rw`, the arrow `←` (type `\\l` and a space) reverses the direction.

**Worked example.**

```
-- h : ¬ s ⊢ Nand s s
rw [← nand_not s]
-- ⊢ ¬ s
exact h
```

Here the repeated input is the whole expression `Nand p q`."

open Schuller

/-- $p \wedge q \Leftrightarrow (p \uparrow q) \uparrow (p \uparrow q)$. -/
Statement nand_and (p q : Prop) : (p ∧ q) ↔ Nand (Nand p q) (Nand p q) := by
  Hint "Which input does the outer gate get twice?"
  Hint (hidden := true) "`rw [← nand_not (Nand {p} {q})]`"
  Branch
    unfold Nand
    Hint "You opened all the gates at once. That can be proved, but it is long. Press *Retry* and use `nand_not` first."
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [← nand_not (Nand p q)]
  Hint "Now open the one gate that is left."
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
    Hint (hidden := true) "`exact {hn} {h}`"
    Branch
      apply hn
      Hint (hidden := true) "`exact {h}`"
      exact h
    exact hn h
  · Hint "You proved that a double negation can go, for any proposition. Here it is `{p} ∧ {q}`."
    Hint (hidden := true) "`exact logic_double_neg ({p} ∧ {q})`"
    Branch
      intro h
      Hint (hidden := true) "`by_contra hn`"
      by_contra hn
      Hint (hidden := true) "`exact {h} {hn}`"
      Branch
        apply h
        Hint (hidden := true) "`exact {hn}`"
        exact hn
      exact h hn
    exact logic_double_neg (p ∧ q)

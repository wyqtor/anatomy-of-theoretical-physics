import Game.Metadata

World "Implication"
Level 1
Title "Assume it, hand it in"

Introduction "`h : p` says that `h` is a proof of `p`.

For a goal `A → B`, the tactic `intro h` assumes `A`, names that proof `h`, and leaves `B` to prove. When some `h` proves exactly the goal, `exact h` hands it in.

**Worked example.** You type the lines without `--`. The others show where the proof stands: left of `⊢` is what you have, right of it is the goal. On a wide screen, the page draws this sign between the two, as a long line with a small dash.

```
-- ⊢ r → r
intro h
-- h : r ⊢ r
exact h
```

**Your turn**, with `p` in place of `r`."

/-- $p \Rightarrow p$ holds in both rows of its truth table. -/
Statement tautology_id (p : Prop) : p → p := by
  Hint "The goal is an implication. Assume its left side with `intro h`."
  intro h
  Hint "Now `{h}` proves exactly the goal. Hand it in with `exact {h}`."
  exact h

Conclusion "The implication holds even in the row of the truth table where `p` is false. A proposition that is true in every row is a *tautology*."

NewTactic intro exact

NewDefinition Turnstile

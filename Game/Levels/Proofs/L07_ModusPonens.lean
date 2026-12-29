import Game.Metadata
import Game.Levels.Proofs.L06_TwoAxioms

World "Proofs"
Level 7
Title "Reason (M): from two earlier lines"

Introduction "The axioms are `p` and `p ⇒ q`. Here is a proof of `q` with three lines:

| Line | Reason |
|:--|:--|
| `p` | (A) |
| `impl p q` | (A) |
| `q` | (M), from the two lines above |

Reason (M) wants five things in angle brackets: the two lines `a` and `b`, a proof that each of them is an earlier line, and the tautology `a ∧ b ⇒ q`.

`simp` can check that something is in a list you can see."


open Schuller Schuller.Formula

/-- $q$ can be proven from the axioms $p$ and $p \Rightarrow q$. -/
Statement (p q : Formula) : Proves [p, impl p q] q := by
  Hint "Offer the lines above `{q}`."
  Hint (hidden := true) "`refine ⟨[{p}, impl {p} {q}], ?_⟩`"
  refine ⟨[p, impl p q], ?_⟩
  Hint "The first two lines are axioms, which was the last level. That leaves three holes: is `p` an axiom, is `p ⇒ q` an axiom, and why does `{q}` follow?"
  Hint (hidden := true) "`refine IsProof.snoc (proof_two_axioms ?_ ?_) ?_`"
  refine IsProof.snoc (proof_two_axioms ?_ ?_) ?_
  · Hint (hidden := true) "`simp`"
    simp
  · Hint (hidden := true) "`simp`"
    simp
  · Hint "Choose reason (M)."
    Hint (hidden := true) "`right`, and again `right`"
    right
    Hint (hidden := true) "`right`"
    right
    Hint "Name the two lines. The other three things can wait."
    Hint (hidden := true) "`refine ⟨{p}, impl {p} {q}, ?_, ?_, ?_⟩`"
    refine ⟨p, impl p q, ?_, ?_, ?_⟩
    · simp
    · simp
    · Hint "Is `p ∧ (p ⇒ q) ⇒ q` a tautology? Take a row."
      Hint (hidden := true) "`intro v`"
      intro v
      Hint "The value of `{q}` in this row decides everything. Look at both cases, and tell `simp` about them."
      Hint (strict := true) (hidden := true) "`by_cases hq : eval {v} {q}`"
      Branch
        simp [eval]
        Hint "Calculating alone is not enough here. Press *Retry* and split into the cases first."
        Hint (strict := true) (hidden := true) "`by_cases hq : eval {v} {q}`"
        by_cases hq : eval v q
        · simp [hq]
        · simp [hq]
      by_cases hq : eval v q
      · Hint (hidden := true) "`simp [eval, {hq}]`"
        simp [eval, hq]
      · Hint (hidden := true) "`simp [eval, {hq}]`"
        simp [eval, hq]

Conclusion "In Schuller's system, modus ponens is not a separate rule. It is the case of (M) where `b` is `a ⇒ q`."

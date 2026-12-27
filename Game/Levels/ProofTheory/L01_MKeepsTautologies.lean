import Game.Metadata

World "ProofTheory"
Level 1
Title "Rule (M) keeps tautologies"

Introduction "Now proofs themselves become the object of study. A `Formula` is built from variables `var n` with `neg`, `conj` and
`impl`. `eval v φ` is the truth value of `φ` in row `v` of the table, and `Tautology φ` says that this value is `true` in
every row.

First step towards the consistency theorem: what can rule (M) produce from two tautologies?"

open Schuller Schuller.Formula

/-- If $a$, $b$ and $a \wedge b \Rightarrow q$ are tautologies, then so is $q$. -/
Statement M_preserves_tautology {a b q : Formula} (ha : Tautology a) (hb : Tautology b)
    (h : Tautology (impl (conj a b) q)) : Tautology q := by
  Hint "To show that something holds in every row, take an arbitrary row `v`."
  Branch
    exfalso
    Hint (strict := true) "The three formulas can all be true, for example when all three are the same tautology. Retry `exfalso`. To check a truth table, take one arbitrary row."
  intro v
  Hint "What does `{h}` say in this row? Record it: `have hv := {h} {v}`."
  have hv := h v
  Hint "In this row `a` and `b` are true. `simp [eval, {ha} {v}, {hb} {v}] at {hv}` fills in the values and simplifies."
  simp [eval, ha v, hb v] at hv
  exact hv

Conclusion "In the table of `⇒`, the row `T ⇒ F` is the only one with an `F`. Since `a ∧ b` is `T` everywhere, `q` cannot be
`F` anywhere."

NewDefinition Schuller.Formula Schuller.Formula.var Schuller.Formula.neg Schuller.Formula.conj Schuller.Formula.impl
  Schuller.eval Schuller.Tautology Bool.true Bool.false

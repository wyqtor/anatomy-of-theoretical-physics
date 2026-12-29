import Game.Metadata
import Game.Levels.Proofs.L02_OneBadRow

World "Proofs"
Level 3
Title "Rule (M) keeps tautologies"

Introduction "What can rule (M) make out of two tautologies?

Look at one row. If `a` and `b` are true there, and `a ∧ b ⇒ q` as well, then `q` can't be false. To pass on what you know about this row, add it to the list: `simp [eval, ha v] at hv`."


open Schuller Schuller.Formula

/-- If $a$, $b$ and $a \wedge b \Rightarrow q$ are tautologies, then so is $q$. -/
Statement M_preserves_tautology {a b q : Formula} (ha : Tautology a) (hb : Tautology b)
    (h : Tautology (impl (conj a b) q)) : Tautology q := by
  Hint "Something has to hold in every row."
  Hint (hidden := true) "`intro v`"
  Branch
    exfalso
    Hint (strict := true) "The three formulas can all be true, for example when all three are the same tautology. So there is no contradiction to find. Press *Retry* and take a row."
  intro v
  Hint "What does `{h}` say in this row?"
  Hint (strict := true) (hidden := true) "`have hv := {h} {v}`"
  have hv := h v
  Hint "In this row `a` and `b` are true: that is `{ha} {v}` and `{hb} {v}`. Let `simp` fill that in."
  Hint (hidden := true) "`simp [eval, {ha} {v}, {hb} {v}] at {hv}`"
  simp [eval, ha v, hb v] at hv
  Hint (hidden := true) "`exact {hv}`"
  exact hv

Conclusion "In the table of `⇒`, the row `T ⇒ F` is the only one with an `F`. Since `a ∧ b` is `T` everywhere, `q` cannot be `F` anywhere."

import Game.Metadata

World "Logic"
Level 9
Title "Implication from nand"

Introduction "You have `¬`, `∧` and `∨`. The last operator you need is `⇒`, and it takes only two nands. Before you
start proving, check the formula on the one row where `p ⇒ q` is false."

open Schuller

/-- $(p \Rightarrow q) \Leftrightarrow p \uparrow (q \uparrow q)$. -/
Statement nand_imp (p q : Prop) : (p → q) ↔ Nand p (Nand q q) := by
  unfold Nand
  constructor
  · Hint "Assume the implication, and then `p` together with `¬ (q ∧ q)`."
    rintro hpq ⟨hp, hn⟩
    Hint "`{hn}` waits for two proofs of `{q}`. Where do you get one?"
    Hint (hidden := true) "`{hpq} {hp}` is a proof of `{q}`.

    **In one line:** `exact {hn} ⟨{hpq} {hp}, {hpq} {hp}⟩`. Between `⟨` and `⟩`, the comma keeps the two apart, so you need no parentheses.

    **Step by step:** `have hq := {hpq} {hp}`, then `exact {hn} ⟨hq, hq⟩`."
    Branch
      have hq := hpq hp
      Hint (hidden := true) "`exact {hn} ⟨{hq}, {hq}⟩`"
      exact hn ⟨hq, hq⟩
    exact hn ⟨hpq hp, hpq hp⟩
  · intro h hp
    by_contra hq
    Hint "Feed `{h}`: it takes `{p}` and `¬ ({q} ∧ {q})`."
    Hint (hidden := true) "`fun x => {hq} x.1` is a proof of `¬ ({q} ∧ {q})`, as in the last level. So `exact {h} ⟨{hp}, fun x => {hq} x.1⟩`."
    exact h ⟨hp, fun x => hq x.1⟩

Conclusion "Negation, and, or, implication: all from a single operator. The notes go further and claim it for operators
with any number of inputs. That proof goes by induction on the number of inputs and is not part of this game."

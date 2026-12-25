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
    exact hn ⟨hpq hp, hpq hp⟩
  · intro h hp
    by_contra hq
    Hint "Feed `{h}`: it takes `{p}` and `¬ ({q} ∧ {q})`."
    exact h ⟨hp, fun x => hq x.1⟩

Conclusion "Negation, and, or, implication: all from a single operator. The notes go further and claim it for operators
with any number of inputs. That proof goes by induction on the number of inputs and is not part of this game."

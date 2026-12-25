import Game.Metadata

World "Logic"
Level 8
Title "Or from nand"

open Schuller

/-- $p \vee q \Leftrightarrow (p \uparrow p) \uparrow (q \uparrow q)$. -/
Statement nand_or (p q : Prop) : (p ∨ q) ↔ Nand (Nand p p) (Nand q q) := by
  Hint "Read the right side aloud with `p ↑ p` as `not p`: *not (not p and not q)*."
  unfold Nand
  constructor
  · Hint "`rintro (hp | hq) ⟨h1, h2⟩` assumes both hypotheses and takes them apart on the way in."
    rintro (hp | hq) ⟨h1, h2⟩
    · exact h1 ⟨hp, hp⟩
    · exact h2 ⟨hq, hq⟩
  · intro h
    Hint "To prove an *or* you must commit to a side. `by_cases hp : {p}` lets you decide after looking at `{p}`."
    by_cases hp : p
    · left
      exact hp
    · right
      Hint "Now `{p}` is false. If `{q}` were false too, `{h}` would object."
      by_contra hq
      Hint (hidden := true) "`{h}` needs a proof of `¬({p} ∧ {p}) ∧ ¬({q} ∧ {q})`. Each half is a function: `fun x => {hp} x.1`."
      exact h ⟨fun x => hp x.1, fun x => hq x.1⟩

NewTactic rintro by_cases

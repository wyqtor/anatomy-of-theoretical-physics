import Game.Metadata
import Game.Levels.AndOr.L01_Unpack

World "AndOr"
Level 2
Title "A fact and a rule"

Introduction "Unpack the assumption, then use what you find inside. The brackets around `p → q` only group it."

/-- $(p \wedge (p \Rightarrow q)) \Rightarrow q$ (modus ponens). -/
Statement modus_ponens (p q : Prop) : (p ∧ (p → q)) → q := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint (hidden := true) "`obtain ⟨hp, f⟩ := {h}`"
  obtain ⟨hp, f⟩ := h
  Hint "One part is a fact, the other a rule for it."
  Hint (hidden := true) "`exact {f} {hp}`"
  Branch
    apply f
    Hint (hidden := true) "`exact {hp}`"
    exact hp
  exact f hp

Conclusion "Remember this one. At the end of Lecture 1, Schuller's rule (M) lets a proof continue with `q` whenever two earlier lines together imply `q`. Modus ponens is the case where those lines are `p` and `p → q`."

import Game.Metadata
import Game.Levels.AndOr.L08_OrElim

World "AndOr"
Level 9
Title "Boss · And over or"

Introduction "All four rules of this world in one proof. Before each move, ask whether the symbol is in an assumption or in the goal."

/-- $p \wedge (q \vee r) \Rightarrow (p \wedge q) \vee (p \wedge r)$. -/
Statement (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint (hidden := true) "You have an *and* (level 1). `obtain ⟨hp, hqr⟩ := {h}`"
  Branch
    left
    Hint "Which case are you in? You can't know yet. Press *Retry* and take `{h}` apart first."
  Branch
    right
    Hint "Which case are you in? You can't know yet. Press *Retry* and take `{h}` apart first."
  obtain ⟨hp, hqr⟩ := h
  Hint (hidden := true) "You have an *or* (level 7). `rcases {hqr} with hq | hr`"
  Branch
    left
    Hint "You promised `{q}`, but `{hqr}` may be true because of `{r}`. Press *Retry* and split `{hqr}` first."
  Branch
    right
    Hint "You promised `{r}`, but `{hqr}` may be true because of `{q}`. Press *Retry* and split `{hqr}` first."
  rcases hqr with hq | hr
  · Hint (hidden := true) "Promise the side you can prove (level 6). `left`"
    left
    Branch
      constructor
      · exact hp
      · exact hq
    exact ⟨hp, hq⟩
  · Hint (hidden := true) "`right`"
    Branch
      left
      Hint "You promised `{p} ∧ {q}`, but in this case you know `{r}`. Press *Retry* and promise the other side."
    right
    Hint (hidden := true) "`exact ⟨{hp}, {hr}⟩`"
    Branch
      constructor
      · exact hp
      · Hint (hidden := true) "`exact {hr}`"
        exact hr
    exact ⟨hp, hr⟩

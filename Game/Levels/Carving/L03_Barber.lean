import Game.Metadata
import Game.Levels.Carving.L02_Complement

World "Carving"
Level 3
Title "The barber"

Introduction "A village has a barber who shaves exactly those people who don't shave themselves. Who shaves the barber?

`S b x` means that `b` shaves `x`. You have seen this argument before. Do it once more without looking."

/-- There is no barber who shaves exactly those who don't shave themselves. -/
Statement {X : Type} (S : X → X → Prop) : ¬ ∃ b, ∀ x, ¬ S x x ↔ S b x := by
  Hint (hidden := true) "This is Russell's paradox (*Russell and replacement*, level 2). `rintro ⟨b, hb⟩`"
  Branch
    intro h
    Hint (hidden := true) "`obtain ⟨b, hb⟩ := {h}`"
    obtain ⟨b, hb⟩ := h
  rintro ⟨b, hb⟩
  Hint (strict := true) (hidden := true) "Ask about the barber. `have h := {hb} {b}`"
  have h := hb b
  Hint (hidden := true) "`exact no_self_denial ({S} {b} {b}) {h}`"
  Branch
    by_cases hs : S b b
    · exact h.2 hs hs
    · exact hs (h.1 hs)
  exact no_self_denial (S b b) h

Conclusion "Nobody thinks that this refutes logic. It only shows that there is no such barber. With Russell's set it is the same: the rule is fine, the set doesn't exist."

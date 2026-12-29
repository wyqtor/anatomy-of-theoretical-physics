import Game.Metadata
import Game.Levels.Order.L06_UniqueShort

World "Order"
Level 7
Title "Exactly one, the long way"

Introduction "Now from the short definition to the two parts of the long one.

`hx y` is an equivalence. It says that `y` has the property exactly if it is `x`. Use `.1` and `.2` on it. The call needs parentheses: `(hx y).1`."

/-- From the short definition of $\exists!$ to the long one. -/
Statement unique_short_long {X : Type} (P : X → Prop) (x : X) (hx : ∀ y, P y ↔ x = y) :
    P x ∧ ∀ y z, P y ∧ P z → y = z := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "Ask `{hx}` about `{x}` itself. The equation you then need is true by `rfl`."
    Hint (hidden := true) "`exact ({hx} {x}).2 rfl`"
    exact (hx x).2 rfl
  · Hint (hidden := true) "`rintro y z ⟨hy, hz⟩`"
    Branch
      Branch
        intro y
        Hint (hidden := true) "`intro z h`"
        intro z
        Hint (hidden := true) "`intro h`"
        intro h
      intro y z h
      Hint (hidden := true) "`obtain ⟨hy, hz⟩ := {h}`"
      obtain ⟨hy, hz⟩ := h
    rintro y z ⟨hy, hz⟩
    Hint "Both are equal to `{x}`. Write that down for each of them."
    Hint (strict := true) (hidden := true) "`have e1 := ({hx} {y}).1 {hy}`"
    have e1 := (hx y).1 hy
    Hint (strict := true) (hidden := true) "`have e2 := ({hx} {z}).1 {hz}`"
    have e2 := (hx z).1 hz
    Hint (hidden := true) "`rw [← {e1}, ← {e2}]`"
    rw [← e1, ← e2]

NewDefinition rfl

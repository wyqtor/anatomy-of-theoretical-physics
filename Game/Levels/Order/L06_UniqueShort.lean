import Game.Metadata
import Game.Levels.Order.L05_UseEquation

World "Order"
Level 6
Title "Exactly one, the short way"

Introduction "The notes give two definitions of *exactly one*.

- Long: there is an `x` with `P x`, and any two objects with `P` are equal.
- Short: there is an `x` such that `P y ↔ x = y` for every `y`.

Go from the long one to the short one. The witness is the same."

/-- From the long definition of $\exists!$ to the short one. -/
Statement unique_long_short {X : Type} (P : X → Prop) (x : X) (hx : P x)
    (hu : ∀ y z, P y ∧ P z → y = z) : ∃ x, ∀ y, P y ↔ x = y := by
  Hint (hidden := true) "`refine ⟨{x}, ?_⟩`"
  refine ⟨x, ?_⟩
  Hint (hidden := true) "`intro y`"
  intro y
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro hy`"
    Branch
      intro hy
    intro hy
    Hint "`{hu}` takes two objects, and then the *and* of two proofs."
    Hint (hidden := true) "`exact {hu} {x} {y} ⟨{hx}, {hy}⟩`"
    Branch
      apply hu
      Hint (hidden := true) "`exact ⟨{hx}, {hy}⟩`"
      exact ⟨hx, hy⟩
    exact hu x y ⟨hx, hy⟩
  · Hint "Use the equation at once."
    Hint (hidden := true) "`rintro rfl`"
    Branch
      intro h
      Hint (hidden := true) "`rcases {h} with rfl`"
      rcases h with rfl
    rintro rfl
    Hint (hidden := true) "`exact {hx}`"
    exact hx

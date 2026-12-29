import Game.Metadata
import Game.Levels.Predicates

World "Order"
Level 1
Title "One key for every door"

Introduction "Let `P x y` mean that key `y` opens door `x`. If there is one key for all doors, then for every door there is a key.

`∃` first means: you choose before you see `x`. `∀` first means: you see `x` before you choose."

/-- $(\exists y,\ \forall x,\ P(x,y)) \Rightarrow (\forall x,\ \exists y,\ P(x,y))$. -/
Statement exists_forall_swap {X Y : Type} (P : X → Y → Prop) (h : ∃ y, ∀ x, P x y) :
    ∀ x, ∃ y, P x y := by
  Hint (hidden := true) "`obtain ⟨y, hy⟩ := {h}`"
  Branch
    intro x
    Hint "You looked at the door first. Now take the key out of `{h}`."
    Hint (hidden := true) "`obtain ⟨y, hy⟩ := {h}`"
    obtain ⟨y, hy⟩ := h
  obtain ⟨y, hy⟩ := h
  Hint (hidden := true) "`intro x`"
  intro x
  Hint (hidden := true) "`exact ⟨{y}, {hy} {x}⟩`"
  Branch
    refine ⟨y, ?_⟩
    Hint (hidden := true) "`exact {hy} {x}`"
    exact hy x
  exact ⟨y, hy x⟩

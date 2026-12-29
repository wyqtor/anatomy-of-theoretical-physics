import Game.Metadata

World "Quantifiers"
Level 6
Title "One key for every door"

Introduction "Let `P x y` mean that key `y` opens door `x`. You have a master key. Someone points to a door and demands a key for it.

Before you start, decide which object is allowed to depend on the other."

/-- $(\exists y,\ \forall x,\ P(x,y)) \Rightarrow (\forall x,\ \exists y,\ P(x,y))$. -/
Statement exists_forall_swap {X Y : Type} (P : X → Y → Prop) (h : ∃ y, ∀ x, P x y) :
    ∀ x, ∃ y, P x y := by
  Hint (hidden := true) "Take the key out first with `obtain ⟨y, hy⟩ := {h}`."
  Branch
    intro x
    Hint "You chose to inspect the door first. The master key is still available."
    Hint (hidden := true) "`obtain ⟨y, hy⟩ := {h}`"
  obtain ⟨y, hy⟩ := h
  Hint (hidden := true) "`intro x`"
  intro x
  Hint "Can you reuse the key you already have?"
  Hint (hidden := true) "`refine ⟨{y}, ?_⟩`"
  refine ⟨y, ?_⟩
  Hint (hidden := true) "`exact {hy} {x}`"
  exact hy x

Conclusion "The weaker promise allows the key to depend on the door. It never *requires* that dependence. A constant answer is legal. The converse is where things get interesting."

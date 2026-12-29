import Game.Metadata
import Game.Levels.Predicates.L08_NonePasses

World "Predicates"
Level 9
Title "There must be one"

Introduction "The opposite direction. You know that not every `x` fails. So some `x` succeeds, but nobody tells you which one.

You can't offer an object, so argue by contradiction. Then use `h`. The goal it leaves is one you know how to prove."

/-- $\neg(\forall x,\ \neg P(x)) \Rightarrow \exists x,\ P(x)$. -/
Statement logic_some {X : Type} (P : X → Prop) (h : ¬ ∀ x, ¬ P x) : ∃ x, P x := by
  Hint (hidden := true) "`by_contra hne`"
  by_contra hne
  Hint "`{h}` is a rule that ends in `False`. What does it want?"
  Hint (strict := true) (hidden := true) "`apply {h}`"
  apply h
  Hint "A *for all*, then a *not*."
  Hint (hidden := true) "`intro x`"
  intro x
  Hint (hidden := true) "`intro hx`"
  Branch
    intro hx
  intro hx
  Hint "Now you do have an example. What does `{hne}` say to that?"
  Hint (hidden := true) "`exact {hne} ⟨{x}, {hx}⟩`"
  exact hne ⟨x, hx⟩

Conclusion "This is a classical proof. It shows that an example exists without showing you one."

import Game.Metadata
import Game.Levels.Foundation.L06_PairCancel

World "Foundation"
Level 7
Title "A pair is not its own element"

Introduction "`x` lies in `{x, y}`. So if `{x, y}` were `x`, then `x` would lie in `x`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\{x, y\} \neq x$. -/
Statement pair_ne_first (x y : V) : Pair x y ≠ x := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint "Which element is certainly in the pair?"
  Hint (strict := true) (hidden := true) "`have hx : {x} ∈ Pair {x} {y} := mem_Pair.2 (Or.inl rfl)`"
  have hx : x ∈ Pair x y := mem_Pair.2 (Or.inl rfl)
  Hint (hidden := true) "`rw [{h}] at {hx}`"
  rw [h] at hx
  Hint (hidden := true) "`exact no_self_member {x} {hx}`"
  exact no_self_member x hx

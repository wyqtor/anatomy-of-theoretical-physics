import Game.Metadata
import Game.Levels.Pairs.L02_RuleForward

World "Pairs"
Level 3
Title "Pairs have no order"

Introduction "Why may we write `{x, y}` without asking whether it is the same as `{y, x}`? Here `p` is a pair set of `x` and `y`, and `q` is a pair set of `y` and `x`.

`rw [hp z, hq z]` replaces both memberships by their conditions. What is left is pure logic, and you have it: `or_swap`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\{x, y\} = \{y, x\}$. -/
Statement pair_symm {x y p q : V} (hp : ∀ z : V, z ∈ p ↔ (z = x ∨ z = y))
    (hq : ∀ z : V, z ∈ q ↔ (z = y ∨ z = x)) : p = q := by
  Hint (hidden := true) "`apply ext'`"
  apply ext'
  Hint (hidden := true) "`intro z`"
  intro z
  Hint (hidden := true) "`rw [{hp} {z}, {hq} {z}]`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [hp z, hq z]
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "`or_swap p q` turns `p ∨ q` into `q ∨ p`. Which two propositions do you have here?"
    Branch
      intro h
      Branch
        exact or_swap (z = x) (z = y) h
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
    exact or_swap (z = x) (z = y)
  · Hint (hidden := true) "`exact or_swap ({z} = {y}) ({z} = {x})`"
    Branch
      intro h
      Hint (hidden := true) "`rcases {h} with h | h`"
      Branch
        exact or_swap (z = y) (z = x) h
      rcases h with h | h
      · Hint (hidden := true) "`exact Or.inr {h}`"
        exact Or.inr h
      · Hint (hidden := true) "`exact Or.inl {h}`"
        exact Or.inl h
    exact or_swap (z = y) (z = x)

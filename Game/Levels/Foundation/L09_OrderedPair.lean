import Game.Metadata
import Game.Levels.Foundation.L08_PairTrap

World "Foundation"
Level 9
Title "Boss · Ordered pairs"

Introduction "The notes propose `(x, y) := {x, {x, y}}` as *one candidate* for an ordered pair, and leave open whether it works. The test: if `(x, y) = (a, b)`, then `x = a` and `y = b`.

In the game, `OPair x y` has the rule `mem_OPair : z ∈ OPair x y ↔ z = x ∨ z = Pair x y`.

The plan: both elements of the left pair lie in the right pair, too. `x` is `a` or `{a, b}`, and `{x, y}` is `a` or `{a, b}`. That makes four cases. One is good, and you have already met what kills the other three."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- With $(x, y) := \{x, \{x, y\}\}$: if $(x, y) = (a, b)$, then $x = a$ and $y = b$. -/
Statement ordered_pair {x y a b : V} (h : OPair x y = OPair a b) : x = a ∧ y = b := by
  Hint (strict := true) (hidden := true) "`have hx : {x} ∈ OPair {x} {y} := mem_OPair.2 (Or.inl rfl)`"
  have hx : x ∈ OPair x y := mem_OPair.2 (Or.inl rfl)
  Hint (strict := true) (hidden := true) "`have hp : Pair {x} {y} ∈ OPair {x} {y} := mem_OPair.2 (Or.inr rfl)`"
  have hp : Pair x y ∈ OPair x y := mem_OPair.2 (Or.inr rfl)
  Hint (hidden := true) "Carry both over. `rw [{h}] at {hx} {hp}`"
  rw [h] at hx hp
  Hint (strict := true) (hidden := true) "What can `{x}` be? `rcases mem_OPair.1 {hx} with e1 | e1`"
  rcases mem_OPair.1 hx with e1 | e1
  · Hint (strict := true) (hidden := true) "`rcases mem_OPair.1 {hp} with e2 | e2`"
    rcases mem_OPair.1 hp with e2 | e2
    · Hint (hidden := true) "`{x} = {a}`, and the pair is `{a}` as well, so the pair is its own first element (level 7). `exfalso`"
      exfalso
      Hint (hidden := true) "`rw [← {e1}] at {e2}`"
      rw [← e1] at e2
      Hint (hidden := true) "`exact pair_ne_first {x} {y} {e2}`"
      exact pair_ne_first x y e2
    · Hint (hidden := true) "The good case. `rw [{e1}] at {e2}`"
      rw [e1] at e2
      Hint (hidden := true) "Now cancel (level 6). `exact ⟨{e1}, pair_cancel {e2}⟩`"
      exact ⟨e1, pair_cancel e2⟩
  · Hint (strict := true) (hidden := true) "`rcases mem_OPair.1 {hp} with e2 | e2`"
    rcases mem_OPair.1 hp with e2 | e2
    · Hint (hidden := true) "The strange scenario (level 8). `exact absurd {e2} (pair_trap {e1})`, or `exfalso` first."
      exfalso
      Hint (hidden := true) "`exact pair_trap {e1} {e2}`"
      exact pair_trap e1 e2
    · Hint (hidden := true) "Both are `Pair {a} {b}`, so the pair is `{x}` (level 7). `exfalso`"
      exfalso
      Hint (hidden := true) "`rw [← {e1}] at {e2}`"
      rw [← e1] at e2
      Hint (hidden := true) "`exact pair_ne_first {x} {y} {e2}`"
      exact pair_ne_first x y e2

Conclusion "So the candidate works, but only thanks to the axiom of foundation. The more common choice `{{x}, {x, y}}` does without it."

NewTheorem SchullerZF.mem_OPair
NewDefinition SchullerZF.OPair

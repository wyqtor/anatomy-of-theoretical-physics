import Game.Metadata
import Game.Levels.Foundation.L07_PairNeFirst

World "Foundation"
Level 8
Title "The strange scenario"

Introduction "Two pairs, and each of them is the *first element* of the other: `x = {a, b}` and `{x, y} = a`. That looks possible until you ask who contains whom."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- It is impossible that $x = \{a, b\}$ and $\{x, y\} = a$. -/
Statement pair_trap {x y a b : V} (h1 : x = Pair a b) (h2 : Pair x y = a) : False := by
  Hint "First: `{a}` lies in `{x}`. Start with the pair and carry it over."
  Hint (strict := true) (hidden := true) "`have ha : {a} ∈ Pair {a} {b} := mem_Pair.2 (Or.inl rfl)`"
  have ha : a ∈ Pair a b := mem_Pair.2 (Or.inl rfl)
  Hint (hidden := true) "`rw [← {h1}] at {ha}`"
  rw [← h1] at ha
  Hint "And second: `{x}` lies in `{a}`."
  Hint (strict := true) (hidden := true) "`have hx : {x} ∈ Pair {x} {y} := mem_Pair.2 (Or.inl rfl)`"
  have hx : x ∈ Pair x y := mem_Pair.2 (Or.inl rfl)
  Hint (hidden := true) "`rw [{h2}] at {hx}`"
  rw [h2] at hx
  Hint "Which level forbids this?"
  Hint (hidden := true) "`exact no_two_cycle {x} {a} ⟨{hx}, {ha}⟩`"
  exact no_two_cycle x a ⟨hx, ha⟩

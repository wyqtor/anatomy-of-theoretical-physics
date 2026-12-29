import Game.Metadata
import Game.Levels.Comprehension.L03_Replacement

World "Comprehension"
Level 4
Title "Write down a relation"

Introduction "Usually nobody gives you the relation `R`. You write it yourself, with `fun`:

`fun x y => f x = y`

Read it as *the relation that holds for `x` and `y` if `f x = y`*. You have seen `fun _ => 0` style functions if you played *What is a proof?*. This is the same, with a proposition as the result.

**Your turn.** Every element `x` of `m` is replaced by `f x`. That each `x` has exactly one replacement is your theorem `logic_exactly_one`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- For a map $f$, the image $\{f(x) \mid x \in m\}$ is a set. -/
Statement image_exists (f : V → V) (m : V) : ∃ i : V, ∀ y : V, y ∈ i ↔ ∃ x : V, x ∈ m ∧ f x = y := by
  Hint "The goal is what replacement promises. Leave a hole for *exactly one*."
  Hint (hidden := true) "`refine replacement' (fun x y => {f} x = y) ?_ {m}`"
  refine replacement' (fun x y => f x = y) ?_ m
  Hint (hidden := true) "`intro x`"
  intro x
  Hint "In *Order, uniqueness, choice*, level 9, you proved this for any object. Here it is `{f} {x}`."
  Hint (hidden := true) "`exact logic_exactly_one ({f} {x})`"
  exact logic_exactly_one (f x)

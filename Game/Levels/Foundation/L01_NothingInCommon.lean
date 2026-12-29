import Game.Metadata
import Game.Levels.Infinity

World "Foundation"
Level 1
Title "Nothing in common"

Introduction "The axiom of foundation: every non-empty set `x` has an element `y` that has **no element in common** with `x`.

*Nothing in common* is written like this:

`hdisj : ¬ ∃ z, z ∈ y ∧ z ∈ x`

You use it by naming a common element. If `h1 : a ∈ y` and `h2 : a ∈ x`, then `hdisj ⟨a, h1, h2⟩` proves `False`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $y$ and $x$ have no common element and $a \in y$, then $a \notin x$. -/
Statement (x y a : V) (hdisj : ¬ ∃ z : V, z ∈ y ∧ z ∈ x) (ha : a ∈ y) : a ∉ x := by
  Hint (hidden := true) "`intro hx`"
  Branch
    intro hx
  intro hx
  Hint "Now `{a}` is in both."
  Hint (hidden := true) "`exact {hdisj} ⟨{a}, {ha}, {hx}⟩`"
  Branch
    apply hdisj
    Hint (hidden := true) "`exact ⟨{a}, {ha}, {hx}⟩`"
    exact ⟨a, ha, hx⟩
  exact hdisj ⟨a, ha, hx⟩

import Game.Metadata
import Game.Levels.Carving.L05_Intersection

World "Carving"
Level 6
Title "Boss · No set of all sets"

Introduction "Comprehension only carves sets out of a set that you already have. If there were a set of *all* sets, that restriction would be no restriction at all, and somebody would come back.

One technical remark: write `russell (V := V)`. The bracket tells Lean which collection of sets you mean."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- There is no set $u$ with $\forall x,\ x \in u$. -/
Statement no_universe : ¬ ∃ u : V, ∀ x : V, x ∈ u := by
  Hint (hidden := true) "`rintro ⟨u, hu⟩`"
  Branch
    intro h
    Hint (hidden := true) "`obtain ⟨u, hu⟩ := {h}`"
    obtain ⟨u, hu⟩ := h
  rintro ⟨u, hu⟩
  Hint (strict := true) (hidden := true) "Carve Russell's set out of `{u}` (level 2 is similar). `obtain ⟨r, hr⟩ := comprehension (fun x => x ∉ x) {u}`"
  obtain ⟨r, hr⟩ := comprehension (fun x : V => x ∉ x) u
  Hint (hidden := true) "That set doesn't exist. `apply russell (V := V)`"
  apply russell (V := V)
  Hint (hidden := true) "But here it is. `refine ⟨{r}, ?_⟩`"
  refine ⟨r, ?_⟩
  Hint (hidden := true) "`intro x`"
  intro x
  Hint (hidden := true) "`rw [{hr} {x}]`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [hr x]
  Hint (hidden := true) "`constructor`"
  Branch
    exact ⟨fun h => ⟨hu x, h⟩, fun h => h.2⟩
  constructor
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "Everything lies in `{u}`. `exact ⟨{hu} {x}, {h}⟩`"
    exact ⟨hu x, h⟩
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "`exact {h}.2`"
    exact h.2

Conclusion "The same question again: what died? Not the rule `hr`, because comprehension grants it. The assumption that `u` exists."

import Game.Metadata
import Game.Levels.Carving.L03_Barber

World "Carving"
Level 4
Title "In every member, so in the union"

Introduction "Suppose `a` lies in **every** member of `x`. Does it lie in the union `⋃ x`? For that it has to lie in **some** member. It does, if `x` has a member at all, and `hx` says that it has one.

So take that member out of `hx` first. Then `ha` tells you that `a` lies in it."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $x$ is non-empty and $a$ lies in every $b \in x$, then $a \in \bigcup x$. -/
Statement (x u a : V) (hu : ∀ z : V, z ∈ u ↔ ∃ y : V, y ∈ x ∧ z ∈ y) (hx : ∃ b : V, b ∈ x)
    (ha : ∀ b : V, b ∈ x → a ∈ b) : a ∈ u := by
  Hint (hidden := true) "`obtain ⟨b, hb⟩ := {hx}`"
  Branch
    rw [hu a]
    Hint (hidden := true) "`obtain ⟨b, hb⟩ := {hx}`"
    obtain ⟨b, hb⟩ := hx
    Hint (hidden := true) "`exact ⟨{b}, {hb}, {ha} {b} {hb}⟩`"
    exact ⟨b, hb, ha b hb⟩
  Branch
    apply (hu a).2
    obtain ⟨b, hb⟩ := hx
    exact ⟨b, hb, ha b hb⟩
  Branch
    apply ha
    Hint (strict := true) "Now you would have to show that `{u}` itself is a member of `{x}`, and nothing says so. Press *Retry* and take a member out of `{hx}` first."
  obtain ⟨b, hb⟩ := hx
  Hint "`{ha} {b} {hb}` says `{a} ∈ {b}`. Now go into the union, with `{b}` as the set in the middle."
  Hint (hidden := true) "`exact ({hu} {a}).2 ⟨{b}, {hb}, {ha} {b} {hb}⟩`"
  exact (hu a).2 ⟨b, hb, ha b hb⟩

Conclusion "If `x` is empty, `ha` is true for every `a`, but the union of `x` is empty. So this step really needs `hx`."

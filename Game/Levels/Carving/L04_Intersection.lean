import Game.Metadata
import Game.Levels.Carving.L03_Barber

World "Carving"
Level 4
Title "The intersection of many sets"

Introduction "`⋂ x` is supposed to contain what lies in *every* member of `x`. To carve, you need a set to carve from. The notes take `⋃ x`:

`⋂ x := {a ∈ ⋃ x | ∀ b ∈ x : a ∈ b}`

The goal here doesn't mention `⋃ x`. So you also have to show that whatever lies in every member lies in the union. That is true if `x` has at least one member."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $x$ is non-empty, there is a set whose elements are exactly the common elements of all $b \in x$. -/
Statement intersection (x : V) (hx : ∃ b : V, b ∈ x) :
    ∃ i : V, ∀ a : V, a ∈ i ↔ ∀ b : V, b ∈ x → a ∈ b := by
  Hint "Get the union first, then carve."
  Hint (strict := true) (hidden := true) "`obtain ⟨u, hu⟩ := union' {x}`"
  obtain ⟨u, hu⟩ := union' x
  Branch
    refine ⟨u, ?_⟩
    Hint (strict := true) "In the union, `a` lies in *some* member. You need *every* member. Press *Retry* and use the union as the set to carve from."
  Hint (strict := true) (hidden := true) "`obtain ⟨i, hi⟩ := comprehension (fun a => ∀ b : V, b ∈ {x} → a ∈ b) {u}`"
  obtain ⟨i, hi⟩ := comprehension (fun a => ∀ b : V, b ∈ x → a ∈ b) u
  Hint (hidden := true) "`refine ⟨{i}, ?_⟩`"
  refine ⟨i, ?_⟩
  Hint (hidden := true) "`intro a`"
  intro a
  Hint (hidden := true) "`rw [{hi} {a}]`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [hi a]
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint (hidden := true) "`intro h`, then `exact h.2`"
    intro h
    Hint (hidden := true) "`exact {h}.2`"
    Branch
      intro b hb
      Hint (hidden := true) "`exact {h}.2 {b} {hb}`"
      exact h.2 b hb
    exact h.2
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint "One half is `{h}` itself."
    Hint (hidden := true) "`refine ⟨?_, {h}⟩`"
    refine ⟨?_, h⟩
    Hint "Why does `{a}` lie in the union? You need a member of `{x}`, and `{hx}` has one."
    Hint (hidden := true) "`obtain ⟨b, hb⟩ := {hx}`"
    Branch
      rw [hu a]
      Hint (hidden := true) "`obtain ⟨b, hb⟩ := {hx}`"
      obtain ⟨b, hb⟩ := hx
      Hint (hidden := true) "`exact ⟨{b}, {hb}, {h} {b} {hb}⟩`"
      exact ⟨b, hb, h b hb⟩
    obtain ⟨b, hb⟩ := hx
    Hint (hidden := true) "`exact ({hu} {a}).2 ⟨{b}, {hb}, {h} {b} {hb}⟩`"
    exact (hu a).2 ⟨b, hb, h b hb⟩

Conclusion "For `x = ∅` the condition `∀ b ∈ x : a ∈ b` is true for *every* `a`. A set of all such `a` would be the set of all sets, and the next level is about that one. This is why the notes carve from `⋃ x`: their `⋂ ∅` is simply `∅`."

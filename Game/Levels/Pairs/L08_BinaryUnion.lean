import Game.Metadata
import Game.Levels.Pairs.L07_WhichMember

World "Pairs"
Level 8
Title "The union of two sets"

Introduction "`a ∪ b` isn't an axiom either. The axiom `union' r` joins the members of **one** set `r`. So first pack `a` and `b` into a pair, then take its union: `a ∪ b := ⋃ {a, b}`.

The plan: 1. make the pair, 2. make the union, 3. offer it, 4. check both directions with its rule. One of the two directions is the last level."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- For all $a, b$ there is a set whose elements are those of $a$ and those of $b$. -/
Statement binary_union (a b : V) : ∃ u : V, ∀ z : V, z ∈ u ↔ z ∈ a ∨ z ∈ b := by
  Hint (strict := true) (hidden := true) "`obtain ⟨p, hp⟩ := pair' {a} {b}`"
  obtain ⟨p, hp⟩ := pair' a b
  Hint (strict := true) (hidden := true) "`obtain ⟨u, hu⟩ := union' {p}`"
  obtain ⟨u, hu⟩ := union' p
  Hint (hidden := true) "`refine ⟨{u}, ?_⟩`"
  refine ⟨u, ?_⟩
  Hint (hidden := true) "`intro z`"
  intro z
  Hint (hidden := true) "`rw [{hu} {z}]`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [hu z]
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "Take out the set `y` in the middle."
    Hint (hidden := true) "`rintro ⟨y, hy, hz⟩`"
    Branch
      intro h
      Hint (hidden := true) "`obtain ⟨y, hy, hz⟩ := {h}`"
      obtain ⟨y, hy, hz⟩ := h
    rintro ⟨y, hy, hz⟩
    Hint "Which sets can `{y}` be?"
    Hint (strict := true) (hidden := true) "`rcases ({hp} {y}).1 {hy} with h | h`"
    rcases (hp y).1 hy with h | h
    · Hint "`{y}` is `{a}`. Say so in `{hz}`."
      Hint (hidden := true) "`rw [{h}] at {hz}`"
      rw [h] at hz
      Hint (hidden := true) "`exact Or.inl {hz}`"
      exact Or.inl hz
    · Hint (hidden := true) "`rw [{h}] at {hz}`"
      rw [h] at hz
      Hint (hidden := true) "`exact Or.inr {hz}`"
      exact Or.inr hz
  · Hint (hidden := true) "`rintro (h | h)`"
    Branch
      intro h
      Hint (hidden := true) "`rcases {h} with h | h`"
      rcases h with h | h
    rintro (h | h)
    · Hint "The set in the middle is `{a}`. Why is it in the pair?"
      Hint (hidden := true) "`exact ⟨{a}, ({hp} {a}).2 (Or.inl rfl), {h}⟩`"
      exact ⟨a, (hp a).2 (Or.inl rfl), h⟩
    · Hint (hidden := true) "`exact ⟨{b}, ({hp} {b}).2 (Or.inr rfl), {h}⟩`"
      exact ⟨b, (hp b).2 (Or.inr rfl), h⟩

NewTheorem SchullerZF.union'

import Game.Metadata

World "Axioms"
Level 4
Title "Pairs have no order"

Introduction "Why may we write `{x, y}` without worrying whether it is the same as `{y, x}`? Here `p` is a pair set of `x` and `y`, and `q` is a pair
set of `y` and `x`."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\{x, y\} = \{y, x\}$. -/
Statement pair_symm {x y p q : V} (hp : ∀ z : V, z ∈ p ↔ (z = x ∨ z = y))
    (hq : ∀ z : V, z ∈ q ↔ (z = y ∨ z = x)) : p = q := by
  apply ext'
  intro z
  Hint "`rw [{hp} {z}, {hq} {z}]` replaces both memberships by their conditions."
  rw [hp z, hq z]
  Hint "This is a statement of pure logic now."
  constructor
  · Branch
      intro packed
      Hint (strict := true) "Split `{packed}` into the two possible equalities. Where does each one occur in the goal?"
      Hint (strict := true) (hidden := true) "`rcases {packed} with h | h`"
      rcases packed with h | h
    rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h
  · Branch
      intro packed
      Hint (strict := true) "Split `{packed}` into the two possible equalities. Where does each one occur in the goal?"
      Hint (strict := true) (hidden := true) "`rcases {packed} with h | h`"
      rcases packed with h | h
    rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h

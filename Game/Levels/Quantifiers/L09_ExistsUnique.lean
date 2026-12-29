import Game.Metadata

World "Quantifiers"
Level 9
Title "What makes a witness unique?"

Introduction "A detector fired exactly once. You can exhibit one firing time and prove that any two firing times coincide. Or you can give a time `x` and say the detector fired at `y` precisely when `x = y`.

These are Schuller’s two definitions of uniqueness. In an equivalence `e : A ↔ B`, `e.1` sends a proof of `A` to one of `B`, and `e.2` goes back."

/-- $(\exists x,\ P(x)) \wedge (\forall y\, z,\ P(y) \wedge P(z) \Rightarrow y=z)$ is equivalent to $\exists x,\ \forall y,\ P(y) \Leftrightarrow x=y$. -/
Statement exists_unique_iff {X : Type} (P : X → Prop) :
    ((∃ x, P x) ∧ ∀ y z, P y ∧ P z → y = z) ↔ ∃ x, ∀ y, P y ↔ x = y := by
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "Separate the witness from the rule that compares two successes."
    Hint (hidden := true) "`rintro ⟨⟨x, hx⟩, hu⟩`"
    Branch
      intro packed
      Hint (strict := true) "Unpack the two parts of `{packed}`. The first part itself contains a witness and evidence about it."
      Hint (strict := true) (hidden := true) "`obtain ⟨⟨x, hx⟩, hu⟩ := {packed}`"
      obtain ⟨⟨x, hx⟩, hu⟩ := packed
    rintro ⟨⟨x, hx⟩, hu⟩
    Hint (hidden := true) "`refine ⟨{x}, ?_⟩`"
    refine ⟨x, ?_⟩
    Hint (hidden := true) "`intro y`"
    intro y
    Hint (hidden := true) "`constructor`"
    constructor
    · Hint (hidden := true) "`intro hy`"
      intro hy
      Hint "Which rule compares two successful candidates?"
      Hint (hidden := true) "`exact {hu} {x} {y} ⟨{hx}, {hy}⟩`"
      exact hu x y ⟨hx, hy⟩
    · Hint "An equation allows you to replace one name by the other. The pattern `rintro rfl` uses it immediately."
      Hint (hidden := true) "`rintro rfl` and then `exact {hx}`."
      Branch
        intro packed
        Hint (strict := true) "Use the equality in `{packed}` to identify the two candidates."
        Hint (strict := true) (hidden := true) "`rcases {packed} with rfl`"
        rcases packed with rfl
      rintro rfl
      exact hx
  · Hint (hidden := true) "`rintro ⟨x, hx⟩`"
    Branch
      intro packed
      Hint (strict := true) "Unpack `{packed}` to name the candidate and the rule that characterises it."
      Hint (strict := true) (hidden := true) "`obtain ⟨x, hx⟩ := {packed}`"
      obtain ⟨x, hx⟩ := packed
    rintro ⟨x, hx⟩
    Hint "The goal asks separately for existence and uniqueness."
    Hint (hidden := true) "`constructor`"
    constructor
    · Hint (hidden := true) "`refine ⟨{x}, ?_⟩`"
      refine ⟨x, ?_⟩
      Hint "Test the equivalence at its own witness. Which direction accepts a proof of reflexivity?"
      Hint (hidden := true) "`exact ({hx} {x}).2 rfl`. The projection belongs to the result of the function call."
      exact (hx x).2 rfl
    · Hint (hidden := true) "`rintro y z ⟨hy, hz⟩`"
      Branch
        intro y z packed
        Hint (strict := true) "Unpack `{packed}` to get a success for each candidate. Compare them with the same witness."
        Hint (strict := true) (hidden := true) "`obtain ⟨hy, hz⟩ := {packed}`"
        obtain ⟨hy, hz⟩ := packed
      rintro y z ⟨hy, hz⟩
      Hint "Both successful candidates equal the same witness. Replace each by it."
      Hint (hidden := true) "`rw [← ({hx} {y}).1 {hy}, ← ({hx} {z}).1 {hz}]`"
      rw [← (hx y).1 hy, ← (hx z).1 hz]

Conclusion "Uniqueness alone would permit an empty list of firing times. Existence rules that out. Lean’s `∃! x, P x` packages a witness, its evidence, and a rule identifying every other success with it."

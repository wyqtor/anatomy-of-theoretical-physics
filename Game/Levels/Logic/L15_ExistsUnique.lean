import Game.Metadata

World "Logic"
Level 15
Title "Two ways to say *exactly one*"

Introduction "The notes define `∃! x : P(x)` as existence plus uniqueness, and then mention a shorter version. Prove that both say
the same."

/-- $(\exists x : P(x)) \wedge (\forall y\, \forall z : P(y) \wedge P(z) \Rightarrow y = z)$ is equivalent to
$\exists x : \forall y : P(y) \Leftrightarrow x = y$. -/
Statement exists_unique_iff {X : Type} (P : X → Prop) :
    ((∃ x, P x) ∧ ∀ y z, P y ∧ P z → y = z) ↔ ∃ x, ∀ y, P y ↔ x = y := by
  constructor
  · rintro ⟨⟨x, hx⟩, hu⟩
    Hint "Which element is the only candidate?"
    refine ⟨x, ?_⟩
    intro y
    constructor
    · intro hy
      Hint (hidden := true) "`{hu}` takes two elements, and then a proof that both satisfy `{P}`: `exact {hu} {x} {y} ⟨{hx}, {hy}⟩`."
      exact hu x y ⟨hx, hy⟩
    · Hint "The hypothesis will be an equation `{x} = {y}`. `rintro rfl` uses it at once and replaces one by the other."
      rintro rfl
      exact hx
  · rintro ⟨x, hx⟩
    constructor
    · refine ⟨x, ?_⟩
      Hint "`{hx} {x}` says `{P} {x} ↔ {x} = {x}`. An equivalence `h` has the two directions `h.1` and `h.2`, and `rfl` proves `a = a`."
      Hint (hidden := true) "`exact ({hx} {x}).2 rfl`. The parentheses are needed, because `.2` belongs to the result of `{hx} {x}`, and not to `{x}` alone."
      exact (hx x).2 rfl
    · rintro y z ⟨hy, hz⟩
      Hint "Both `{y}` and `{z}` equal `{x}`. `rw` with `← ({hx} {y}).1 {hy}` replaces `{y}`."
      Hint (hidden := true) "`rw [← ({hx} {y}).1 {hy}, ← ({hx} {z}).1 {hz}]`"
      rw [← (hx y).1 hy, ← (hx z).1 hz]

Conclusion "Lean's own `∃!` is a third variant: `∃! x, P x` unpacks to `⟨x, hx, hu⟩`, where `hu` says that every `y` with `P y`
equals `x`. You will meet it in the next worlds."

NewTactic rfl
NewDefinition rfl

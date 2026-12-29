import Game.Metadata
import Game.Levels.Comprehension.L04_FunRelation

World "Comprehension"
Level 5
Title "Replace the bad ones: the good case"

Introduction "How can *replacing* help you to *throw out* elements? The trick of the notes: take `m = {1, 2, 3, 4}`, keep the even numbers, and send every other number to one fixed even number `w = 2`.

| `x` | even? | replaced by |
|:--|:--|:--|
| 1 | no | 2 |
| 2 | yes | 2 |
| 3 | no | 2 |
| 4 | yes | 4 |

The image is `{2, 4}`. The bad ones are gone.

As a relation: `(P x ∧ x = y) ∨ (¬ P x ∧ w = y)`. Is there exactly one `y` for every `x`? In this level `x` is a good one, so `y` should be `x` itself."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $P(x)$, the only $y$ with $(P(x) \wedge x = y) \vee (\neg P(x) \wedge w = y)$ is $x$. -/
Statement keep_good (P : V → Prop) (w x : V) (hx : P x) :
    ∃! y : V, (P x ∧ x = y) ∨ (¬ P x ∧ w = y) := by
  Hint "Offer `{x}`, and leave holes for the two reasons."
  Hint (hidden := true) "`refine ⟨{x}, ?_, ?_⟩`"
  Branch
    refine ⟨x, Or.inl ⟨hx, rfl⟩, ?_⟩
  refine ⟨x, ?_, ?_⟩
  · Hint "The left side is true."
    Hint (hidden := true) "`left`, then `exact ⟨{hx}, rfl⟩`"
    left
    Hint (hidden := true) "`exact ⟨{hx}, rfl⟩`"
    exact ⟨hx, rfl⟩
  · Hint "Take another `y` and look at both reasons it could have."
    Hint (hidden := true) "`rintro y (h | h)`"
    Branch
      Branch
        intro y
        Hint (hidden := true) "`intro h`"
        intro h
      intro y h
      Hint (hidden := true) "`rcases {h} with h | h`"
      rcases h with h | h
    rintro y (h | h)
    · Hint "`{h}.2` is the equation you need, the wrong way round."
      Hint (hidden := true) "`exact {h}.2.symm`"
      exact h.2.symm
    · Hint "`{h}.1` says that `{x}` is a bad one."
      Hint (hidden := true) "`exact absurd {hx} {h}.1`"
      exact absurd hx h.1

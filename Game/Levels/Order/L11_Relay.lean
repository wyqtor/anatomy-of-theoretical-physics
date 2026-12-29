import Game.Metadata
import Game.Levels.Order.L10_Collecting

World "Order"
Level 11
Title "Boss · The detector array"

Introduction "Every detector `x` has a channel `y` that carries a test pulse (`T x y`) or a real signal (`S x y`). The test generator is switched off, so no channel carries a test pulse.

Assign to every detector a channel with a real signal."

/-- If $\forall x,\ \exists y,\ T(x,y) \vee S(x,y)$ and $\forall x\,y,\ \neg T(x,y)$, then $\exists f,\ \forall x,\ S(x,f(x))$. -/
Statement logic_detector_array {X Y : Type} (T S : X → Y → Prop)
    (channels : ∀ x, ∃ y, T x y ∨ S x y) (off : ∀ x y, ¬ T x y) :
    ∃ f : X → Y, ∀ x, S x (f x) := by
  Hint (hidden := true) "Collect the choices (level 10). `choose f hf using {channels}`"
  choose f hf using channels
  Hint (hidden := true) "`refine ⟨{f}, ?_⟩`"
  refine ⟨f, ?_⟩
  Hint (hidden := true) "`intro x`"
  intro x
  Hint (strict := true) (hidden := true) "`{hf} {x}` is an *or*. `rcases {hf} {x} with ht | hs`"
  Branch
    have hx := hf x
    Hint (hidden := true) "`rcases {hx} with ht | hs`"
    rcases hx with ht | hs
    · exact absurd ht (off x (f x))
    · exact hs
  Branch
    apply logic_eliminate (T x (f x)) (S x (f x))
    Hint (hidden := true) "`exact ⟨{hf} {x}, {off} {x} ({f} {x})⟩`"
    exact ⟨hf x, off x (f x)⟩
  rcases hf x with ht | hs
  · Hint (hidden := true) "This case can't happen. `exfalso`"
    exfalso
    Hint (hidden := true) "`exact {off} {x} ({f} {x}) {ht}`"
    exact off x (f x) ht
  · Hint (hidden := true) "`exact {hs}`"
    exact hs

Conclusion "This was the silent port again, once for every detector.

From here three roads are open: Lecture 2 with its axioms, *What is a proof?*, and Lecture 3. The quiz can wait until tomorrow, when it does you the most good."

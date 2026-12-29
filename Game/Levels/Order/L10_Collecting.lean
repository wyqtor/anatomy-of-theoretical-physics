import Game.Metadata
import Game.Levels.Order.L09_ExactlyOne

World "Order"
Level 10
Title "A key ring is a function"

Introduction "Suppose every door `x` has some key `y`. Then you can put one key for each door on a ring. That ring is a function `f`, and `f x` opens door `x`.

`choose f hf using h` makes it. From `h : ∀ x, ∃ y, P x y` you get `f` and `hf : ∀ x, P x (f x)`."

/-- If $\forall x,\ \exists y,\ P(x,y)$, there is a function $f$ with $\forall x,\ P(x,f(x))$. -/
Statement collecting {X Y : Type} (P : X → Y → Prop) (h : ∀ x, ∃ y, P x y) :
    ∃ f : X → Y, ∀ x, P x (f x) := by
  Hint (hidden := true) "`choose f hf using {h}`"
  choose f hf using h
  Hint (hidden := true) "`exact ⟨{f}, {hf}⟩`"
  exact ⟨f, hf⟩

Conclusion "This is an application of the axiom of choice. It gives you a function without telling you how to calculate it. You will meet the axiom again at the end of Lecture 2."

NewTactic choose

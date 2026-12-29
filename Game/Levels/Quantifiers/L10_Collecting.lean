import Game.Metadata

World "Quantifiers"
Level 10
Title "A keyring is a function"

Introduction "Every door has some key. Build a keyring indexed by door, so looking up `x` returns a key `f x` with evidence that it works.

`choose f hf using h` turns `h : ∀ x, ∃ y, P x y` into a function `f` and a guarantee `hf : ∀ x, P x (f x)`."

/-- If $\forall x,\ \exists y,\ P(x,y)$, there is a function $f$ with $\forall x,\ P(x,f(x))$. -/
Statement collecting {X Y : Type} (P : X → Y → Prop) (h : ∀ x, ∃ y, P x y) :
    ∃ f : X → Y, ∀ x, P x (f x) := by
  Hint "What is the type of the witness you owe this time?"
  Hint (hidden := true) "`choose f hf using {h}`"
  choose f hf using h
  Hint "The witness and the guarantee are both available."
  Hint (hidden := true) "`exact ⟨{f}, {hf}⟩`"
  exact ⟨f, hf⟩

Conclusion "Each door gets a key, possibly a different one. This is an application of the axiom of choice. It establishes a selection function without necessarily giving an algorithm to compute it. Watch for that distinction in Lecture 2."

NewTactic choose

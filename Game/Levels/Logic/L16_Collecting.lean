import Game.Metadata

World "Logic"
Level 16
Title "Collecting promises"

Introduction "One more tool before you leave this world. Suppose that for every `x` there is some `y` with `P x y`. Then you would like to have a *map* `f` that gives you such a `y`
for each `x`.

`choose f hf using h` turns the hypothesis `h : ∀ x, ∃ y, P x y` into a map `f`, together with `hf : ∀ x, P x (f x)`."

/-- If $\forall x\, \exists y : P(x,y)$, there is a map $f$ with $\forall x : P(x, f(x))$. -/
Statement collecting {X Y : Type} (P : X → Y → Prop) (h : ∀ x, ∃ y, P x y) :
    ∃ f : X → Y, ∀ x, P x (f x) := by
  Hint "`choose f hf using {h}`"
  choose f hf using h
  Hint (hidden := true) "Offer the map together with the proof that it works: `exact ⟨{f}, {hf}⟩`."
  exact ⟨f, hf⟩

Conclusion "That was suspiciously easy. An `x` may have many partners, so who decided which one `f` takes? You have just used the axiom of choice. Lecture 2 will come back to this."

NewTactic choose

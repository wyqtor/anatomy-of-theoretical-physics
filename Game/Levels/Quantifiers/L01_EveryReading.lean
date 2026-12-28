import Game.Metadata

World "Quantifiers"
Level 1
Title "An arbitrary reading"

Introduction "A predicate `P : X → Prop` assigns a proposition to each object. Think of `P x` as “reading `x` passed calibration”.

If `h : ∀ x, P x`, then `h a` proves `P a` for a particular `a`. To **prove** a universal statement, `intro x` gives you an arbitrary object. This time the input is a reading."

/-- If every $x$ satisfies $P$ and $P(x)$ always implies $Q(x)$, every $x$ satisfies $Q$. -/
Statement logic_every {X : Type} (P Q : X → Prop) (h : ∀ x, P x) (step : ∀ x, P x → Q x) : ∀ x, Q x := by
  Hint "What does your proof have to accept as input?"
  Hint (hidden := true) "`intro x`"
  intro x
  Hint "Which rule produces `{Q} {x}`? Specialise it to this reading."
  Hint (hidden := true) "`apply {step} {x}`"
  apply step x
  Hint "Who promised that every reading passed?"
  Hint (hidden := true) "`exact {h} {x}`"
  exact h x

Conclusion "The object `x` was arbitrary, so the argument covers every reading. The entire calculation after introducing it was `step x (h x)`. Notice the two different kinds of input to `step`."

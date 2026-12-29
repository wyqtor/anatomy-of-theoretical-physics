import Game.Metadata

World "Quantifiers"
Level 3
Title "Keep the same witness"

Introduction "At least one sample passed calibration. Every calibrated sample is usable. Show that some sample is usable.

An existential assumption unpacks like a pair. This time its first component is an object and its second is evidence about *that same object*."

/-- $(\exists x,\ P(x)) \Rightarrow (\exists x,\ Q(x))$ given $\forall x,\ P(x) \Rightarrow Q(x)$. -/
Statement logic_carry {X : Type} (P Q : X → Prop) (step : ∀ x, P x → Q x) : (∃ x, P x) → ∃ x, Q x := by
  Hint (hidden := true) "Introduce and unpack in one step with `rintro ⟨a, ha⟩`."
  Branch
    intro packed
    Hint (strict := true) "Unpack `{packed}` to name the sample and the evidence that it passed calibration."
    Hint (strict := true) (hidden := true) "`obtain ⟨a, ha⟩ := {packed}`"
    obtain ⟨a, ha⟩ := packed
  rintro ⟨a, ha⟩
  Hint "Which sample do you have evidence for?"
  Hint (hidden := true) "`refine ⟨{a}, ?_⟩`"
  refine ⟨a, ?_⟩
  Hint (hidden := true) "`exact {step} {a} {ha}`"
  exact step a ha

Conclusion "The sample stayed the same. You changed the evidence attached to it. The single term `⟨a, step a ha⟩` packages the result."

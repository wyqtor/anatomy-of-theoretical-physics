import Game.Metadata
import Game.Levels.Comprehension.L08_SomethingToKeep

World "Comprehension"
Level 9
Title "Restricted comprehension"

Introduction "Put the two cases together. `comprehension_none P m h` and `comprehension_some P m w hwm hw` are waiting."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $m$ is a set and $P$ a predicate, then $\{z \in m \mid P(z)\}$ is a set. -/
Statement comprehension (P : V → Prop) (m : V) : ∃ s : V, ∀ z : V, z ∈ s ↔ (z ∈ m ∧ P z) := by
  Hint "The two cases: does anything in `{m}` have the property?"
  Hint (strict := true) (hidden := true) "`by_cases h : ∃ w : V, w ∈ {m} ∧ {P} w`"
  Branch
    refine ⟨m, ?_⟩
    Hint (strict := true) "Keeping all of `{m}` would only be right if everything in it had the property. Press *Retry*."
  by_cases h : ∃ w : V, w ∈ m ∧ P w
  · Hint (hidden := true) "`obtain ⟨w, hwm, hw⟩ := {h}`"
    obtain ⟨w, hwm, hw⟩ := h
    Hint (hidden := true) "`exact comprehension_some {P} {m} {w} {hwm} {hw}`"
    exact comprehension_some P m w hwm hw
  · Hint (hidden := true) "`exact comprehension_none {P} {m} {h}`"
    exact comprehension_none P m h

Conclusion "From now on, `comprehension P m` is yours: *the elements of `m` with property `P` form a set*. The word *restricted* is the point. You need the `m`."

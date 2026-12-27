import Game.Metadata

World "Maps"
Level 12
Title "Every infinite set has a hotel"

Introduction "Now the converse, which the notes use silently: if `A` cannot be numbered `1, …, N`, then Hilbert's trick works in `A`.

`Infinite.natEmbedding A` picks out a sequence `e 0, e 1, e 2, …` of different elements of `A`. Move the guests in these rooms up by one, and leave everybody
else alone."

/-- If $A$ is not finite, there is an injective map $\varphi : A \to A$ that is not surjective. -/
Statement infinite_hotel {A : Type} [Infinite A] :
    ∃ φ : A → A, Function.Injective φ ∧ ¬ Function.Surjective φ := by
  Hint "`have e := Infinite.natEmbedding A` is the sequence. That its elements are different is `e.injective`."
  Branch
    refine ⟨id, ?_⟩
    Hint (strict := true) "The identity hits every room. That will defeat the last condition. Retry `refine` and shift the guests in an embedded copy of the natural numbers."
  have e := Infinite.natEmbedding A
  have he := e.injective
  Hint "Say what `φ a` should be as a condition on `b`, and show that such a `b` always exists. In the first case `a` is one of the `{e} n`, in the second it is
  not."
  Hint (hidden := true) "`have h : ∀ a, ∃ b, (∃ n, {e} n = a ∧ b = {e} (n + 1)) ∨ ((∀ n, {e} n ≠ a) ∧ b = a) := by` and then the proof, indented on the next lines."
  have h : ∀ a, ∃ b, (∃ n, e n = a ∧ b = e (n + 1)) ∨ ((∀ n, e n ≠ a) ∧ b = a) := by
    intro a
    by_cases ha : ∃ n, e n = a
    · obtain ⟨n, hn⟩ := ha
      exact ⟨e (n + 1), Or.inl ⟨n, hn, rfl⟩⟩
    · exact ⟨a, Or.inr ⟨fun n hn => ha ⟨n, hn⟩, rfl⟩⟩
  choose φ hφ using h
  refine ⟨φ, ?_, ?_⟩
  · Hint "Injective: two elements, two cases each."
    intro a a' haa
    rcases hφ a with ⟨n, hn, hn'⟩ | ⟨hn, hn'⟩
    · rcases hφ a' with ⟨m, hm, hm'⟩ | ⟨hm, hm'⟩
      · Hint "`{e} ({n} + 1) = {e} ({m} + 1)`. What does `{he}` make of that?"
        have k := he (hn'.symm.trans (haa.trans hm'))
        simp at k
        rw [← hn, ← hm, k]
      · exact absurd (hn'.symm.trans (haa.trans hm')) (hm (n + 1))
    · rcases hφ a' with ⟨m, hm, hm'⟩ | ⟨hm, hm'⟩
      · exact absurd (hm'.symm.trans (haa.symm.trans hn')) (hn (m + 1))
      · exact hn'.symm.trans (haa.trans hm')
  · Hint "Not surjective: which room is free now?"
    intro hs
    obtain ⟨a, ha⟩ := hs (e 0)
    rcases hφ a with ⟨n, hn, hn'⟩ | ⟨hn, hn'⟩
    · have k := he (hn'.symm.trans ha)
      simp at k
    · exact hn 0 (ha.symm.trans hn')

Conclusion "So Schuller's *infinite* and Lean's `Infinite` mean the same. A bit of choice went into finding the sequence `e`."

NewTheorem Infinite.natEmbedding

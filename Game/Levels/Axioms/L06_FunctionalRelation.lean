import Game.Metadata

World "Axioms"
Level 6
Title "Replace the bad ones"

Introduction "The next two levels derive the *principle of restricted comprehension* from the axiom of replacement. The notes say: stare at the
definitions for a while. Let us stare at an example instead.

Take `m = {1, 2, 3, 4}`, let `P` be *is even*, and let `w = 2` be one element with `P`. Leave every element with `P` where it is, and
send every other element to `w`: `1 ↦ 2, 2 ↦ 2, 3 ↦ 2, 4 ↦ 4`. The image is `{2, 4}`, exactly the elements with `P`.

First check that this recipe is a *functional* relation: every `x` is related to exactly one `y`."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- The relation $R(x,y) := (P(x) \wedge x = y) \vee (\neg P(x) \wedge w = y)$ is functional. -/
Statement keep_or_send (P : V → Prop) (w : V) :
    ∀ x : V, ∃! y : V, (P x ∧ x = y) ∨ (¬ P x ∧ w = y) := by
  intro x
  Hint "Where `{x}` goes depends on whether `{P} {x}` holds."
  by_cases hx : P x
  · Hint "Supply the value, the reason why it is related to `{x}`, and leave uniqueness for later: `refine ⟨_, Or.inl ⟨_, _⟩, ?_⟩`."
    refine ⟨x, Or.inl ⟨hx, rfl⟩, ?_⟩
    Hint "`rintro y (⟨-, h⟩ | ⟨h, -⟩)` takes another candidate `y` and the two reasons it might have."
    Branch
      intro y packed
      Hint (strict := true) "Split `{packed}` according to whether the input passed the test. Keep the equality in the first case and the conflicting test result in the second."
      Hint (strict := true) (hidden := true) "`rcases {packed} with ⟨-, h⟩ | ⟨h, -⟩`"
      rcases packed with ⟨-, h⟩ | ⟨h, -⟩
    rintro y (⟨-, h⟩ | ⟨h, -⟩)
    · Hint "`{h}` is the equation you need, the wrong way round. `h.symm` turns an equation `h` around."
      exact h.symm
    · exact absurd hx h
  · Branch
      refine ⟨x, ?_, ?_⟩
      Hint (strict := true) "The test failed. Keeping the input would require it to equal the fallback, which is not guaranteed. Retry `refine` and use the fallback."
    refine ⟨w, Or.inr ⟨hx, rfl⟩, ?_⟩
    Branch
      intro y packed
      Hint (strict := true) "Split `{packed}` into the two ways to produce this output. Keep the conflicting test result or the fallback equality."
      Hint (strict := true) (hidden := true) "`rcases {packed} with ⟨h, -⟩ | ⟨-, h⟩`"
      rcases packed with ⟨h, -⟩ | ⟨-, h⟩
    rintro y (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h hx
    · exact h.symm

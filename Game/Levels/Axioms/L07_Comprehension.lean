import Game.Metadata
import Game.Levels.Axioms.L06_FunctionalRelation

World "Axioms"
Level 7
Title "Restricted comprehension"

Introduction "The axiom of replacement: if `R` is a functional relation and `m` is a set, then the image of `m` under `R` is a set.

Your recipe from the last level needs an element `w ∈ m` with `P w` to send the others to. What if there is none?"

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $m$ is a set and $P$ a predicate, then $\{z \in m \mid P(z)\}$ is a set. -/
Statement comprehension (P : V → Prop) (m : V) : ∃ s : V, ∀ z : V, z ∈ s ↔ (z ∈ m ∧ P z) := by
  Hint "The two cases of the notes: `by_cases h : ∃ w : V, w ∈ {m} ∧ {P} w`."
  Branch
    refine ⟨m, ?_⟩
    Hint (strict := true) "Keeping the whole set would require every member to pass the test. Retry `refine`. Ask first whether even one member passes."
  by_cases h : ∃ w : V, w ∈ m ∧ P w
  · obtain ⟨w, hwm, hw⟩ := h
    Hint "Apply replacement to the relation of the last level. Its proof of being functional is `keep_or_send {P} {w}`."
    Hint (hidden := true) "`obtain ⟨s, hs⟩ := replacement' (fun x y => ({P} x ∧ x = y) ∨ (¬ {P} x ∧ {w} = y)) (keep_or_send {P} {w}) {m}`"
    obtain ⟨s, hs⟩ := replacement' (fun x y => (P x ∧ x = y) ∨ (¬ P x ∧ w = y)) (keep_or_send P w) m
    refine ⟨s, ?_⟩
    intro z
    rw [hs z]
    constructor
    · Hint "`{z}` is the image of some `x ∈ {m}`. Either `x` was kept, or it was sent to `{w}`."
      Branch
        intro packed
        Hint (strict := true) "Unpack `{packed}` to recover the input and separate the two ways to produce the output."
        Hint (strict := true) (hidden := true) "`obtain ⟨x, hx, ⟨hPx, rfl⟩ | ⟨-, rfl⟩⟩ := {packed}`"
        obtain ⟨x, hx, ⟨hPx, rfl⟩ | ⟨-, rfl⟩⟩ := packed
      rintro ⟨x, hx, ⟨hPx, rfl⟩ | ⟨-, rfl⟩⟩
      · exact ⟨hx, hPx⟩
      · exact ⟨hwm, hw⟩
    · Branch
        intro packed
        Hint (strict := true) "Unpack `{packed}` to see why the input belongs and why it passes the test."
        Hint (strict := true) (hidden := true) "`obtain ⟨hz, hPz⟩ := {packed}`"
        obtain ⟨hz, hPz⟩ := packed
      rintro ⟨hz, hPz⟩
      Hint "Which `x` is sent to `{z}`?"
      exact ⟨z, hz, Or.inl ⟨hPz, rfl⟩⟩
  · Hint "Nothing in `{m}` satisfies `{P}`. Which set should the answer be?"
    obtain ⟨e, he⟩ := empty' V
    refine ⟨e, ?_⟩
    intro z
    constructor
    · intro hz
      exact absurd hz (he z)
    · intro hz
      exact absurd ⟨z, hz⟩ h

Conclusion "From now on, `comprehension P m` is yours. It is the tool you will use most in this world."

NewTheorem SchullerZF.replacement'

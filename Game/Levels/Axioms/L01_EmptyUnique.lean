import Game.Metadata

World "Axioms"
Level 1
Title "Only one empty set"

Introduction "The empty-set axiom only says that *some* set has no elements.
That there is exactly *one* is a theorem, and it is your first one.

In Lean, `∃! e, P e` means: some `e` satisfies `P`, and every `e'` satisfying `P` equals it."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- There is exactly one set with no elements: $\exists!\, e,\ \forall y,\ y \notin e$. -/
Statement empty_unique : ∃! e : V, ∀ y : V, y ∉ e := by
  Hint "An axiom gives you existence. How do you get your hands on the witness inside an `∃`?"
  Hint (hidden := true) "`obtain ⟨e, he⟩ := empty' V`"
  obtain ⟨e, he⟩ := empty' V
  Hint "`{e}` has no elements. `refine ⟨{e}, {he}, ?_⟩` supplies the witness and leaves only uniqueness."
  refine ⟨e, he, ?_⟩
  Hint "Take an arbitrary *other* empty set."
  intro e' he'
  Hint "Which axiom lets you conclude that two sets are equal?"
  Branch
    exfalso
    Hint (strict := true) "Two names for empty sets are perfectly compatible. Retry `exfalso`. Compare membership of an arbitrary element in both sets."
  apply ext'
  Hint "For each `z`, both sides of the `↔` are false. What follows from a false assumption?"
  Hint (hidden := true) "`absurd h ({he'} z)` turns the contradiction between `h : z ∈ {e'}` and `{he'}` into anything."
  intro z
  exact ⟨fun h => absurd h (he' z), fun h => absurd h (he z)⟩

Conclusion "The notes spend seven formal steps on this. Note what you did *not* use: no choice and no excluded middle, only the
empty-set axiom and extensionality. The set you found is called `∅`."

NewTheorem SchullerZF.empty' SchullerZF.ext'
NewDefinition SchullerZF

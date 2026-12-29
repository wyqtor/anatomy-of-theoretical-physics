import Game.Metadata
import Game.Levels.Sets.L04_TwoEmptySets

World "Sets"
Level 5
Title "Boss · Only one empty set"

Introduction "The axiom `empty' V` says: `∃ e : V, ∀ y, y ∉ e`. *Some* set has no elements. That there is exactly **one** is a theorem.

An axiom that says *there is* gives you an object like any other *there-is*:

```
obtain ⟨e, he⟩ := empty' V
```"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- There is exactly one set with no elements: $\exists!\, e,\ \forall y,\ y \notin e$. -/
Statement empty_unique : ∃! e : V, ∀ y : V, y ∉ e := by
  Hint (strict := true) (hidden := true) "`obtain ⟨e, he⟩ := empty' V`"
  obtain ⟨e, he⟩ := empty' V
  Hint (hidden := true) "Exactly one: the object, why it works, why it is the only one (*Order, uniqueness, choice*, level 9). `refine ⟨{e}, {he}, ?_⟩`"
  refine ⟨e, he, ?_⟩
  Hint (hidden := true) "Take any other empty set. `intro e' he'`"
  Branch
    intro e'
    Hint (hidden := true) "`intro he'`"
    intro he'
  intro e' he'
  Hint (hidden := true) "The last level. `exact empty_sets_equal {he'} {he}`"
  Branch
    apply ext'
    Hint (hidden := true) "`intro z`"
    intro z
    Hint (hidden := true) "`constructor`"
    Branch
      exact ⟨fun h => absurd h (he' z), fun h => absurd h (he z)⟩
    constructor
    · intro h
      exact absurd h (he' z)
    · intro h
      exact absurd h (he z)
  exact empty_sets_equal he' he

Conclusion "The notes spend seven formal steps on this. The set you found is called `∅`."

NewTheorem SchullerZF.empty'

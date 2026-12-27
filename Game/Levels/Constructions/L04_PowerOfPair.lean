import Game.Metadata

World "Constructions"
Level 4
Title "The subsets of a pair"

Introduction "The example from the notes: `P({a, b}) = {∅, {a}, {b}, {a, b}}`. In other words, a subset of `{a, b}` is one of these four sets.

How would you decide *which* one, if somebody handed you a subset `c`?"

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $c \subseteq \{a, b\}$, then $c$ is $\emptyset$, $\{a\}$, $\{b\}$ or $\{a, b\}$. -/
Statement subset_pair (a b c : V) (h : c ⊆ Pair a b) :
    c = ∅ ∨ c = Single a ∨ c = Single b ∨ c = Pair a b := by
  Hint "Ask two questions: is `{a} ∈ {c}`? Is `{b} ∈ {c}`? Then there are four cases, one for each set."
  Branch
    left
    Hint (strict := true) "A subset can contain the first element. Emptiness is too strong. Retry `left` and test membership first."
  Branch
    right
    Hint (strict := true) "The empty subset is still possible. Retry `right` and ask whether each element belongs to the subset before choosing a case."
  by_cases ha : a ∈ c
  · by_cases hb : b ∈ c
    · Hint "Both are in, so `{c}` should be the pair. `right` three times gets you there, or in one step:
      `refine Or.inr (Or.inr (Or.inr (ext' _ _ ?_)))`"
      refine Or.inr (Or.inr (Or.inr (ext' _ _ ?_)))
      intro z
      Hint "One direction is `{h}`. For the other, `mem_Pair.1` tells you which two values `{z}` can have."
      refine ⟨h z, ?_⟩
      intro hz
      rcases mem_Pair.1 hz with rfl | rfl
      · exact ha
      · exact hb
    · refine Or.inr (Or.inl (ext' _ _ ?_))
      intro z
      constructor
      · intro hz
        rcases mem_Pair.1 (h z hz) with e | rfl
        · exact mem_Single.2 e
        · Hint "Here `{z}` is the element that is *not* in `{c}`."
          exact absurd hz hb
      · intro hz
        rw [mem_Single.1 hz]
        exact ha
  · by_cases hb : b ∈ c
    · refine Or.inr (Or.inr (Or.inl (ext' _ _ ?_)))
      intro z
      constructor
      · intro hz
        rcases mem_Pair.1 (h z hz) with rfl | e
        · exact absurd hz ha
        · exact mem_Single.2 e
      · intro hz
        rw [mem_Single.1 hz]
        exact hb
    · refine Or.inl (ext' _ _ ?_)
      intro z
      constructor
      · intro hz
        rcases mem_Pair.1 (h z hz) with rfl | rfl
        · exact absurd hz ha
        · exact absurd hz hb
      · intro hz
        exact absurd hz (not_mem_empty z)

Conclusion "Two yes-or-no questions, `2² = 4` subsets. For a set with `N` elements you would ask `N` questions."

NewTheorem SchullerZF.mem_Pair
NewDefinition SchullerZF.Pair

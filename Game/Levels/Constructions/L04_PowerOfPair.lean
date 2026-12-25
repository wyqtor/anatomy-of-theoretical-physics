import Game.Metadata

World "Constructions"
Level 4
Title "The power set of a pair"

Introduction "The example from the notes: `P({a, b}) = {∅, {a}, {b}, {a, b}}`. In other words, a subset of `{a, b}` is one of these four sets.

How would you decide *which* one, if somebody handed you a subset `c`?"

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $c \subseteq \{a, b\}$ if, and only if, $c$ is $\emptyset$, $\{a\}$, $\{b\}$ or $\{a, b\}$. -/
Statement subset_pair (a b c : V) :
    c ⊆ Pair a b ↔ c = ∅ ∨ c = Single a ∨ c = Single b ∨ c = Pair a b := by
  constructor
  · intro h
    Hint "Ask two questions: is `{a} ∈ {c}`? Is `{b} ∈ {c}`? Then there are four cases, one for each set."
    by_cases ha : a ∈ c
    · by_cases hb : b ∈ c
      · right
        right
        right
        apply ext'
        intro z
        Hint "One direction is `{h}`. For the other, `mem_Pair.1` tells you which two values `{z}` can have."
        refine ⟨h z, ?_⟩
        intro hz
        rcases mem_Pair.1 hz with e | e
        · rw [e]
          exact ha
        · rw [e]
          exact hb
      · right
        left
        apply ext'
        intro z
        constructor
        · intro hz
          rcases mem_Pair.1 (h z hz) with e | e
          · exact mem_Single.2 e
          · Hint "`{z}` would be `{b}`. But `{b} ∉ {c}`."
            rw [e] at hz
            exact absurd hz hb
        · intro hz
          rw [mem_Single.1 hz]
          exact ha
    · by_cases hb : b ∈ c
      · right
        right
        left
        apply ext'
        intro z
        constructor
        · intro hz
          rcases mem_Pair.1 (h z hz) with e | e
          · rw [e] at hz
            exact absurd hz ha
          · exact mem_Single.2 e
        · intro hz
          rw [mem_Single.1 hz]
          exact hb
      · left
        apply ext'
        intro z
        constructor
        · intro hz
          rcases mem_Pair.1 (h z hz) with e | e
          · rw [e] at hz
            exact absurd hz ha
          · rw [e] at hz
            exact absurd hz hb
        · intro hz
          exact absurd hz (not_mem_empty z)
  · Hint "The other direction: four cases again, and in each the set `c` is known. `rintro (e | e | e | e) z hz` sets them up."
    rintro (e | e | e | e) z hz
    · rw [e] at hz
      exact absurd hz (not_mem_empty z)
    · rw [e] at hz
      exact mem_Pair.2 (Or.inl (mem_Single.1 hz))
    · rw [e] at hz
      exact mem_Pair.2 (Or.inr (mem_Single.1 hz))
    · rw [e] at hz
      exact hz

Conclusion "Two yes-or-no questions, `2² = 4` subsets. For a set with `N` elements you would ask `N` questions."

NewTheorem SchullerZF.mem_Pair
NewDefinition SchullerZF.Pair

import Game.Metadata
import Game.Levels.PowerSets.L06_WholePair

World "PowerSets"
Level 7
Title "The subsets of a singleton"

Introduction "Somebody hands you a subset `c` of `{a}`. What can it be? One question decides: is `a` in `c`?

`by_cases ha : a ∈ c` asks it. In each case one of your theorems recognises the set. `?_` stands for the proof that you still owe:

```
-- hx : x ∈ d   ⊢ d = Single x
refine eq_single hx ?_
-- ⊢ ∀ z, z ∈ d → z = x

-- ⊢ d = ∅
refine empty_sets_equal ?_ not_mem_empty
-- ⊢ ∀ y, y ∉ d
```"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $c \subseteq \{a\}$, then $c = \emptyset$ or $c = \{a\}$. -/
Statement (a c : V) (h : c ⊆ Single a) : c = ∅ ∨ c = Single a := by
  Hint (strict := true) "Ask the question first."
  Hint (strict := true) (hidden := true) "`by_cases ha : {a} ∈ {c}`"
  Branch
    left
    Hint (strict := true) "Too early. `{c}` could contain `{a}`. Press *Retry* and ask first."
  Branch
    right
    Hint (strict := true) "Too early. `{c}` could be empty. Press *Retry* and ask first."
  by_cases ha : a ∈ c
  · Hint "`{a}` is in. So which side is it?"
    Hint (hidden := true) "`right`, then `refine eq_single {ha} ?_`"
    right
    Hint (hidden := true) "`refine eq_single {ha} ?_`"
    refine eq_single ha ?_
    Hint (hidden := true) "`intro z hz`"
    Branch
      intro z
      Hint (hidden := true) "`intro hz`"
      intro hz
    intro z hz
    Hint "`{h} {z} {hz}` says `{z} ∈ Single {a}`."
    Hint (hidden := true) "`exact mem_Single.1 ({h} {z} {hz})`"
    exact mem_Single.1 (h z hz)
  · Hint "`{a}` is not in, and nothing else can be."
    Hint (hidden := true) "`left`, then `refine empty_sets_equal ?_ not_mem_empty`"
    left
    Hint (hidden := true) "`refine empty_sets_equal ?_ not_mem_empty`"
    Branch
      apply ext'
      Hint "This works too, but the theorem from the introduction is shorter. Press *Retry* and try `refine empty_sets_equal ?_ not_mem_empty`."
    refine empty_sets_equal ?_ not_mem_empty
    Hint (hidden := true) "`z ∉ {c}` is a *not*. Assume that `z` is in: `intro z hz`"
    Branch
      intro z
      Hint (hidden := true) "`intro hz`"
      intro hz
    intro z hz
    Hint (strict := true) "Then `{z}` would be `{a}`."
    Hint (strict := true) (hidden := true) "`have e := mem_Single.1 ({h} {z} {hz})`"
    Branch
      apply ha
      Hint (strict := true) (hidden := true) "`have e := mem_Single.1 ({h} {z} {hz})`"
      have e := mem_Single.1 (h z hz)
      Hint (hidden := true) "`rw [{e}] at {hz}`"
      Branch
        rw [← e]
        Hint (hidden := true) "`exact {hz}`"
        exact hz
      rw [e] at hz
      Hint (hidden := true) "`exact {hz}`"
      exact hz
    Branch
      rw [mem_Single.1 (h z hz)] at hz
      Hint (hidden := true) "`exact {ha} {hz}`"
      exact ha hz
    have e := mem_Single.1 (h z hz)
    Hint (hidden := true) "`rw [{e}] at {hz}`"
    rw [e] at hz
    Hint (hidden := true) "`exact {ha} {hz}`"
    Branch
      exact absurd hz ha
    exact ha hz

Conclusion "One question, two answers: `P({a}) = {∅, {a}}`. A pair will take two questions."

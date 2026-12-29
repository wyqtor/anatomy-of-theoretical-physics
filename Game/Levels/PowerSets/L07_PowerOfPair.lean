import Game.Metadata
import Game.Levels.PowerSets.L06_WholePair

World "PowerSets"
Level 7
Title "Boss · The subsets of a pair"

Introduction "Somebody hands you a subset `c` of `{a, b}`. Which of the four is it? You can find out with two questions.

`empty_sets_equal`, `eq_single` and `eq_pair` recognise the answer. Use `refine … ?_` where one of them needs a proof that you don't have yet."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $c \subseteq \{a, b\}$, then $c$ is $\emptyset$, $\{a\}$, $\{b\}$ or $\{a, b\}$. -/
Statement subset_pair (a b c : V) (h : c ⊆ Pair a b) :
    c = ∅ ∨ c = Single a ∨ c = Single b ∨ c = Pair a b := by
  Hint (strict := true) (hidden := true) "The questions are: is `{a}` in it, is `{b}` in it? `by_cases ha : {a} ∈ {c}`"
  Branch
    left
    Hint (strict := true) "Too early. `{c}` could contain `{a}`. Press *Retry* and ask first."
  Branch
    right
    Hint (strict := true) "Too early. `{c}` could be empty. Press *Retry* and ask first."
  by_cases ha : a ∈ c
  · Hint (strict := true) (hidden := true) "`by_cases hb : {b} ∈ {c}`"
    by_cases hb : b ∈ c
    · Hint (hidden := true) "Both are in: it is the pair (level 6). `exact Or.inr (Or.inr (Or.inr (eq_pair {h} {ha} {hb})))`"
      Branch
        right
        right
        right
        Hint (hidden := true) "`exact eq_pair {h} {ha} {hb}`"
        exact eq_pair h ha hb
      exact Or.inr (Or.inr (Or.inr (eq_pair h ha hb)))
    · Hint (hidden := true) "Only `{a}` is in (level 5). `right`, `left`, then `refine eq_single {ha} ?_`"
      right
      Hint (hidden := true) "`left`"
      left
      Hint (hidden := true) "`refine eq_single {ha} ?_`"
      refine eq_single ha ?_
      Hint (hidden := true) "`intro z hz`"
      Branch
        intro z
        Hint (hidden := true) "`intro hz`"
        intro hz
      intro z hz
      Hint (strict := true) (hidden := true) "`{z}` lies in the pair, because `{c}` is a subset. `rcases mem_Pair.1 ({h} {z} {hz}) with e | e`"
      rcases mem_Pair.1 (h z hz) with e | e
      · Hint (hidden := true) "`exact {e}`"
        exact e
      · Hint (hidden := true) "But `{b}` is not in `{c}`. `rw [{e}] at {hz}`"
        rw [e] at hz
        Hint (hidden := true) "`exact absurd {hz} {hb}`"
        exact absurd hz hb
  · Hint (strict := true) (hidden := true) "`by_cases hb : {b} ∈ {c}`"
    by_cases hb : b ∈ c
    · Hint (hidden := true) "Only `{b}` is in. `right`, `right`, `left`, then `refine eq_single {hb} ?_`"
      right
      Hint (hidden := true) "`right`, `left`, then `refine eq_single {hb} ?_`"
      right
      Hint (hidden := true) "`left`"
      left
      Hint (hidden := true) "`refine eq_single {hb} ?_`"
      refine eq_single hb ?_
      Hint (hidden := true) "`intro z hz`"
      Branch
        intro z
        Hint (hidden := true) "`intro hz`"
        intro hz
      intro z hz
      Hint (strict := true) (hidden := true) "`rcases mem_Pair.1 ({h} {z} {hz}) with e | e`"
      rcases mem_Pair.1 (h z hz) with e | e
      · Hint (hidden := true) "But `{a}` is not in `{c}`. `rw [{e}] at {hz}`"
        rw [e] at hz
        Hint (hidden := true) "`exact absurd {hz} {ha}`"
        exact absurd hz ha
      · Hint (hidden := true) "`exact {e}`"
        exact e
    · Hint (hidden := true) "Neither is in, so nothing is. `left`"
      left
      Hint (hidden := true) "Two sets without elements are equal. `refine empty_sets_equal ?_ not_mem_empty`"
      refine empty_sets_equal ?_ not_mem_empty
      Hint (hidden := true) "`intro z hz`"
      Branch
        intro z
        Hint (hidden := true) "`intro hz`"
        intro hz
      intro z hz
      Hint (strict := true) (hidden := true) "`rcases mem_Pair.1 ({h} {z} {hz}) with e | e`"
      rcases mem_Pair.1 (h z hz) with e | e
      · Hint (hidden := true) "`rw [{e}] at {hz}`"
        rw [e] at hz
        Hint (hidden := true) "`exact {ha} {hz}`"
        exact ha hz
      · Hint (hidden := true) "`rw [{e}] at {hz}`"
        rw [e] at hz
        Hint (hidden := true) "`exact {hb} {hz}`"
        exact hb hz

Conclusion "Two yes-or-no questions, `2² = 4` subsets. For a set with `N` elements you would ask `N` questions and get `2^N` subsets."

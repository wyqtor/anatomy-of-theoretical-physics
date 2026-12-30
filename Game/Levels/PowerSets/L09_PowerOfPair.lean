import Game.Metadata
import Game.Levels.PowerSets.L08_OneInOneOut

World "PowerSets"
Level 9
Title "Boss · The subsets of a pair"

Introduction "Somebody hands you a subset `c` of `{a, b}`. Which of the four is it? Two questions decide: is `a` in it, is `b` in it?

That gives four cases. You have done two of them already (levels 6 and 8). The other two are like something you have done."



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
    · Hint (hidden := true) "Only `{a}` is in (level 8). `exact Or.inr (Or.inl (eq_single_left {h} {ha} {hb}))`"
      Branch
        right
        Hint (hidden := true) "`left`"
        left
        Hint (hidden := true) "`exact eq_single_left {h} {ha} {hb}`"
        Branch
          refine eq_single ha ?_
          Hint (hidden := true) "`intro z hz`"
          intro z hz
          Hint (strict := true) (hidden := true) "`{z}` lies in the pair, because `{c}` is a subset. `rcases mem_Pair.1 ({h} {z} {hz}) with e | e`"
          rcases mem_Pair.1 (h z hz) with e | e
          · Hint (hidden := true) "`exact {e}`"
            exact e
          Hint (hidden := true) "But `{b}` is not in `{c}`. `rw [{e}] at {hz}`"
          rw [e] at hz
          Hint (hidden := true) "`exact absurd {hz} {hb}`"
          exact absurd hz hb
        exact eq_single_left h ha hb
      exact Or.inr (Or.inl (eq_single_left h ha hb))
  · Hint (strict := true) (hidden := true) "`by_cases hb : {b} ∈ {c}`"
    by_cases hb : b ∈ c
    · Hint (hidden := true) "Only `{b}` is in. That is level 8 with the roles swapped, so do its proof again for `{b}`. `right`, `right`, `left`, then `refine eq_single {hb} ?_`"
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
    · Hint (hidden := true) "Neither is in, so nothing is (level 7). `left`"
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
        Branch
          apply ha
          Hint (hidden := true) "`exact {hz}`"
          exact hz
        exact ha hz
      · Hint (hidden := true) "`rw [{e}] at {hz}`"
        rw [e] at hz
        Hint (hidden := true) "`exact {hb} {hz}`"
        Branch
          apply hb
          Hint (hidden := true) "`exact {hz}`"
          exact hz
        exact hb hz

Conclusion "Two yes-or-no questions, so at most `2² = 4` subsets.

Are there exactly four? Only if `a ≠ b`. If `a = b`, both questions always get the same answer. Then `{a, b}` is just `{a}`, and it has two subsets: `∅` and `{a}`.

In the same way, a set with `N` *different* elements has `2^N` subsets."

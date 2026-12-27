import Game.Metadata
import Game.Levels.Axioms

World "Constructions"
Level 1
Title "The natural numbers exist"

Introduction "From here on, sets have names: `∅`, `Pair x y` for `{x, y}`, `Single x` for `{x}`, `BigUnion x` for `⋃ x` and `Power x` for `P(x)`. Each comes
with a lemma that says what its elements are, such as `mem_Single : z ∈ Single x ↔ z = x`.

The axiom of infinity gives a set that contains `∅`, and with every `y` also `{y}`. Call such a set *inductive*. The notes conclude that this
set *is* `{∅, {∅}, {{∅}}, …}`. But an inductive set may contain extra elements that nobody asked for. The honest `ℕ` is the *smallest* one."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- There is an inductive set that is contained in every inductive set. -/
Statement naturals_exist : ∃ N : V, IsInductive N ∧ ∀ J : V, IsInductive J → N ⊆ J := by
  Hint "Start with any inductive set: `obtain ⟨I, hI⟩ := infinity' V`."
  obtain ⟨I, hI⟩ := infinity' V
  Hint "Now throw out the extra elements. Which elements of `{I}` are *not* extra?"
  Hint (hidden := true) "Those that lie in every inductive set: `obtain ⟨N, hN⟩ := comprehension (fun n => ∀ J : V, IsInductive J → n ∈ J) {I}`."
  Branch
    refine ⟨I, hI, ?_⟩
    Hint (strict := true) "Infinity gives an inductive set, with no promise of minimality. Retry `refine` and keep only elements forced to belong to every inductive set."
  obtain ⟨N, hN⟩ := comprehension (fun n => ∀ J : V, IsInductive J → n ∈ J) I
  Hint "`IsInductive {N}` has two parts, so there are three things to prove: `refine ⟨{N}, ⟨?_, ?_⟩, ?_⟩`."
  refine ⟨N, ⟨?_, ?_⟩, ?_⟩
  · rw [hN]
    Hint "For an inductive `J`, the proof `hJ : IsInductive J` has the parts `hJ.1 : ∅ ∈ J` and `hJ.2`."
    exact ⟨hI.1, fun J hJ => hJ.1⟩
  · intro y hy
    rw [hN] at hy
    rw [hN]
    exact ⟨hI.2 y hy.1, fun J hJ => hJ.2 y (hy.2 J hJ)⟩
  · intro J hJ n hn
    rw [hN] at hn
    exact hn.2 J hJ

Conclusion "Two smallest sets are contained in each other, so `ℕ` is unique. And `N ⊆ J` for every inductive `J` is nothing but the principle of induction."

NewTheorem SchullerZF.infinity'
NewDefinition SchullerZF.IsInductive

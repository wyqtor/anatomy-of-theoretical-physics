import Game.Metadata
import Game.Levels.Infinity.L05_InAll

World "Infinity"
Level 6
Title "Boss · The natural numbers exist"

Introduction "The notes conclude that the set from the axiom of infinity *is* `{∅, {∅}, {{∅}}, …}`. But it might contain extra elements. The honest `ℕ` is the **smallest** inductive set: the elements that lie in *every* inductive set.

The axiom is `infinity' V`, and it says `∃ I, IsInductive I`. Carve `N` out of `I`, so that it has the rule from the last level. Three things are left to prove, and you have just done the longest one."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- There is an inductive set that is contained in every inductive set. -/
Statement naturals_exist : ∃ N : V, IsInductive N ∧ ∀ J : V, IsInductive J → N ⊆ J := by
  Hint (strict := true) (hidden := true) "`obtain ⟨I, hI⟩ := infinity' V`"
  obtain ⟨I, hI⟩ := infinity' V
  Branch
    refine ⟨I, hI, ?_⟩
    Hint (strict := true) "`{I}` may have extra elements. Press *Retry* and keep only what lies in every inductive set."
  Hint (strict := true) (hidden := true) "Carve out what lies in every inductive set. `obtain ⟨N, hN⟩ := comprehension (fun n => ∀ J : V, IsInductive J → n ∈ J) {I}`"
  obtain ⟨N, hN⟩ := comprehension (fun n => ∀ J : V, IsInductive J → n ∈ J) I
  Hint (hidden := true) "Inductive has two parts, so there are three things to prove. `refine ⟨{N}, ⟨?_, ?_⟩, ?_⟩`"
  Branch
    refine ⟨N, ?_, ?_⟩
    · Hint (hidden := true) "`constructor`"
      constructor
      · rw [hN]
        exact ⟨hI.1, fun J hJ => hJ.1⟩
      · intro y hy
        rw [hN] at hy
        rw [hN]
        exact ⟨hI.2 y hy.1, fun J hJ => hJ.2 y (hy.2 J hJ)⟩
    · intro J hJ n hn
      rw [hN] at hn
      exact hn.2 J hJ
  refine ⟨N, ⟨?_, ?_⟩, ?_⟩
  · Hint (hidden := true) "`rw [{hN}]`"
    rw [hN]
    Hint (hidden := true) "`refine ⟨{hI}.1, ?_⟩`"
    Branch
      exact ⟨hI.1, fun J hJ => hJ.1⟩
    refine ⟨hI.1, ?_⟩
    Hint (hidden := true) "`intro J hJ`"
    Branch
      intro J
      Hint (hidden := true) "`intro hJ`"
      intro hJ
    intro J hJ
    Hint (hidden := true) "`exact {hJ}.1`"
    exact hJ.1
  · Hint (hidden := true) "`intro y hy`"
    Branch
      intro y
      Hint (hidden := true) "`intro hy`"
      intro hy
    intro y hy
    Hint (hidden := true) "`rw [{hN}] at {hy}`, then `rw [{hN}]`"
    rw [hN] at hy
    Hint (hidden := true) "`rw [{hN}]`"
    rw [hN]
    Hint (hidden := true) "`{hy}.1` says that `{y}` lies in `{I}`. `refine ⟨{hI}.2 {y} {hy}.1, ?_⟩`"
    Branch
      exact ⟨hI.2 y hy.1, fun J hJ => hJ.2 y (hy.2 J hJ)⟩
    refine ⟨hI.2 y hy.1, ?_⟩
    Hint (hidden := true) "`intro J hJ`"
    Branch
      intro J
      Hint (hidden := true) "`intro hJ`"
      intro hJ
    intro J hJ
    Hint (hidden := true) "`{y}` lies in `{J}`, because `{hy}.2` says so for every inductive set. Then take a step. `exact {hJ}.2 {y} ({hy}.2 {J} {hJ})`"
    exact hJ.2 y (hy.2 J hJ)
  · Hint (hidden := true) "`intro J hJ n hn`"
    Branch
      intro J
      Hint (hidden := true) "`intro hJ n hn`"
      intro hJ
      Hint (hidden := true) "`intro n hn`"
      intro n
      Hint (hidden := true) "`intro hn`"
      intro hn
    intro J hJ n hn
    Hint (hidden := true) "`rw [{hN}] at {hn}`"
    rw [hN] at hn
    Hint (hidden := true) "`exact {hn}.2 {J} {hJ}`"
    exact hn.2 J hJ

Conclusion "Two smallest sets are contained in each other, so `ℕ` is unique. And `N ⊆ J` for every inductive `J` is nothing but the principle of induction."

NewTheorem SchullerZF.infinity'

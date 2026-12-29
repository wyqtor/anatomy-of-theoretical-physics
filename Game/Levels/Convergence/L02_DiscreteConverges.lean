import Game.Metadata

World "Convergence"
Level 2
Title "Only constants converge"

Introduction "The other extreme. In the discrete topology *every* set is open. Which one is the hardest for a sequence that wants to converge against `a`?"

open Schuller Set

/-- In the discrete topology, a sequence converges to $a$ exactly if it is definitely constant with value $a$. -/
Statement discrete_converges {M : Type} (q : ℕ → M) (a : M) :
    ConvergesTo (univ : Set (Set M)) q a ↔ ∃ N, ∀ n > N, q n = a := by
  constructor
  · intro h
    Hint "Use `{h}` for the smallest open set around `{a}`: `{h} \{{a}} trivial rfl`."
    Branch
      refine ⟨0, ?_⟩
      Hint (strict := true) "A convergent sequence may start with a long run of other values. Undo `refine`. Let convergence supply the cutoff by testing the singleton of the limit."
    exact h {a} trivial rfl
  · Branch
      intro packed
      Hint (strict := true) "Unpack `{packed}` to name the cutoff and its guarantee for all later terms."
      Hint (strict := true) (hidden := true) "`obtain ⟨N, hN⟩ := {packed}`"
      obtain ⟨N, hN⟩ := packed
      Hint (strict := true) "Now take any open set containing the limit."
      Hint (strict := true) (hidden := true) "`intro U hU ha`"
      intro U hU ha
    Branch
      intro packed U hU ha
      Hint (strict := true) "Unpack `{packed}` to name the cutoff and its guarantee for all later terms."
      Hint (strict := true) (hidden := true) "`obtain ⟨N, hN⟩ := {packed}`"
      obtain ⟨N, hN⟩ := packed
    rintro ⟨N, hN⟩ U hU ha
    refine ⟨N, ?_⟩
    intro n hn
    rw [hN n hn]
    exact ha

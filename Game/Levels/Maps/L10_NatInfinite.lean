import Game.Metadata

World "Maps"
Level 10
Title "ℕ is infinite"

Introduction "Schuller calls a set `A` *infinite* if it can be put in bijection with a *proper* subset of itself. No counting, no *it never ends*.

Find such a subset `B` of `ℕ`, and a bijection `φ` from `ℕ` to `B`. (Think of Hilbert's hotel, where one more guest arrives.)"

/-- There are a proper subset $B \subset \mathbb N$ and a bijection $\varphi : \mathbb N \to B$. -/
Statement nat_infinite : ∃ B : Set ℕ, B ≠ Set.univ ∧ ∃ φ : ℕ → ℕ,
    (∀ n, φ n ∈ B) ∧ Function.Injective φ ∧ ∀ b ∈ B, ∃ n, φ n = b := by
  Hint "Everybody moves up by one room. Which room becomes free?"
  Hint (hidden := true) "`refine ⟨\{n | n ≠ 0}, ?_, fun n => n + 1, ?_, ?_, ?_⟩`"
  Branch
    refine ⟨Set.univ, ?_⟩
    Hint (strict := true) "That leaves no vacant room. You would need to prove that the whole set differs from itself. Undo `refine` and omit just the room skipped by the shift."
  Branch
    refine ⟨∅, ?_⟩
    Hint (strict := true) "There is nowhere to send even the first guest. Undo `refine` and omit just the room skipped by the shift."
  refine ⟨{n | n ≠ 0}, ?_, fun n => n + 1, ?_, ?_, ?_⟩
  · intro h
    Hint "`0` lies in `Set.univ`, but not in your set. `have h0 : (0 : ℕ) ∈ Set.univ := trivial` is a start."
    have h0 : (0 : ℕ) ∈ Set.univ := trivial
    rw [← h] at h0
    exact h0 rfl
  · intro n
    Hint "The claim is `{n} + 1 ≠ 0`. State it with `have`, and prove it with `omega`, the tactic for linear arithmetic with whole numbers."
    have h : n + 1 ≠ 0 := by omega
    exact h
  · intro a b h
    Hint "`simp at {h}` cancels the `+ 1`."
    simp at h
    exact h
  · intro b hb
    Hint "`{b}` is `0` or `k + 1`: `rcases {b} with _ | k`."
    rcases b with _ | k
    · exact absurd rfl hb
    · exact ⟨k, rfl⟩

NewTactic omega norm_num
NewTheorem trivial

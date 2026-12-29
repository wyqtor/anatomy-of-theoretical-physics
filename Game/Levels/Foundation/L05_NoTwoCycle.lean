import Game.Metadata
import Game.Levels.Foundation.L04_FoundationPair

World "Foundation"
Level 5
Title "No membership loops"

Introduction "Can two sets contain each other, `a ∈ b` and `b ∈ a`? The last level says that one of them has nothing in common with `{a, b}`. Check each of the two cases."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- No two sets contain each other: $\neg(a \in b \wedge b \in a)$. -/
Statement no_two_cycle (a b : V) : ¬ (a ∈ b ∧ b ∈ a) := by
  Hint (hidden := true) "`rintro ⟨hab, hba⟩`"
  Branch
    intro h
    Hint (hidden := true) "`obtain ⟨hab, hba⟩ := {h}`"
    obtain ⟨hab, hba⟩ := h
  rintro ⟨hab, hba⟩
  Hint (strict := true) (hidden := true) "`rcases foundation_pair {a} {b} with h | h`"
  Branch
    obtain ⟨y, hy, hdisj⟩ := foundation' (Pair a b) ⟨a, mem_Pair.2 (Or.inl rfl)⟩
    Hint (hidden := true) "`rcases mem_Pair.1 {hy} with e | e`"
    rcases mem_Pair.1 hy with e | e
    · Hint (hidden := true) "`rw [{e}] at {hdisj}`"
      rw [e] at hdisj
      Hint (hidden := true) "`exact {hdisj} ⟨{b}, {hba}, mem_Pair.2 (Or.inr rfl)⟩`"
      Branch
        apply hdisj
        Hint (hidden := true) "`exact ⟨{b}, {hba}, mem_Pair.2 (Or.inr rfl)⟩`"
        exact ⟨b, hba, mem_Pair.2 (Or.inr rfl)⟩
      exact hdisj ⟨b, hba, mem_Pair.2 (Or.inr rfl)⟩
    · Hint (hidden := true) "`rw [{e}] at {hdisj}`"
      rw [e] at hdisj
      Hint (hidden := true) "`exact {hdisj} ⟨{a}, {hab}, mem_Pair.2 (Or.inl rfl)⟩`"
      exact hdisj ⟨a, hab, mem_Pair.2 (Or.inl rfl)⟩
  rcases foundation_pair a b with h | h
  · Hint "`{h}` says that nothing lies in `{a}` **and** in the pair. Which of your assumptions puts something inside `{a}`?"
    Hint (hidden := true) "`{hba}` puts `{b}` into `{a}`. `exact {h} ⟨{b}, {hba}, mem_Pair.2 (Or.inr rfl)⟩`"
    Branch
      apply h
      Hint (hidden := true) "`exact ⟨{b}, {hba}, mem_Pair.2 (Or.inr rfl)⟩`"
      exact ⟨b, hba, mem_Pair.2 (Or.inr rfl)⟩
    exact h ⟨b, hba, mem_Pair.2 (Or.inr rfl)⟩
  · Hint "Now the same question for `{b}`."
    Hint (hidden := true) "`exact {h} ⟨{a}, {hab}, mem_Pair.2 (Or.inl rfl)⟩`"
    exact h ⟨a, hab, mem_Pair.2 (Or.inl rfl)⟩

Conclusion "Whichever of the two foundation picks, the other one is a common element. So the loop dies in both cases."

import Game.Metadata

World "Constructions"
Level 7
Title "No membership loops"

Introduction "The same idea, one step longer."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- No two sets contain each other: $\neg(a \in b \wedge b \in a)$. -/
Statement no_two_cycle (a b : V) : ¬ (a ∈ b ∧ b ∈ a) := by
  Hint "Assume both memberships hold."
  Branch
    intro packed
    Hint (strict := true) "Unpack `{packed}` into the two directions of the membership loop."
    Hint (strict := true) (hidden := true) "`obtain ⟨hab, hba⟩ := {packed}`"
    obtain ⟨hab, hba⟩ := packed
  rintro ⟨hab, hba⟩
  Hint "Foundation needs a *non-empty* set to act on. Last time it was `\{x}`. Which set built from `{a}` and `{b}` do you feed it now?"
  Hint (hidden := true) "`obtain ⟨y, hy, hdisj⟩ := foundation' (Pair {a} {b}) ⟨{a}, mem_Pair.2 (Or.inl rfl)⟩`"
  obtain ⟨y, hy, hdisj⟩ := foundation' (Pair a b) ⟨a, mem_Pair.2 (Or.inl rfl)⟩
  Hint "Foundation handed you a member `{y}` of the pair that shares no element with the pair.
  But a member of the pair is `{a}` or `{b}`. Split into those two cases."
  rcases mem_Pair.1 hy with e | e
  · Hint "First case, `{y} = {a}`. To contradict `{hdisj}`, exhibit an element that lies in `{a}` *and* in the pair.
    Which hypothesis puts something inside `{a}`?"
    rw [e] at hdisj
    exact hdisj ⟨b, hba, mem_Pair.2 (Or.inr rfl)⟩
  · Hint "Second case, same question."
    rw [e] at hdisj
    exact hdisj ⟨a, hab, mem_Pair.2 (Or.inl rfl)⟩

Conclusion "Whichever of the two foundation picks, the other one is a common element. You will need this level in a moment, in an unexpected place."

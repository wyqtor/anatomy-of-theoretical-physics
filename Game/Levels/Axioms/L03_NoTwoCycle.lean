import Game.Metadata

World "Axioms"
Level 3
Title "No membership loops"

variable {V : Type} [SchullerZF V]

/-- No two sets contain each other: $\neg(a \in b \wedge b \in a)$. -/
Statement no_two_cycle (a b : V) : ¬ (a ∈ b ∧ b ∈ a) := by
  Hint "Assume both memberships hold."
  rintro ⟨hab, hba⟩
  Hint "Foundation is the only axiom that forbids membership loops, and it needs a *non-empty* set
  to act on. Which set built from `{a}` and `{b}` should you feed it?"
  obtain ⟨p, hp⟩ := SchullerZF.pair' a b
  Hint "Foundation also wants a proof that `{p}` is non-empty. Which element do you already know lies in `{p}`?"
  Hint (hidden := true) "`⟨{a}, ({hp} {a}).2 (Or.inl rfl)⟩` is such a proof."
  obtain ⟨y, hy, hdisj⟩ := SchullerZF.foundation' p ⟨a, (hp a).2 (Or.inl rfl)⟩
  Hint "Foundation handed you a member `{y}` of `{p}` that shares no element with `{p}`.
  But a member of `{p}` is `{a}` or `{b}`. Split into those two cases."
  rcases (hp y).1 hy with rfl | rfl
  · Hint "First case. To contradict `{hdisj}`, exhibit an element that lies in this member *and* in the pair.
    Which hypothesis puts something inside it?"
    exact hdisj ⟨b, hba, (hp b).2 (Or.inr rfl)⟩
  · Hint "Second case, same question."
    exact hdisj ⟨a, hab, (hp a).2 (Or.inl rfl)⟩

Conclusion "Lean checked this without using a single axiom of its own logic (`#print axioms` is empty).
The argument is fully constructive."

NewTactic rcases
NewTheorem SchullerZF.pair' SchullerZF.foundation' Or.inl Or.inr
NewDefinition rfl

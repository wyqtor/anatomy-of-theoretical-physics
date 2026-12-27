import Game.Metadata
import Game.Levels.ProofTheory.L01_MKeepsTautologies

World "ProofTheory"
Level 2
Title "Every line is a tautology"

Introduction "`IsProof ax ls` says that the list `ls` is a proof from the axioms `ax`. It grows line by line, and each new line must
be (A) an axiom, (T) a tautology, or (M) a consequence of two earlier lines.

Propositional logic has *no* axioms: `ax = []`. What can the lines of a proof be?"

open Schuller Schuller.Formula

/-- In a proof without axioms, every line is a tautology. -/
Statement every_line_tautology {ls : List Formula} (h : IsProof [] ls) :
    ∀ q ∈ ls, Tautology q := by
  Hint "The notes say *hence the proof sequence consists entirely of tautologies*. That *hence* is an induction on the proof:
  `induction {h}`."
  Branch
    intro q' hq'
    Hint (strict := true) "You fixed a line before getting an induction hypothesis. For rule (M) you will need it for two *other* lines. Retry the introductions and induct on the proof first."
  induction h
  · Hint "The empty proof has no lines at all. `simp` sees that."
    simp
  · Hint "The proof got one line longer. Is `q'` an old line or the new one? `List.mem_append` says that a member of a
    joined list is a member of one of the parts."
    intro q' hq'
    rcases List.mem_append.1 hq' with h | h
    · Hint "An old line. What does the induction hypothesis say?"
      exact hls_ih q' h
    · Hint "The new line. `rw [List.mem_singleton] at {h}` turns membership in a one-line list into an equation."
      rw [List.mem_singleton] at h
      rw [h]
      Hint "How was this line justified? Split `{hq}` into its three cases."
      rcases hq with hA | hT | ⟨a, b, ha, hb, hM⟩
      · Hint "Case (A): there are no axioms."
        simp at hA
      · exact hT
      · Hint "Case (M): last level."
        exact M_preserves_tautology (hls_ih a ha) (hls_ih b hb) hM

Conclusion "Induction on the length of a proof: this is how one proves things *about* all proofs at once."

NewTactic induction
NewTheorem List.mem_append List.mem_singleton
NewDefinition Schuller.IsProof Schuller.ValidLine

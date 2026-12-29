import Game.Metadata
import Game.Levels.Consistency.L03_OldOrNew

World "Consistency"
Level 4
Title "Every line is a tautology"

Introduction "Propositional logic has *no* axioms: `ax = []`. The notes say: *hence the proof sequence consists entirely of tautologies*. That *hence* is an induction.

- The empty list has no lines. `simp` sees that.
- With one more line, a line is an old one or the new one: use `line_old_or_new`.
- For the reason (M) you already have `M_preserves_tautology`."


open Schuller Schuller.Formula

/-- In a proof without axioms, every line is a tautology. -/
Statement every_line_tautology {ls : List Formula} (h : IsProof [] ls) :
    ∀ q ∈ ls, Tautology q := by
  Hint (hidden := true) "`induction {h}`"
  Branch
    Branch
      intro q'
      Hint (hidden := true) "`intro hq'`"
      intro hq'
    intro q' hq'
    Hint (strict := true) "You fixed one line before the induction. But for rule (M) you need the claim for two *other* lines. Press *Retry* and begin with the induction."
  induction h
  · Hint (hidden := true) "`simp`"
    simp
  · Hint "`hls_ih` says that all old lines are tautologies."
    Hint (hidden := true) "`intro q' hq'`"
    Branch
      intro q'
      Hint (hidden := true) "`intro hq'`"
      intro hq'
    intro q' hq'
    Hint "Is `{q'}` an old line or the new one?"
    Hint (strict := true) (hidden := true) "`rcases line_old_or_new {hq'} with h | h`"
    Branch
      rcases List.mem_append.1 hq' with h | h
      · exact hls_ih q' h
      · Hint (hidden := true) "`rw [List.mem_singleton] at {h}`"
        rw [List.mem_singleton] at h
        rw [h]
        rcases hq with hA | hT | ⟨a, b, ha, hb, hM⟩
        · simp at hA
        · exact hT
        · exact M_preserves_tautology (hls_ih a ha) (hls_ih b hb) hM
    rcases line_old_or_new hq' with h | h
    · Hint (hidden := true) "An old line. `exact {hls_ih} {q'} {h}`"
      exact hls_ih q' h
    · Hint (hidden := true) "The new line. `rw [{h}]`"
      rw [h]
      Hint "How was this line justified? For (M), unpack at once which two lines it used."
      Hint (hidden := true) "`rcases {hq} with hA | hT | ⟨a, b, ha, hb, hM⟩`"
      Branch
        rcases hq with hA | hT | hM
        · simp at hA
        · exact hT
        · Hint (hidden := true) "`obtain ⟨a, b, ha, hb, hM⟩ := {hM}`"
          obtain ⟨a, b, ha, hb, hM⟩ := hM
          exact M_preserves_tautology (hls_ih a ha) (hls_ih b hb) hM
      rcases hq with hA | hT | ⟨a, b, ha, hb, hM⟩
      · Hint "Reason (A). But there are no axioms, so `{hA}` is absurd. `simp` sees that."
        Hint (hidden := true) "`simp at {hA}`"
        simp at hA
      · Hint (hidden := true) "`exact {hT}`"
        exact hT
      · Hint "Reason (M). `{a}` and `{b}` are old lines, so they are tautologies. Then `M_preserves_tautology` finishes."
        Hint (hidden := true) "`exact M_preserves_tautology ({hls_ih} {a} {ha}) ({hls_ih} {b} {hb}) {hM}`"
        Branch
          apply M_preserves_tautology (hls_ih a ha) (hls_ih b hb)
          Hint (hidden := true) "`exact {hM}`"
          exact hM
        exact M_preserves_tautology (hls_ih a ha) (hls_ih b hb) hM

Conclusion "This is how you prove something about all proofs at once."

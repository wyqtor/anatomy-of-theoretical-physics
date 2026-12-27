import Game.Metadata
import Game.Levels.ProofTheory.L03_ProvesIffTautology

World "ProofTheory"
Level 6
Title "Propositional logic is consistent"

Introduction "The impressively sounding theorem. All the work is done already: what is left is to name *one* proposition that has
no proof."

open Schuller Schuller.Formula

/-- Propositional logic is consistent: $\exists q : \neg (\vdash q)$. -/
Statement propositional_logic_consistent : Consistent [] := by
  Hint "Which formula is the worst candidate for a theorem you can think of? Build it from `var 0`."
  Hint (hidden := true) "The notes take `q ∧ ¬ q`: `refine ⟨conj (var 0) (neg (var 0)), ?_⟩`."
  Branch
    refine ⟨impl (var 0) (var 0), ?_⟩
    Hint (strict := true) "Self-implication is true in every row, so it has a proof. Retry `refine` with a formula that fails in at least one row."
  refine ⟨conj (var 0) (neg (var 0)), ?_⟩
  intro h
  Hint "If it had a proof, what would it have to be? You proved an equivalence about that: `rw [proves_iff_tautology] at {h}`."
  rw [proves_iff_tautology] at h
  Hint "Pick a row, any row: `have hv := {h} (fun _ => true)`."
  have hv := h (fun _ => true)
  Hint "Evaluate the formula in this row."
  simp [eval] at hv

Conclusion "The notes warn that propositional logic is a big exception. For systems that can encode arithmetic, consistency is much
harder to come by. Gödel's theorem, which the notes state next without proof, is not part of this game."

NewDefinition Schuller.Consistent

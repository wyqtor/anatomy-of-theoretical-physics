import Game.Metadata
import Game.Levels.Consistency.L05_ProvesIffTautology

World "Consistency"
Level 6
Title "Boss · Propositional logic is consistent"

Introduction "*Consistent* means that not everything can be proven. So all that is left is to name **one** formula without a proof, and to say why."


open Schuller Schuller.Formula

/-- Propositional logic is consistent: $\exists q : \neg (\vdash q)$. -/
Statement propositional_logic_consistent : Consistent [] := by
  Hint (hidden := true) "A formula that isn't a tautology will do. In *What is a proof?*, level 2, you saw a very simple one. `refine ⟨var 0, ?_⟩`"
  Hint (hidden := true) "The notes take `q ∧ ¬ q` instead: `refine ⟨conj (var 0) (neg (var 0)), ?_⟩`"
  Branch
    refine ⟨impl (var 0) (var 0), ?_⟩
    Hint (strict := true) "This one is true in every row, so it has a proof. Press *Retry* and take a formula that fails in some row."
  Branch
    refine ⟨conj (var 0) (neg (var 0)), ?_⟩
    Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "Provable means tautology. `rw [proves_iff_tautology] at {h}`"
    rw [proves_iff_tautology] at h
    Hint (hidden := true) "Any row will do. `have hv := {h} (fun _ => true)`"
    have hv := h (fun _ => true)
    Hint (hidden := true) "`simp [eval] at {hv}`"
    simp [eval] at hv
  refine ⟨var 0, ?_⟩
  Hint (hidden := true) "`intro h`"
  intro h
  Hint (hidden := true) "Provable means tautology (last level). `rw [proves_iff_tautology] at {h}`"
  Branch
    have ht := (proves_iff_tautology _).1 h
    Hint (hidden := true) "`have hv := {ht} (fun _ => false)`"
    have hv := ht (fun _ => false)
    simp [eval] at hv
  rw [proves_iff_tautology] at h
  Hint (strict := true) (hidden := true) "Find a row where it fails. `have hv := {h} (fun _ => false)`"
  have hv := h (fun _ => false)
  Hint (hidden := true) "`simp [eval] at {hv}`"
  simp [eval] at hv

Conclusion "The notes warn that propositional logic is a big exception. For systems that can encode arithmetic, consistency is much harder to come by. Gödel's theorem, which the notes state next without proof, is not part of this game."

NewDefinition Schuller.Consistent

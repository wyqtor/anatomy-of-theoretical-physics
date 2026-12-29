import Game.Metadata
import Game.Levels.Equivalence.L02_ClassEq
import Game.Levels.Equivalence.L05_ParityEquiv

World "Equivalence"
Level 8
Title "Division is not"

Introduction "The counterexample from the notes: `[a] ⋆ [b] := a / b`. Show that there is no map `op` on classes that does this."

open Schuller

/-- There is no map $\star$ on classes with $[a] \star [b] = \frac a b$ for all $a, b$. -/
Statement div_ill_defined : ¬ ∃ op : Set ℤ → Set ℤ → ℚ,
    ∀ a b : ℤ, op (cls SameParity a) (cls SameParity b) = (a : ℚ) / b := by
  Branch
    intro packed
    Hint (strict := true) "Unpack `{packed}` to get the proposed operation and its rule for representatives."
    Hint (strict := true) (hidden := true) "`obtain ⟨op, h⟩ := {packed}`"
    obtain ⟨op, h⟩ := packed
  rintro ⟨op, h⟩
  Hint "Find two representatives of the same class. For example `[1] = [3]`:
  `have e1 : cls SameParity 1 = cls SameParity 3 := class_eq parity_equiv ⟨-1, rfl⟩`."
  have e1 : cls SameParity 1 = cls SameParity 3 := class_eq parity_equiv ⟨-1, rfl⟩
  have e2 : cls SameParity 2 = cls SameParity 4 := class_eq parity_equiv ⟨-1, rfl⟩
  Hint "Compute `[1] ⋆ [2]` and `[3] ⋆ [4]`."
  have h1 := h 1 2
  have h2 := h 3 4
  rw [e1, e2, h2] at h1
  Hint "`{h1}` claims `3/4 = 1/2`. `norm_num` calculates with concrete numbers."
  norm_num at h1

import Mathlib
variable {M : Type*}
-- Rea's transcription, Lecture 4: O_{M/~} := {U ∈ M/~ | ⋃U ∈ O}
def quotientTop_asTranscribed (s : Setoid M) (O : Set (Set M)) : Set (Set (Quotient s)) :=
  {U : Quotient s | Quotient.mk s ⁻¹' U ∈ O}

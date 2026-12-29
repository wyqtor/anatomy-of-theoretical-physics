import Game.Metadata
import Game.Levels.Products.L03_Product

World "Products"
Level 4
Title "What the notes would need"

Introduction "The notes carve from `P(P(U))` instead. What would that mean? Unwrap one power set at a time with `rw [mem_Power] at h`:

`(a, b) ∈ P(P(U))` means `(a, b) ⊆ P(U)`. The element `a` of the pair would then lie in `P(U)`. So `a` would be a **subset** of `U`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $(a, b) \in \mathcal P(\mathcal P(U))$, then $a \subseteq U$. -/
Statement first_subset {a b U : V} (h : OPair a b ∈ Power (Power U)) : a ⊆ U := by
  Hint (hidden := true) "`rw [mem_Power] at {h}`"
  rw [mem_Power] at h
  Hint "Use the inclusion for the element `{a}` of the ordered pair."
  Hint (strict := true) (hidden := true) "`have h1 := {h} {a} (mem_OPair.2 (Or.inl rfl))`"
  have h1 := h a (mem_OPair.2 (Or.inl rfl))
  Hint (hidden := true) "`rw [mem_Power] at {h1}`"
  rw [mem_Power] at h1
  Hint (hidden := true) "`exact {h1}`"
  exact h1

import Game.Metadata

World "Constructions"
Level 6
Title "No set contains itself"

Introduction "The axiom of foundation: every non-empty set `x` has an element `y` that shares no element with `x`.

The notes call the next statement an immediate consequence. It is, but only once you apply the axiom to the right set. Try `x` itself first and see
why that does not help."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $x \notin x$. -/
Statement no_self_member (x : V) : x ∉ x := by
  intro hx
  Hint (strict := true) "You want foundation to be *forced* to pick `{x}`. Which set has `{x}` as its only element?"
  Hint (strict := true) (hidden := true) "`obtain ⟨y, hy, hdisj⟩ := foundation' (Single {x}) ⟨{x}, mem_Single.2 rfl⟩`"
  Branch
    obtain ⟨y, hy, hdisj⟩ := foundation' x ⟨x, hx⟩
    Hint (strict := true) "Foundation may have picked a different member. There is no reason for `{y}` to equal `{x}`. Undo that `obtain` and apply foundation to a set with just one possible pick."
  obtain ⟨y, hy, hdisj⟩ := foundation' (Single x) ⟨x, mem_Single.2 rfl⟩
  Hint "Which element is `{y}`? Replace it."
  rw [mem_Single] at hy
  rw [hy] at hdisj
  Hint "`{hdisj}` says that `{x}` and its singleton have no common element. Name one."
  exact hdisj ⟨x, hx, mem_Single.2 rfl⟩

NewTheorem SchullerZF.foundation'

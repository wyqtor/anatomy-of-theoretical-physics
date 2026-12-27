import Game.Metadata

World "Equivalence"
Level 2
Title "Every member speaks for its class"

Introduction "`cls r m` is the equivalence class `[m] = {n | m ~ n}`. `Equivalence r` bundles the three properties: for `h : Equivalence r` you have `h.refl m`, `h.symm` and
`h.trans`."

open Schuller

/-- $a \in [m] \Rightarrow [a] = [m]$. -/
Statement class_eq {M : Type} {r : M → M → Prop} (h : Equivalence r) {a m : M} (ha : a ∈ cls r m) :
    cls r a = cls r m := by
  Branch
    exfalso
    Hint (strict := true) "A point can belong to a class, for instance its own. Undo `exfalso`. Compare the classes one element at a time."
  ext x
  Hint "`rw [mem_cls] at *` replaces membership in a class by the relation, everywhere."
  rw [mem_cls] at *
  constructor
  · intro hx
    Hint "You have `{m} ~ {a}` and `{a} ~ {x}`."
    exact h.trans ha hx
  · intro hx
    exact h.trans (h.symm ha) hx

NewTheorem Schuller.mem_cls
NewDefinition Schuller.cls

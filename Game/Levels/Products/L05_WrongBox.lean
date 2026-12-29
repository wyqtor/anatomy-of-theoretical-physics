import Game.Metadata
import Game.Levels.Products.L04_FirstIsSubset

World "Products"
Level 5
Title "Boxes in boxes"

Introduction "`∅`, `{∅}` and `{{∅}}` are three different sets: nothing, a box with nothing in it, and a box with that box in it. Show that `∅` does not lie in `{{∅}}`.

You proved in *Infinity and the numbers*, level 2, that `Single a ≠ ∅`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $\emptyset \notin \{\{\emptyset\}\}$. -/
Statement empty_not_in_box : (∅ : V) ∉ Single (Single (∅ : V)) := by
  Hint (hidden := true) "`intro h`"
  intro h
  Hint "What does it mean to lie in `Single …`?"
  Hint (strict := true) (hidden := true) "`have e := mem_Single.1 {h}`"
  have e := mem_Single.1 h
  Hint "`{e}` is false, but `single_ne_empty ∅` has the two sides the other way round."
  Hint (hidden := true) "`exact single_ne_empty ∅ {e}.symm`"
  exact single_ne_empty ∅ e.symm

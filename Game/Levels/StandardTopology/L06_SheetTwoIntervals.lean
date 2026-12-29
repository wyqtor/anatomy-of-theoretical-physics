import Game.Metadata
import Game.Levels.StandardTopology.L03_Union
import Game.Levels.StandardTopology.L05_Interval

World "StandardTopology"
Level 6
Title "Sheet: two intervals"

open Schuller Set

/-- $(0,1) \cup (2,3) \in \mathcal O_{\mathrm{std}}$. -/
Statement two_intervals : Ioo 0 1 ∪ Ioo 2 3 ∈ Ostd ℝ := by
  Hint "No radius is needed here. The union of two sets is the union of a family with two members: `rw [← sUnion_pair]`."
  rw [← sUnion_pair]
  apply std_union
  Branch
    intro U packed
    Hint (strict := true) "Which interval is it? Split `{packed}` into the two possibilities and use each equality immediately."
    Hint (strict := true) (hidden := true) "`rcases {packed} with rfl | rfl`"
    rcases packed with rfl | rfl
  rintro U (rfl | rfl)
  · exact interval_open 0 1
  · exact interval_open 2 3

NewTheorem Set.sUnion_pair

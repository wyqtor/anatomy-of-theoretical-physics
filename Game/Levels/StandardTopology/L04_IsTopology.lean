import Game.Metadata
import Game.Levels.StandardTopology.L01_EmptyWhole
import Game.Levels.StandardTopology.L02_Intersection
import Game.Levels.StandardTopology.L03_Union

World "StandardTopology"
Level 4
Title "It is a topology"

open Schuller

/-- $\mathcal O_{\mathrm{std}}$ is a topology. -/
Statement std_isTopology (X : Type) [MetricSpace X] : IsTopology (Ostd X) := by
  Hint "Everything is proved already. Put it together."
  Hint (hidden := true) "`exact ⟨(std_empty_whole X).1, (std_empty_whole X).2, std_inter, std_union⟩`"
  exact ⟨(std_empty_whole X).1, (std_empty_whole X).2, std_inter, std_union⟩

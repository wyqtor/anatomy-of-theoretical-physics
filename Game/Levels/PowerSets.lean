import Game.Levels.PowerSets.L01_InSingle
import Game.Levels.PowerSets.L02_EmptyInPower
import Game.Levels.PowerSets.L03_SingleInPower
import Game.Levels.PowerSets.L04_AllFour
import Game.Levels.PowerSets.L05_OnlyOne
import Game.Levels.PowerSets.L06_WholePair
import Game.Levels.PowerSets.L07_PowerOfSingle
import Game.Levels.PowerSets.L08_OneInOneOut
import Game.Levels.PowerSets.L09_PowerOfPair

World "PowerSets"
Title "Sets 5 · Names and power sets"

Introduction "From here on, sets have names, and every name comes with its membership rule. You don't have to call an axiom each time.

| Name | Notes | Rule |
|:--|:--|:--|
| `∅` | `∅` | `not_mem_empty z : z ∉ ∅` |
| `Single x` | `{x}` | `mem_Single : z ∈ Single x ↔ z = x` |
| `Pair x y` | `{x, y}` | `mem_Pair : z ∈ Pair x y ↔ z = x ∨ z = y` |
| `Power x` | `P(x)` | `mem_Power : a ∈ Power x ↔ a ⊆ x` |

The new axiom behind this is the one of power sets: all subsets of `x` form a set."

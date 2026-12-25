import GameApi
import Game.Defs

/-- A type `V` of sets with membership `∈`, satisfying extensionality, empty set, pair set, union set,
restricted comprehension and foundation. There is no axiom of choice in this list. -/
DefinitionDoc SchullerZF as "ZF universe"

/-- `rfl : a = a`, the proof that a thing equals itself. Also a pattern: `rcases h with rfl` replaces
one side of the equation `h` by the other everywhere. -/
DefinitionDoc rfl as "rfl"

/-- `Set M` is the type of subsets of `M`, i.e. Schuller's `P(M)`. -/
DefinitionDoc Set as "Set"

/-- `Set.univ : Set M` is all of `M`, seen as a subset of itself. -/
DefinitionDoc Set.univ as "univ"

/-- For `N : Set M`, the inclusion `↥N → M`. A point of `↥N` is a point of `M` with a proof that it
lies in `N`, and `Subtype.val` forgets the proof. -/
DefinitionDoc Subtype.val as "Subtype.val"

/-- `IsTopology O` : `∅, M ∈ O`, closed under `∩` of two members and under arbitrary `⋃₀`. -/
DefinitionDoc IsTopology as "IsTopology"

/-- `induced N O = \{U ∩ N | U ∈ O}`, written with preimages along `N ↪ M`. -/
DefinitionDoc induced as "induced"

/-- `IsDerivation D` : `D (v * w) = D v * w + v * D w`. -/
DefinitionDoc IsDerivation as "IsDerivation"

/-- `velocity γ f = (f ∘ γ)'(0)`, Schuller's $X_{\gamma,p}(f)$. -/
DefinitionDoc velocity as "velocity"

/-- `deriv f x` is the derivative of `f` at `x`, and `0` if `f` is not differentiable there. -/
DefinitionDoc deriv as "deriv"

/-- `HasDerivAt f f' x` says that `f` is differentiable at `x` with derivative `f'`. -/
DefinitionDoc HasDerivAt as "HasDerivAt"

/-- `fderiv ℝ f p` is the total derivative of `f` at `p`: a linear map, `Df(p)`. -/
DefinitionDoc fderiv as "fderiv"

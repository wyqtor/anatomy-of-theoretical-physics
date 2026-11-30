import GameApi
import Game.Defs

/-- A type `V` of sets with membership `∈` satisfying Schuller's ZF axioms. -/
DefinitionDoc SchullerZF as "ZF universe"

/-- `IsTopology O` : `∅, M ∈ O`, closed under `∩` of two members and under arbitrary `⋃₀`. -/
DefinitionDoc IsTopology as "IsTopology"

/-- `induced N O = \{U ∩ N | U ∈ O}`, written with preimages along `N ↪ M`. -/
DefinitionDoc induced as "induced"

/-- `IsDerivation D` : `D (v * w) = D v * w + v * D w`. -/
DefinitionDoc IsDerivation as "IsDerivation"

/-- `velocity γ f = (f ∘ γ)'(0)`, Schuller's $X_{\gamma,p}(f)$. -/
DefinitionDoc velocity as "velocity"

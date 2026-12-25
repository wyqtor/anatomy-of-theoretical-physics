import GameApi
import Game.Defs

/-- Extensionality: sets with the same elements are equal. -/
TheoremDoc SchullerZF.ext' as "ext" in "ZF"
/-- There is a set with no elements. -/
TheoremDoc SchullerZF.empty' as "empty" in "ZF"
/-- For `x, y` there is `p` with `z ∈ p ↔ z = x ∨ z = y`. -/
TheoremDoc SchullerZF.pair' as "pair" in "ZF"
/-- For `x` there is `u` with `z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y`. -/
TheoremDoc SchullerZF.union' as "union" in "ZF"
/-- Restricted comprehension: `\{z ∈ x | φ z}` exists. -/
TheoremDoc SchullerZF.sep' as "sep" in "ZF"
/-- Every non-empty `x` has a member `y` sharing no element with `x`. -/
TheoremDoc SchullerZF.foundation' as "foundation" in "ZF"
/-- `absurd : a → ¬ a → b`, from a contradiction anything follows. -/
TheoremDoc absurd as "absurd" in "Logic"
/-- `Or.inl : a → a ∨ b` -/
TheoremDoc Or.inl as "Or.inl" in "Logic"
/-- `Or.inr : b → a ∨ b` -/
TheoremDoc Or.inr as "Or.inr" in "Logic"
/-- `true_and : (True ∧ p) = p` -/
TheoremDoc true_and as "true_and" in "Logic"
/-- `iff_not_self : ¬ (a ↔ ¬ a)` -/
TheoremDoc iff_not_self as "iff_not_self" in "Logic"
/-- `Set.mem_sUnion : x ∈ ⋃₀ C ↔ ∃ t ∈ C, x ∈ t` -/
TheoremDoc Set.mem_sUnion as "mem_sUnion" in "Sets"
/-- `Set.mem_preimage : a ∈ f ⁻¹' s ↔ f a ∈ s` -/
TheoremDoc Set.mem_preimage as "mem_preimage" in "Sets"
/-- `Set.sUnion_eq_empty : ⋃₀ S = ∅ ↔ ∀ s ∈ S, s = ∅` -/
TheoremDoc Set.sUnion_eq_empty as "sUnion_eq_empty" in "Sets"
/-- `Set.eq_univ_of_univ_subset : univ ⊆ s → s = univ` -/
TheoremDoc Set.eq_univ_of_univ_subset as "eq_univ_of_univ_subset" in "Sets"
/-- `Set.subset_sUnion_of_mem : t ∈ S → t ⊆ ⋃₀ S` -/
TheoremDoc Set.subset_sUnion_of_mem as "subset_sUnion_of_mem" in "Sets"
/-- `Set.empty_subset s : ∅ ⊆ s` -/
TheoremDoc Set.empty_subset as "empty_subset" in "Sets"
/-- `Set.mem_ofPred_eq : (a ∈ {x | p x}) = p a` -/
TheoremDoc Set.mem_ofPred_eq as "mem_ofPred_eq" in "Sets"
/-- `Set.sUnion_empty : ⋃₀ ∅ = ∅` -/
TheoremDoc Set.sUnion_empty as "sUnion_empty" in "Sets"
/-- `map_add : f (x + y) = f x + f y` for additive maps. -/
TheoremDoc map_add as "map_add" in "Linear"
/-- `LinearMap.sub_apply : (f - g) x = f x - g x` -/
TheoremDoc LinearMap.sub_apply as "sub_apply" in "Linear"
/-- `LinearMap.comp_apply : (f ∘ₗ g) x = f (g x)` -/
TheoremDoc LinearMap.comp_apply as "comp_apply" in "Linear"
/-- `mul_sub : a * (b - c) = a * b - a * c` -/
TheoremDoc mul_sub as "mul_sub" in "Algebra"
/-- `sub_mul : (a - b) * c = a * c - b * c` -/
TheoremDoc sub_mul as "sub_mul" in "Algebra"
/-- `add_sub_cancel_right : a + b - b = a` -/
TheoremDoc add_sub_cancel_right as "add_sub_cancel_right" in "Algebra"
/-- `HasDerivAt.deriv : HasDerivAt f f' x → deriv f x = f'` -/
TheoremDoc HasDerivAt.deriv as "HasDerivAt.deriv" in "Calculus"
/-- `HasDerivAt.add`, `HasDerivAt.sub_const`: derivative of sums. -/
TheoremDoc HasDerivAt.add as "HasDerivAt.add" in "Calculus"
/-- `(hf.sub_const c) : HasDerivAt (fun x => f x - c) f' x` -/
TheoremDoc HasDerivAt.sub_const as "HasDerivAt.sub_const" in "Calculus"
/-- Chain rule: `HasFDerivAt l l' y → HasDerivAt f f' x → y = f x → HasDerivAt (l ∘ f) (l' f') x` -/
TheoremDoc HasFDerivAt.comp_hasDerivAt_of_eq as "chain rule" in "Calculus"
/-- `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.hasDerivAt` -/
TheoremDoc DifferentiableAt.hasFDerivAt as "hasFDerivAt" in "Calculus"
/-- `DifferentiableAt.hasDerivAt` -/
TheoremDoc DifferentiableAt.hasDerivAt as "hasDerivAt" in "Calculus"

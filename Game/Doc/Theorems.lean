import GameApi
import Game.Defs

/-- `absurd h h' : P`, for any `P`, if `h : Q` and `h' : ¬ Q`. -/
TheoremDoc absurd as "absurd" in "Logic"
/-- A proof of `True`. For example, `x ∈ univ` is true by definition, so `trivial` proves it. -/
TheoremDoc trivial as "trivial" in "Logic"
/-- `Or.inl h : P ∨ Q` for `h : P`. -/
TheoremDoc Or.inl as "Or.inl" in "Logic"
/-- `Or.inr h : P ∨ Q` for `h : Q`. -/
TheoremDoc Or.inr as "Or.inr" in "Logic"
/-- `congrFun h a : f a = g a` for `h : f = g`. -/
TheoremDoc congrFun as "congrFun" in "Logic"
/-- `congrArg f h : f a = f b` for `h : a = b`. -/
TheoremDoc congrArg as "congrArg" in "Logic"
/-- `List.mem_append : a ∈ l₁ ++ l₂ ↔ a ∈ l₁ ∨ a ∈ l₂` -/
TheoremDoc List.mem_append as "mem_append" in "Proofs"
/-- `List.mem_singleton : a ∈ [b] ↔ a = b` -/
TheoremDoc List.mem_singleton as "mem_singleton" in "Proofs"
/-- `List.mem_cons : a ∈ b :: l ↔ a = b ∨ a ∈ l` -/
TheoremDoc List.mem_cons as "mem_cons" in "Proofs"
/-- `ext' x y h : x = y`, if `h : ∀ z, z ∈ x ↔ z ∈ y`. Sets with the same elements are equal. -/
TheoremDoc SchullerZF.ext' as "ext'" in "ZF"
/-- `empty' V : ∃ e : V, ∀ y, y ∉ e`. There is a set without elements. -/
TheoremDoc SchullerZF.empty' as "empty'" in "ZF"
/-- `pair' x y : ∃ p, ∀ z, z ∈ p ↔ z = x ∨ z = y` -/
TheoremDoc SchullerZF.pair' as "pair'" in "ZF"
/-- `union' x : ∃ u, ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y` -/
TheoremDoc SchullerZF.union' as "union'" in "ZF"
/-- `replacement' R hR m : ∃ i, ∀ y, y ∈ i ↔ ∃ x, x ∈ m ∧ R x y`, if `hR : ∀ x, ∃! y, R x y`. The image of a set under a functional relation is a set. -/
TheoremDoc SchullerZF.replacement' as "replacement'" in "ZF"
/-- `infinity' V : ∃ I : V, IsInductive I` -/
TheoremDoc SchullerZF.infinity' as "infinity'" in "ZF"
/-- `foundation' x h : ∃ y, y ∈ x ∧ ¬ ∃ z, z ∈ y ∧ z ∈ x`, if `h : ∃ y, y ∈ x`. Every non-empty set has an element with which it has no elements in common. -/
TheoremDoc SchullerZF.foundation' as "foundation'" in "ZF"
/-- `not_mem_empty z : z ∉ ∅` -/
TheoremDoc SchullerZF.not_mem_empty as "not_mem_empty" in "ZF"
/-- `mem_Pair : z ∈ Pair x y ↔ z = x ∨ z = y` -/
TheoremDoc SchullerZF.mem_Pair as "mem_Pair" in "ZF"
/-- `mem_Single : z ∈ Single x ↔ z = x` -/
TheoremDoc SchullerZF.mem_Single as "mem_Single" in "ZF"
/-- `mem_BigUnion : z ∈ BigUnion x ↔ ∃ y, y ∈ x ∧ z ∈ y` -/
TheoremDoc SchullerZF.mem_BigUnion as "mem_BigUnion" in "ZF"
/-- `mem_Power : a ∈ Power x ↔ a ⊆ x` -/
TheoremDoc SchullerZF.mem_Power as "mem_Power" in "ZF"
/-- `mem_OPair : z ∈ OPair x y ↔ z = x ∨ z = Pair x y` -/
TheoremDoc SchullerZF.mem_OPair as "mem_OPair" in "ZF"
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
/-- `Set.sUnion_pair s t : ⋃₀ {s, t} = s ∪ t` -/
TheoremDoc Set.sUnion_pair as "sUnion_pair" in "Sets"
/-- `Set.compl_empty : ∅ᶜ = univ` -/
TheoremDoc Set.compl_empty as "compl_empty" in "Sets"
/-- `Set.compl_univ : univᶜ = ∅` -/
TheoremDoc Set.compl_univ as "compl_univ" in "Sets"
/-- `Set.ext_iff : s = t ↔ ∀ x, x ∈ s ↔ x ∈ t` -/
TheoremDoc Set.ext_iff as "ext_iff" in "Sets"
/-- `Set.Subset.antisymm : s ⊆ t → t ⊆ s → s = t` -/
TheoremDoc Set.Subset.antisymm as "Subset.antisymm" in "Sets"
/-- `Set.preimage_comp : g ∘ f ⁻¹' s = f ⁻¹' (g ⁻¹' s)` -/
TheoremDoc Set.preimage_comp as "preimage_comp" in "Sets"
/-- `Set.preimage_id : id ⁻¹' s = s` -/
TheoremDoc Set.preimage_id as "preimage_id" in "Sets"
/-- `Finite.injective_iff_surjective : Injective f ↔ Surjective f`, for a map `f : A → A` on a finite `A`. -/
TheoremDoc Finite.injective_iff_surjective as "injective_iff_surjective" in "Maps"
/-- `Infinite.natEmbedding A : ℕ ↪ A`, a sequence of different elements of an infinite `A`. If `e` is this sequence, then `e.injective` says that the elements are different. -/
TheoremDoc Infinite.natEmbedding as "natEmbedding" in "Maps"
/-- `mem_cls : n ∈ cls r m ↔ r m n` -/
TheoremDoc Schuller.mem_cls as "mem_cls" in "Classes"
/-- `Int.even_or_odd' n : ∃ k, n = 2 * k ∨ n = 2 * k + 1` -/
TheoremDoc Int.even_or_odd' as "even_or_odd'" in "Classes"
/-- `NN.add_zero m : m + zero = m` -/
TheoremDoc Schuller.NN.add_zero as "NN.add_zero" in "Numbers"
/-- `NN.add_S m n : m + S n = S (m + n)` -/
TheoremDoc Schuller.NN.add_S as "NN.add_S" in "Numbers"
/-- `NN.S_ne_zero n : S n ≠ zero` -/
TheoremDoc Schuller.NN.S_ne_zero as "NN.S_ne_zero" in "Numbers"
/-- `ZZ.mk_add_mk m n p q : ZZ.mk m n + ZZ.mk p q = ZZ.mk (m + p) (n + q)` -/
TheoremDoc Schuller.ZZ.mk_add_mk as "ZZ.mk_add_mk" in "Numbers"
/-- `ZZ.mk_eq_mk : ZZ.mk m n = ZZ.mk p q ↔ m + q = p + n` -/
TheoremDoc Schuller.ZZ.mk_eq_mk as "ZZ.mk_eq_mk" in "Numbers"
/-- `mul_left_cancel₀ : a ≠ 0 → a * b = a * c → b = c` -/
TheoremDoc mul_left_cancel₀ as "mul_left_cancel₀" in "Numbers"
/-- `mem_Ostd : U ∈ Ostd X ↔ ∀ p ∈ U, ∃ r > 0, ∀ x, dist x p < r → x ∈ U` -/
TheoremDoc Schuller.mem_Ostd as "mem_Ostd" in "Distance"
/-- `mem_Ostd_real : U ∈ Ostd ℝ ↔ ∀ p ∈ U, ∃ r > 0, ∀ x, p - r < x ∧ x < p + r → x ∈ U` -/
TheoremDoc Schuller.mem_Ostd_real as "mem_Ostd_real" in "Distance"
/-- `Metric.mem_ball : y ∈ Metric.ball x r ↔ dist y x < r` -/
TheoremDoc Metric.mem_ball as "mem_ball" in "Distance"
/-- `Metric.mem_ball_self : 0 < r → x ∈ Metric.ball x r` -/
TheoremDoc Metric.mem_ball_self as "mem_ball_self" in "Distance"
/-- `dist_triangle x y z : dist x z ≤ dist x y + dist y z` -/
TheoremDoc dist_triangle as "dist_triangle" in "Distance"
/-- `dist_comm x y : dist x y = dist y x` -/
TheoremDoc dist_comm as "dist_comm" in "Distance"
/-- `dist_pos : 0 < dist x y ↔ x ≠ y` -/
TheoremDoc dist_pos as "dist_pos" in "Distance"
/-- `Real.dist_eq x y : dist x y = |x - y|` -/
TheoremDoc Real.dist_eq as "Real.dist_eq" in "Distance"
/-- `pt_zero a b : pt a b 0 = a` -/
TheoremDoc Schuller.pt_zero as "pt_zero" in "Distance"
/-- `pt_one a b : pt a b 1 = b` -/
TheoremDoc Schuller.pt_one as "pt_one" in "Distance"
/-- `dist_lt_plane : 0 < r → (dist x y < r ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 < r ^ 2)`, for points of the plane. -/
TheoremDoc Schuller.dist_lt_plane as "dist_lt_plane" in "Distance"
/-- `dist_lt_of_coord : 0 < r → (∀ i, |x i - p i| < r / (d + 1)) → dist x p < r`, for points of `Rd d`. -/
TheoremDoc Schuller.dist_lt_of_coord as "dist_lt_of_coord" in "Distance"
/-- `abs_coord_le_dist x p i : |x i - p i| ≤ dist x p`, for points of `Rd d`. -/
TheoremDoc Schuller.abs_coord_le_dist as "abs_coord_le_dist" in "Distance"
/-- `exists_common_radius r h : ∃ ε > 0, ∀ i, ε ≤ r i`, if `h : ∀ i, 0 < r i`, for finitely many `i`. -/
TheoremDoc Schuller.exists_common_radius as "exists_common_radius" in "Distance"
/-- `lt_min : a < b → a < c → a < min b c` -/
TheoremDoc lt_min as "lt_min" in "Order"
/-- `lt_min_iff : a < min b c ↔ a < b ∧ a < c` -/
TheoremDoc lt_min_iff as "lt_min_iff" in "Order"
/-- `min_le_left a b : min a b ≤ a` -/
TheoremDoc min_le_left as "min_le_left" in "Order"
/-- `min_le_right a b : min a b ≤ b` -/
TheoremDoc min_le_right as "min_le_right" in "Order"
/-- `sub_pos : 0 < a - b ↔ b < a` -/
TheoremDoc sub_pos as "sub_pos" in "Order"
/-- `abs_lt : |a| < b ↔ -b < a ∧ a < b` -/
TheoremDoc abs_lt as "abs_lt" in "Order"
/-- `abs_le : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b` -/
TheoremDoc abs_le as "abs_le" in "Order"
/-- `div_lt_iff₀ : 0 < c → (b / c < a ↔ b < a * c)` -/
TheoremDoc div_lt_iff₀ as "div_lt_iff₀" in "Order"
/-- `one_div_lt_one_div_of_lt : 0 < a → a < b → 1 / b < 1 / a` -/
TheoremDoc one_div_lt_one_div_of_lt as "one_div_lt_one_div_of_lt" in "Order"
/-- `exists_nat_one_div_lt : 0 < ε → ∃ n : ℕ, 1 / ((n : ℝ) + 1) < ε` -/
TheoremDoc exists_nat_one_div_lt as "exists_nat_one_div_lt" in "Order"
/-- `map_add f x y : f (x + y) = f x + f y`, for additive maps. -/
TheoremDoc map_add as "map_add" in "Algebra"
/-- `LinearMap.sub_apply : (f - g) x = f x - g x` -/
TheoremDoc LinearMap.sub_apply as "sub_apply" in "Algebra"
/-- `LinearMap.comp_apply : (f ∘ₗ g) x = f (g x)` -/
TheoremDoc LinearMap.comp_apply as "comp_apply" in "Algebra"
/-- `mul_sub : a * (b - c) = a * b - a * c` -/
TheoremDoc mul_sub as "mul_sub" in "Algebra"
/-- `sub_mul : (a - b) * c = a * c - b * c` -/
TheoremDoc sub_mul as "sub_mul" in "Algebra"
/-- `add_sub_cancel_right a b : a + b - b = a` -/
TheoremDoc add_sub_cancel_right as "add_sub_cancel_right" in "Algebra"
/-- `HasDerivAt.deriv : HasDerivAt f f' x → deriv f x = f'` -/
TheoremDoc HasDerivAt.deriv as "HasDerivAt.deriv" in "Calculus"
/-- `(hf.add hg) : HasDerivAt (fun x => f x + g x) (f' + g') x` -/
TheoremDoc HasDerivAt.add as "HasDerivAt.add" in "Calculus"
/-- `(hf.sub_const c) : HasDerivAt (fun x => f x - c) f' x` -/
TheoremDoc HasDerivAt.sub_const as "HasDerivAt.sub_const" in "Calculus"
/-- Chain rule, `HasFDerivAt.comp_hasDerivAt_of_eq`: if `l` has the total derivative `l'` at `y`, `f` has the derivative `f'` at `x`, and `y = f x`, then `l ∘ f` has the derivative `l' f'` at `x`. -/
TheoremDoc HasFDerivAt.comp_hasDerivAt_of_eq as "chain rule" in "Calculus"
/-- `hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f x) x`, if `hf : DifferentiableAt ℝ f x`. -/
TheoremDoc DifferentiableAt.hasFDerivAt as "hasFDerivAt" in "Calculus"
/-- `hf.hasDerivAt : HasDerivAt f (deriv f x) x`, if `hf : DifferentiableAt ℝ f x`. -/
TheoremDoc DifferentiableAt.hasDerivAt as "hasDerivAt" in "Calculus"

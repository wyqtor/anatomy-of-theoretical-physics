import GameApi
import Game.Defs

/-! ### Lecture 1 -/

/-- `⊢` is called *turnstile*. What you start from stands on its left, what you get from it stands on its right.

- **In the worked examples and in Lean's messages** it marks an open task. `h : r ⊢ s` means: you have `h : r`, now prove
`s`. If nothing stands on the left, there is no assumption yet. On a wide screen, the page draws this sign between your assumptions and
the goal, as a long line with a small dash.
- **In Schuller's Lecture 1** it is a claim. `a₁, a₂, …, a_N ⊢ p` is read *`a₁, a₂, …, a_N` proves `p`*: from these axioms there is a
proof of `p`. In this game that is `Proves [a₁, a₂, …, a_N] p`.

You never have to type it. -/
DefinitionDoc Turnstile as "⊢"

/-- `rfl : a = a`, the proof that a thing equals itself. Also a pattern: `rcases h with rfl` replaces
one side of the equation `h` by the other everywhere. -/
DefinitionDoc rfl as "rfl"

/-- `Nand p q` is `¬ (p ∧ q)`, written `p ↑ q` in the notes. -/
DefinitionDoc Schuller.Nand as "Nand"

/-- A formula of propositional logic: a variable `.var n`, or `.neg a`, `.conj a b`, `.impl a b`, built from other
formulas. A formula is not true or false. It becomes true or false once you choose values for its variables. -/
DefinitionDoc Schuller.Formula as "Formula"

/-- `.var n` is the variable `pₙ`. -/
DefinitionDoc Schuller.Formula.var as ".var"

/-- `.neg a` is the formula `¬ a`. -/
DefinitionDoc Schuller.Formula.neg as ".neg"

/-- `.conj a b` is the formula `a ∧ b`. -/
DefinitionDoc Schuller.Formula.conj as ".conj"

/-- `.impl a b` is the formula `a ⇒ b`. -/
DefinitionDoc Schuller.Formula.impl as ".impl"

/-- The truth value *true*, an entry of a truth table. -/
DefinitionDoc Bool.true as "true"

/-- The truth value *false*, an entry of a truth table. -/
DefinitionDoc Bool.false as "false"

/-- `eval v a` is the truth value, `true` or `false`, of the formula `a` in the row `v` of the truth table. -/
DefinitionDoc Schuller.eval as "eval"

/-- `Tautology a` : `∀ v, eval v a = true`. The formula is true in every row. -/
DefinitionDoc Schuller.Tautology as "Tautology"

/-- `ValidLine ax earlier q` : `q` is allowed as the next line of a proof. Either (A) `q` is an axiom, or (T) `q` is a
tautology, or (M) there are earlier lines `a` and `b` such that `a ∧ b ⇒ q` is a tautology. -/
DefinitionDoc Schuller.ValidLine as "ValidLine"

/-- `IsProof ax ls` : every line of the list `ls` is an axiom, a tautology, or follows from earlier lines by (M). -/
DefinitionDoc Schuller.IsProof as "IsProof"

/-- `IsProof.nil` : the empty list is a proof. It does not prove anything. -/
DefinitionDoc Schuller.IsProof.nil as "IsProof.nil"

/-- `IsProof.snoc hls hq` : if `hls` says that `ls` is a proof and `hq : ValidLine ax ls q`, then `ls ++ [q]` is a proof. -/
DefinitionDoc Schuller.IsProof.snoc as "IsProof.snoc"

/-- `Proves ax p` : there is a proof from the axioms `ax` that ends with the line `p`. Schuller writes `ax ⊢ p`. -/
DefinitionDoc Schuller.Proves as "Proves"

/-- `Consistent ax` : there is a formula that cannot be proven, `∃ q, ¬ Proves ax q`. -/
DefinitionDoc Schuller.Consistent as "Consistent"

/-- Like `IsProof`, but rule (M) only asks that `a ∧ b ⇒ q` is true in *some* row of the truth table. -/
DefinitionDoc Schuller.IsLooseProof as "IsLooseProof"

/-- `IsLooseProof.nil` : the empty list is a loose proof. -/
DefinitionDoc Schuller.IsLooseProof.nil as "IsLooseProof.nil"

/-- `IsLooseProof.snoc hls hq` : a loose proof with one more line. -/
DefinitionDoc Schuller.IsLooseProof.snoc as "IsLooseProof.snoc"

/-! ### Lecture 2 -/

/-- A type `V` of sets with a membership relation `∈` that satisfies the axioms of the notes: existence of the empty
set, pair set, union set, replacement, power set, infinity, foundation, and that sets with the same elements are equal.
The axiom of choice is not in this list. -/
DefinitionDoc SchullerZF as "ZF universe"

/-- `Pair x y` is the set `{x, y}`. Its rule is `mem_Pair`. -/
DefinitionDoc SchullerZF.Pair as "Pair"

/-- `Single x` is the set `{x}`, which is `{x, x}`. Its rule is `mem_Single`. -/
DefinitionDoc SchullerZF.Single as "Single"

/-- `BigUnion x` is `⋃ x`. Its rule is `mem_BigUnion`. -/
DefinitionDoc SchullerZF.BigUnion as "BigUnion"

/-- `Power x` is `P(x)`, the set of the subsets of `x`. Its rule is `mem_Power`. -/
DefinitionDoc SchullerZF.Power as "Power"

/-- `OPair x y` is the ordered pair of the notes, `(x, y) := {x, {x, y}}`. Its rule is `mem_OPair`. -/
DefinitionDoc SchullerZF.OPair as "OPair"

/-- `IsInductive J` : `∅ ∈ J`, and with every `y ∈ J` also `{y} ∈ J`. -/
DefinitionDoc SchullerZF.IsInductive as "IsInductive"

/-! ### Lecture 3 -/

/-- `h.symm : b = a` for `h : a = b`. It turns an equation around, and an equivalence as well. -/
DefinitionDoc symm as "symm"

/-- `id` is the identity map, `id a = a`. -/
DefinitionDoc id as "id"

/-- `Function.Injective φ` : `∀ a₁ a₂, φ a₁ = φ a₂ → a₁ = a₂`. -/
DefinitionDoc Function.Injective as "Injective"

/-- `Function.Surjective φ` : `∀ b, ∃ a, φ a = b`. -/
DefinitionDoc Function.Surjective as "Surjective"

/-- `Equivalence r` : the relation `r` is reflexive, symmetric and transitive. If `h : Equivalence r`, then `h.refl m`,
`h.symm` and `h.trans` are the three properties. To prove it, use `refine ⟨?_, ?_, ?_⟩`. -/
DefinitionDoc Equivalence as "Equivalence"

/-- `cls r m` is the equivalence class `[m] = {n | r m n}`. Its rule is `mem_cls`. -/
DefinitionDoc Schuller.cls as "cls"

/-- `SameParity m n` : `∃ k, n - m = 2 * k`, for integers `m` and `n`. -/
DefinitionDoc Schuller.SameParity as "SameParity"

/-- Schuller's natural numbers. Every number is `zero` or a successor `S n`. -/
DefinitionDoc Schuller.NN as "NN"

/-- The number `0`. -/
DefinitionDoc Schuller.NN.zero as "zero"

/-- `S n` is the successor of `n`. -/
DefinitionDoc Schuller.NN.S as "S"

/-- `SameDiff (m, n) (p, q)` : `m + q = p + n`. -/
DefinitionDoc Schuller.SameDiff as "SameDiff"

/-- The integers, as classes of pairs of natural numbers under `SameDiff`. -/
DefinitionDoc Schuller.ZZ as "ZZ"

/-- `ZZ.mk m n` is the integer `[(m, n)]`, to be read as `m - n`. -/
DefinitionDoc Schuller.ZZ.mk as "ZZ.mk"

/-! ### Lecture 4 -/

/-- `Set M` is the type of subsets of `M`, i.e. Schuller's `P(M)`. -/
DefinitionDoc Set as "Set"

/-- `Set.univ : Set M` is all of `M`, seen as a subset of itself. -/
DefinitionDoc Set.univ as "univ"

/-- `IsTopology O` : `∅ ∈ O` and `M ∈ O`, and `O` is closed under `∩` of two members and under arbitrary `⋃₀`. -/
DefinitionDoc IsTopology as "IsTopology"

/-- `Fin n` is the set `{0, 1, …, n - 1}` with `n` elements. -/
DefinitionDoc Fin as "Fin"

/-- `min a b` is the smaller one of two numbers. -/
DefinitionDoc Min.min as "min"

/-- `IsFinTopology O` : the same as `IsTopology` for a set with finitely many points `0, 1, …, n - 1`, in a form that
`decide` can check. -/
DefinitionDoc Schuller.IsFinTopology as "IsFinTopology"

/-- `dist x y` is the distance between `x` and `y`. On `ℝ` it is `|x - y|`, and on `ℝᵈ` it is `√(∑ (xᵢ - yᵢ)²)`. -/
DefinitionDoc Dist.dist as "dist"

/-- `Ostd X` is the standard topology on `X`. Its rule is `mem_Ostd`, and `mem_Ostd_real` for `X = ℝ`. -/
DefinitionDoc Schuller.Ostd as "Ostd"

/-- `Metric.ball p r` is the open ball `B_r(p)`. Its rule is `Metric.mem_ball`. -/
DefinitionDoc Metric.ball as "ball"

/-- `Ioo a b` is `(a, b)` : `a < x ∧ x < b`. The letters stand for *open, open*. -/
DefinitionDoc Set.Ioo as "Ioo"

/-- `Ioc a b` is `(a, b]` : `a < x ∧ x ≤ b`. The letters stand for *open, closed*. -/
DefinitionDoc Set.Ioc as "Ioc"

/-- `Ico a b` is `[a, b)` : `a ≤ x ∧ x < b`. The letters stand for *closed, open*. -/
DefinitionDoc Set.Ico as "Ico"

/-- `Icc a b` is `[a, b]` : `a ≤ x ∧ x ≤ b`. The letters stand for *closed, closed*. -/
DefinitionDoc Set.Icc as "Icc"

/-- `Rd d` is `ℝᵈ`. The coordinates of a point `x` are `x 0`, `x 1`, …, `x (d - 1)`. -/
DefinitionDoc Schuller.Rd as "Rd"

/-- `pt a b` is the point `(a, b)` of the plane `Rd 2`. -/
DefinitionDoc Schuller.pt as "pt"

/-- `UnitCircle` is the set of the points `x` of the plane with `x 0 ^ 2 + x 1 ^ 2 = 1`. -/
DefinitionDoc Schuller.UnitCircle as "UnitCircle"

/-- `SameAngle x y` : `∃ n : ℤ, x = y + 2 * π * n`. -/
DefinitionDoc Schuller.SameAngle as "SameAngle"

/-- For `N : Set M`, the inclusion `↥N → M`. A point of `↥N` is a point of `M` with a proof that it
lies in `N`, and `Subtype.val` forgets the proof. -/
DefinitionDoc Subtype.val as "Subtype.val"

/-- `induced N O` is `{U ∩ N | U ∈ O}`, written with pre-images along `N → M`. -/
DefinitionDoc induced as "induced"

/-- `quotientTop q O` is `{U | q ⁻¹' U ∈ O}`. -/
DefinitionDoc Schuller.quotientTop as "quotientTop"

/-- `productTop OA OB` : for every `p ∈ U` there are `S ∈ OA` and `T ∈ OB` with `p ∈ S ×ˢ T` and `S ×ˢ T ⊆ U`. -/
DefinitionDoc Schuller.productTop as "productTop"

/-- The product topology as the notes print it: for every `p ∈ U` there are `S ∈ OA` and `T ∈ OB` with `S ×ˢ T ⊆ U`. -/
DefinitionDoc Schuller.printedProductTop as "printedProductTop"

/-- The product topology on `ℝᵈ`: for every `p ∈ U` there are open sets `S i` of real numbers with `p i ∈ S i`, such that
every `x` with `x i ∈ S i` for all `i` lies in `U`. -/
DefinitionDoc Schuller.productRd as "productRd"

/-- `ConvergesTo O q a` : `∀ U ∈ O, a ∈ U → ∃ N, ∀ n > N, q n ∈ U`. -/
DefinitionDoc Schuller.ConvergesTo as "ConvergesTo"

/-- `IsCont OM ON φ` : `∀ S ∈ ON, φ ⁻¹' S ∈ OM`. -/
DefinitionDoc Schuller.IsCont as "IsCont"

/-! ### Lecture 9 -/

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

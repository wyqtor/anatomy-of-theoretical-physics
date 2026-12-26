import GameApi
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Schuller-native definitions used across the game.

Only the parts of Mathlib that the levels need are imported, which makes the game much smaller and
faster to set up. If a new level needs more, add the import here. -/

/-! ## Lecture 1: logic and proof theory -/

namespace Schuller

/-- Lecture 1: the *nand* operator `p ↑ q`. -/
def Nand (p q : Prop) : Prop := ¬ (p ∧ q)

/-- Propositional formulas over variables `p₀, p₁, p₂, …`. -/
inductive Formula where
  | var  : Nat → Formula
  | neg  : Formula → Formula
  | conj : Formula → Formula → Formula
  | impl : Formula → Formula → Formula

/-- One row of a truth table: a truth value for every variable. -/
abbrev Valuation := Nat → Bool

/-- The truth value of a formula in a given row. -/
def eval (v : Valuation) : Formula → Bool
  | .var n    => v n
  | .neg φ    => !(eval v φ)
  | .conj φ ψ => eval v φ && eval v ψ
  | .impl φ ψ => !(eval v φ) || eval v ψ

/-- A formula that is true in every row of its truth table. -/
def Tautology (φ : Formula) : Prop := ∀ v : Valuation, eval v φ = true

/-- When may `q` be the next line, given the earlier lines? (A) it is an axiom, (T) it is a tautology,
or (M) there are earlier lines `a`, `b` such that `a ∧ b ⇒ q` is a tautology. -/
def ValidLine (ax earlier : List Formula) (q : Formula) : Prop :=
  q ∈ ax ∨ Tautology q ∨
    ∃ a b, a ∈ earlier ∧ b ∈ earlier ∧ Tautology (.impl (.conj a b) q)

/-- `IsProof ax ls`: the finite sequence `ls` is a proof, each line justified by the ones before it. -/
inductive IsProof (ax : List Formula) : List Formula → Prop
  | nil : IsProof ax []
  | snoc {ls : List Formula} {q : Formula} (hls : IsProof ax ls) (hq : ValidLine ax ls q) :
      IsProof ax (ls ++ [q])

/-- `ax ⊢ p`: some proof sequence ends in `p`. -/
def Proves (ax : List Formula) (p : Formula) : Prop := ∃ ls, IsProof ax (ls ++ [p])

/-- A system is consistent if *some* proposition cannot be proven. -/
def Consistent (ax : List Formula) : Prop := ∃ q, ¬ Proves ax q

/-- Rule (M) read literally: `a ∧ b ⇒ q` only has to be true in *some* row. -/
def LooseLine (ax earlier : List Formula) (q : Formula) : Prop :=
  q ∈ ax ∨ Tautology q ∨
    ∃ a b, a ∈ earlier ∧ b ∈ earlier ∧ ∃ v : Valuation, eval v (.impl (.conj a b) q) = true

/-- Proof sequences with the literal reading of (M). -/
inductive IsLooseProof (ax : List Formula) : List Formula → Prop
  | nil : IsLooseProof ax []
  | snoc {ls : List Formula} {q : Formula} (hls : IsLooseProof ax ls) (hq : LooseLine ax ls q) :
      IsLooseProof ax (ls ++ [q])

end Schuller

/-! ## Lecture 2: axiomatic set theory -/

/-- Lecture 2: a "universe of sets" `V` with membership and the ZF axioms (shallow encoding: a
predicate is any Lean predicate). The axiom of choice is *not* included. -/
class SchullerZF (V : Type) where
  mem : V → V → Prop
  ext : ∀ x y : V, (∀ z, mem z x ↔ mem z y) → x = y
  empty : ∃ e : V, ∀ y, ¬ mem y e
  pair : ∀ x y : V, ∃ p : V, ∀ z, mem z p ↔ (z = x ∨ z = y)
  union : ∀ x : V, ∃ u : V, ∀ z, mem z u ↔ ∃ y, mem y x ∧ mem z y
  replacement : ∀ R : V → V → Prop, (∀ x, ∃! y, R x y) →
    ∀ m : V, ∃ i : V, ∀ y, mem y i ↔ ∃ x, mem x m ∧ R x y
  power : ∀ x : V, ∃ y : V, ∀ a, mem a y ↔ ∀ z, mem z a → mem z x
  infinity : ∃ x : V, (∃ e, (∀ y, ¬ mem y e) ∧ mem e x) ∧
    ∀ y, mem y x → ∃ s, (∀ z, mem z s ↔ z = y) ∧ mem s x
  foundation : ∀ x : V, (∃ y, mem y x) → ∃ y, mem y x ∧ ¬ ∃ z, mem z y ∧ mem z x

instance {V : Type} [SchullerZF V] : Membership V V := ⟨fun x z => SchullerZF.mem z x⟩
instance {V : Type} [SchullerZF V] : HasSubset V := ⟨fun x y => ∀ a : V, a ∈ x → a ∈ y⟩

namespace SchullerZF
variable {V : Type} [SchullerZF V]

theorem ext' (x y : V) (h : ∀ z : V, z ∈ x ↔ z ∈ y) : x = y := ext x y h
theorem empty' (V : Type) [SchullerZF V] : ∃ e : V, ∀ y : V, y ∉ e := empty
theorem pair' (x y : V) : ∃ p : V, ∀ z : V, z ∈ p ↔ (z = x ∨ z = y) := pair x y
theorem union' (x : V) : ∃ u : V, ∀ z : V, z ∈ u ↔ ∃ y : V, y ∈ x ∧ z ∈ y := union x
theorem replacement' (R : V → V → Prop) (hR : ∀ x : V, ∃! y : V, R x y) (m : V) :
    ∃ i : V, ∀ y : V, y ∈ i ↔ ∃ x : V, x ∈ m ∧ R x y := replacement R hR m
theorem foundation' (x : V) (h : ∃ y : V, y ∈ x) : ∃ y : V, y ∈ x ∧ ¬ ∃ z : V, z ∈ y ∧ z ∈ x :=
  foundation x h
theorem subset_def (x y : V) : x ⊆ y ↔ ∀ a : V, a ∈ x → a ∈ y := Iff.rfl

/-! Names for the sets whose existence and uniqueness the axioms guarantee. -/

noncomputable instance : EmptyCollection V := ⟨Classical.choose (empty' V)⟩
theorem not_mem_empty (z : V) : z ∉ (∅ : V) := Classical.choose_spec (empty' V) z

/-- The pair set `{x, y}`. -/
noncomputable def Pair (x y : V) : V := Classical.choose (pair' x y)
theorem mem_Pair {x y z : V} : z ∈ Pair x y ↔ z = x ∨ z = y := Classical.choose_spec (pair' x y) z

/-- The singleton `{x} := {x, x}`, which is also Schuller's successor `S(x)`. -/
noncomputable def Single (x : V) : V := Pair x x
theorem mem_Single {x z : V} : z ∈ Single x ↔ z = x := mem_Pair.trans (or_self_iff)

/-- The union `⋃ x`. -/
noncomputable def BigUnion (x : V) : V := Classical.choose (union' x)
theorem mem_BigUnion {x z : V} : z ∈ BigUnion x ↔ ∃ y : V, y ∈ x ∧ z ∈ y :=
  Classical.choose_spec (union' x) z

/-- The power set `P(x)`. -/
noncomputable def Power (x : V) : V := Classical.choose (power x)
theorem mem_Power {x a : V} : a ∈ Power x ↔ a ⊆ x := Classical.choose_spec (power x) a

/-- The ordered pair of the notes, `(x, y) := {x, {x, y}}`. -/
noncomputable def OPair (x y : V) : V := Pair x (Pair x y)
theorem mem_OPair {x y z : V} : z ∈ OPair x y ↔ z = x ∨ z = Pair x y := mem_Pair

/-- `J` contains `∅`, and with every `y` also `{y}`. -/
def IsInductive (J : V) : Prop := (∅ : V) ∈ J ∧ ∀ y : V, y ∈ J → Single y ∈ J

theorem infinity' (V : Type) [SchullerZF V] : ∃ I : V, IsInductive I := by
  obtain ⟨I, ⟨e, he, heI⟩, hS⟩ := (infinity : ∃ x : V, _)
  have h0 : e = ∅ := ext' _ _ fun z => ⟨fun h => absurd h (he z), fun h => absurd h (not_mem_empty z)⟩
  refine ⟨I, h0 ▸ heI, fun y hy => ?_⟩
  obtain ⟨s, hs, hsI⟩ := hS y hy
  have : s = Single y := ext' _ _ fun z => (hs z).trans mem_Single.symm
  exact this ▸ hsI
end SchullerZF

/-! ## Lecture 3: equivalence relations and numbers -/

namespace Schuller

/-- The equivalence class `[m] := {n | m ~ n}`. -/
def cls {M : Type*} (r : M → M → Prop) (m : M) : Set M := {n | r m n}

theorem mem_cls {M : Type*} {r : M → M → Prop} {m n : M} : n ∈ cls r m ↔ r m n := Iff.rfl

/-- `m ~ n` if `n - m` is even. -/
def SameParity (m n : ℤ) : Prop := ∃ k : ℤ, n - m = 2 * k

/-- Schuller's natural numbers: `0`, and the successor `S n` of every `n`. -/
inductive NN where
  | zero : NN
  | S (n : NN) : NN

namespace NN
/-- `Spow n` is the `n`-th power `Sⁿ` of the successor map: `S⁰ = id` and `Sⁿ = S ∘ S^{P(n)}`. -/
def Spow : NN → NN → NN
  | zero => id
  | S n  => S ∘ Spow n
/-- Addition on `NN`: `m + n := Sⁿ(m)`. -/
instance : Add NN := ⟨fun m n => Spow n m⟩
theorem add_zero (m : NN) : m + zero = m := rfl
theorem add_S (m n : NN) : m + S n = S (m + n) := rfl
theorem S_ne_zero (n : NN) : S n ≠ zero := fun h => NN.noConfusion h
end NN

/-- `(m, n) ~ (p, q)` if `m + q = p + n`: the pairs have the same difference. -/
def SameDiff (a b : ℕ × ℕ) : Prop := a.1 + b.2 = b.1 + a.2

theorem sameDiff_equiv : Equivalence SameDiff :=
  ⟨fun _ => rfl, fun h => h.symm, fun {a b c} h k => by unfold SameDiff at *; omega⟩

/-- Schuller's integers: `(ℕ × ℕ)/~`. -/
def ZZ : Type := Quotient (⟨SameDiff, sameDiff_equiv⟩ : Setoid (ℕ × ℕ))

namespace ZZ
/-- The class `[(m, n)]`, to be read as `m - n`. -/
def mk (m n : ℕ) : ZZ := Quotient.mk _ (m, n)
/-- Addition of integers: `[(m,n)] + [(p,q)] := [(m+p, n+q)]`. -/
instance : Add ZZ := ⟨Quotient.map₂ (fun a b => (a.1 + b.1, a.2 + b.2)) (by
  intro a a' h b b' k
  change a.1 + a'.2 = a'.1 + a.2 at h
  change b.1 + b'.2 = b'.1 + b.2 at k
  change (a.1 + b.1) + (a'.2 + b'.2) = (a'.1 + b'.1) + (a.2 + b.2)
  omega)⟩
theorem mk_eq_mk {m n p q : ℕ} : mk m n = mk p q ↔ m + q = p + n := Quotient.eq (r := ⟨SameDiff, _⟩)
theorem mk_add_mk (m n p q : ℕ) : mk m n + mk p q = mk (m + p) (n + q) := rfl
end ZZ

end Schuller

/-! ## Lecture 4: topology -/

/-- Lecture 4, Def. of topology, verbatim. -/
def IsTopology {M : Type*} (O : Set (Set M)) : Prop :=
  ∅ ∈ O ∧ Set.univ ∈ O ∧ (∀ U ∈ O, ∀ V ∈ O, U ∩ V ∈ O) ∧ (∀ C ⊆ O, ⋃₀ C ∈ O)

/-- Lecture 4: the induced (subset) topology on `N`, living on the *type* `↥N`. -/
def induced {M : Type*} (N : Set M) (O : Set (Set M)) : Set (Set N) :=
  {V | ∃ U ∈ O, V = Subtype.val ⁻¹' U}

namespace Schuller

/-- The definition of a topology for a *finite* set `{0, …, n-1}`, in a form that Lean can check by
going through all cases. -/
def IsFinTopology {n : ℕ} (O : Finset (Finset (Fin n))) : Prop :=
  ∅ ∈ O ∧ Finset.univ ∈ O ∧ (∀ U ∈ O, ∀ V ∈ O, U ∩ V ∈ O) ∧ (∀ C ∈ O.powerset, C.sup id ∈ O)

instance {n : ℕ} (O : Finset (Finset (Fin n))) : Decidable (IsFinTopology O) := by
  unfold IsFinTopology; infer_instance

/-- The standard topology: `U` is open if every point of `U` has a ball around it inside `U`. -/
def Ostd (X : Type*) [PseudoMetricSpace X] : Set (Set X) := {U | ∀ p ∈ U, ∃ r > 0, Metric.ball p r ⊆ U}

/-- The set `ℝ^d`, with the distance `√(∑ (yᵢ - xᵢ)²)` of the notes. -/
abbrev Rd (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

theorem mem_Ostd {X : Type*} [PseudoMetricSpace X] {U : Set X} :
    U ∈ Ostd X ↔ ∀ p ∈ U, ∃ r > 0, ∀ x, dist x p < r → x ∈ U := Iff.rfl

theorem mem_Ostd_real {U : Set ℝ} :
    U ∈ Ostd ℝ ↔ ∀ p ∈ U, ∃ r > 0, ∀ x, p - r < x ∧ x < p + r → x ∈ U := by
  refine forall₂_congr fun p _ => exists_congr fun r => and_congr_right fun _ => forall_congr' fun x => ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor
  · intro h k; exact h ⟨by linarith [k.1], by linarith [k.2]⟩
  · intro h k; exact h ⟨by linarith [k.1], by linarith [k.2]⟩

/-! ### Points of the plane and coordinates -/

/-- The point `(a, b)` of the plane `ℝ²`. The coordinates of a point `x : Rd 2` are `x 0` and `x 1`. -/
def pt (a b : ℝ) : Rd 2 := !₂[a, b]

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := rfl
@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := rfl

theorem dist_lt_plane {x y : Rd 2} {r : ℝ} (hr : 0 < r) :
    dist x y < r ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 < r ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hr, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- A coordinate changes at most by the distance. -/
theorem abs_coord_le_dist {d : ℕ} (x p : Rd d) (i : Fin d) : |x i - p i| ≤ dist x p := by
  rw [EuclideanSpace.dist_eq]
  apply Real.le_sqrt_of_sq_le
  rw [← Real.dist_eq]
  exact Finset.single_le_sum (f := fun j => dist (x j) (p j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- If all coordinates change by less than `r / (d + 1)`, the distance is less than `r`. -/
theorem dist_lt_of_coord {d : ℕ} {x p : Rd d} {r : ℝ} (hr : 0 < r)
    (h : ∀ i, |x i - p i| < r / (d + 1)) : dist x p < r := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hq : 0 < r / (d + 1) := div_pos hr hd
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hr]
  have h1 : ∀ i ∈ Finset.univ, dist (x i) (p i) ^ 2 ≤ (r / (d + 1)) ^ 2 := fun i _ => by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i).le 2
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  refine lt_of_le_of_lt h2 ?_
  have h3 : r = (r / (d + 1)) * (d + 1) := by field_simp
  have h4 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h5 : 0 < (r / (d + 1)) ^ 2 := by positivity
  calc (d : ℝ) * (r / (d + 1)) ^ 2 < (d + 1) ^ 2 * (r / (d + 1)) ^ 2 := by
        apply mul_lt_mul_of_pos_right _ h5
        nlinarith
    _ = ((r / (d + 1)) * (d + 1)) ^ 2 := by ring
    _ = r ^ 2 := by rw [← h3]

/-- Finitely many positive numbers have a common positive lower bound. -/
theorem exists_common_radius {d : ℕ} (r : Fin d → ℝ) (h : ∀ i, 0 < r i) : ∃ ε > 0, ∀ i, ε ≤ r i := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, fun i => i.elim0⟩
  · haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    exact ⟨r i, h i, fun j => hi j (Finset.mem_univ j)⟩

/-- The `d`-fold product topology `ℝ × ⋯ × ℝ`. -/
def productRd (d : ℕ) : Set (Set (Rd d)) :=
  {U | ∀ p ∈ U, ∃ S : Fin d → Set ℝ, (∀ i, S i ∈ Ostd ℝ ∧ p i ∈ S i) ∧ ∀ x : Rd d, (∀ i, x i ∈ S i) → x ∈ U}

/-- The relation on `ℝ` that winds the line around the circle. -/
def SameAngle (x y : ℝ) : Prop := ∃ n : ℤ, x = y + 2 * Real.pi * n

/-- The unit circle in the plane. -/
def UnitCircle : Set (Rd 2) := {x | x 0 ^ 2 + x 1 ^ 2 = 1}

/-- The quotient topology, second version of the notes: with `q m = [m]`, a set `U` of classes is
open if its pre-image under `q` is. -/
def quotientTop {M Q : Type*} (q : M → Q) (O : Set (Set M)) : Set (Set Q) := {U | q ⁻¹' U ∈ O}

/-- The product topology on `A × B`. -/
def productTop {A B : Type*} (OA : Set (Set A)) (OB : Set (Set B)) : Set (Set (A × B)) :=
  {U | ∀ p ∈ U, ∃ S ∈ OA, ∃ T ∈ OB, p ∈ S ×ˢ T ∧ S ×ˢ T ⊆ U}

/-- The product topology exactly as the notes print it. -/
def printedProductTop {A B : Type*} (OA : Set (Set A)) (OB : Set (Set B)) : Set (Set (A × B)) :=
  {U | ∀ p ∈ U, ∃ S ∈ OA, ∃ T ∈ OB, S ×ˢ T ⊆ U}

/-- The sequence `q` converges against `a` in the topology `O`. -/
def ConvergesTo {M : Type*} (O : Set (Set M)) (q : ℕ → M) (a : M) : Prop :=
  ∀ U ∈ O, a ∈ U → ∃ N, ∀ n > N, q n ∈ U

/-- `φ` is continuous: pre-images of open sets are open. -/
def IsCont {M N : Type*} (OM : Set (Set M)) (ON : Set (Set N)) (φ : M → N) : Prop :=
  ∀ S ∈ ON, φ ⁻¹' S ∈ OM

end Schuller

/-! ## Lecture 9 -/

/-- Lecture 9: a derivation on an algebra (not assumed associative). -/
def IsDerivation {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (D : A →ₗ[K] A) : Prop :=
  ∀ v w : A, D (v * w) = D v * w + v * D w

/-- Lecture 9: Schuller's directional derivative operator `X_{γ,p}(f) := (f ∘ γ)'(0)`. -/
noncomputable def velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (f : E → ℝ) : ℝ := deriv (f ∘ γ) 0

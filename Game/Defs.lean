import Mathlib

/-! Schuller-native definitions used across the game. -/

/-- Lecture 2: a "universe of sets" `V` with membership and the axioms this game uses (shallow
encoding). Restricted comprehension (`sep`) is an axiom here, while the notes derive it from
replacement. Replacement, power set, infinity and choice are *not* included. -/
class SchullerZF (V : Type) where
  mem : V → V → Prop
  ext : ∀ x y : V, (∀ z, mem z x ↔ mem z y) → x = y
  empty : ∃ e : V, ∀ y, ¬ mem y e
  pair : ∀ x y : V, ∃ p : V, ∀ z, mem z p ↔ (z = x ∨ z = y)
  union : ∀ x : V, ∃ u : V, ∀ z, mem z u ↔ ∃ y, mem y x ∧ mem z y
  sep : ∀ (φ : V → Prop) (x : V), ∃ s : V, ∀ z, mem z s ↔ (mem z x ∧ φ z)
  foundation : ∀ x : V, (∃ y, mem y x) → ∃ y, mem y x ∧ ¬ ∃ z, mem z y ∧ mem z x

instance {V : Type} [SchullerZF V] : Membership V V := ⟨fun x z => SchullerZF.mem z x⟩

namespace SchullerZF
variable {V : Type} [SchullerZF V]
theorem ext' (x y : V) (h : ∀ z : V, z ∈ x ↔ z ∈ y) : x = y := ext x y h
theorem empty' (V : Type) [SchullerZF V] : ∃ e : V, ∀ y : V, y ∉ e := empty
theorem pair' (x y : V) : ∃ p : V, ∀ z : V, z ∈ p ↔ (z = x ∨ z = y) := pair x y
theorem union' (x : V) : ∃ u : V, ∀ z : V, z ∈ u ↔ ∃ y : V, y ∈ x ∧ z ∈ y := union x
theorem sep' (φ : V → Prop) (x : V) : ∃ s : V, ∀ z : V, z ∈ s ↔ (z ∈ x ∧ φ z) := sep φ x
theorem foundation' (x : V) (h : ∃ y : V, y ∈ x) : ∃ y : V, y ∈ x ∧ ¬ ∃ z : V, z ∈ y ∧ z ∈ x :=
  foundation x h
end SchullerZF

/-- Lecture 4, Def. of topology, verbatim. -/
def IsTopology {M : Type*} (O : Set (Set M)) : Prop :=
  ∅ ∈ O ∧ Set.univ ∈ O ∧ (∀ U ∈ O, ∀ V ∈ O, U ∩ V ∈ O) ∧ (∀ C ⊆ O, ⋃₀ C ∈ O)

/-- Lecture 4: the induced (subset) topology on `N`, living on the *type* `↥N`. -/
def induced {M : Type*} (N : Set M) (O : Set (Set M)) : Set (Set N) :=
  {V | ∃ U ∈ O, V = Subtype.val ⁻¹' U}

/-- Lecture 9: a derivation on an algebra (not assumed associative). -/
def IsDerivation {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (D : A →ₗ[K] A) : Prop :=
  ∀ v w : A, D (v * w) = D v * w + v * D w

/-- Lecture 9: Schuller's directional derivative operator `X_{γ,p}(f) := (f ∘ γ)'(0)`. -/
noncomputable def velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (f : E → ℝ) : ℝ := deriv (f ∘ γ) 0

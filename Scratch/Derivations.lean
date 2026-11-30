import Mathlib

/-! Lecture 9, "Algebras and derivations". Schuller's algebras are *not* assumed associative,
so we use `NonUnitalNonAssocRing` – exactly his generality. -/

section
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- Schuller's derivation: linear + Leibniz. -/
def IsDerivation (D : A →ₗ[K] A) : Prop := ∀ v w : A, D (v * w) = D v * w + v * D w

/-- `[D₁, D₂]` is a derivation (Schuller's computation with the four cancelling terms). -/
theorem commutator_isDerivation {D₁ D₂ : A →ₗ[K] A}
    (h₁ : IsDerivation D₁) (h₂ : IsDerivation D₂) :
    IsDerivation (D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁) := by
  unfold IsDerivation at *
  intro v w
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, h₁, h₂, map_add, mul_sub, sub_mul]
  abel

/-- Same statement, done the way a game would force it: no `abel`, only `rw`. -/
theorem commutator_isDerivation' {D₁ D₂ : A →ₗ[K] A}
    (h₁ : IsDerivation D₁) (h₂ : IsDerivation D₂) :
    IsDerivation (D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁) := by
  unfold IsDerivation at *
  intro v w
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    h₂, map_add, h₁, h₁, h₁, map_add, h₂, h₂, sub_mul, mul_sub]
  abel
end

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `End(V)` with the commutator satisfies Jacobi (Schuller: "instructive to check"). -/
theorem jacobi_End (φ ψ χ : Module.End K V) :
    ⁅φ, ⁅ψ, χ⁆⁆ + ⁅ψ, ⁅χ, φ⁆⁆ + ⁅χ, ⁅φ, ψ⁆⁆ = 0 := by
  simp only [Ring.lie_def]
  noncomm_ring

/-- `D_ξ = [ξ, -]` is a derivation of the bracket, via Jacobi + antisymmetry, as in the notes. -/
theorem ad_isDerivation {L : Type*} [LieRing L] (ξ φ ψ : L) :
    ⁅ξ, ⁅φ, ψ⁆⁆ = ⁅⁅ξ, φ⁆, ψ⁆ + ⁅φ, ⁅ξ, ψ⁆⁆ := by
  have J := lie_jacobi ξ φ ψ  -- ⁅ξ,⁅φ,ψ⁆⁆ + ⁅φ,⁅ψ,ξ⁆⁆ + ⁅ψ,⁅ξ,φ⁆⁆ = 0
  rw [← lie_skew ψ ξ, lie_neg, ← lie_skew ψ ⁅ξ, φ⁆] at J
  rw [← sub_eq_zero, ← J]
  abel
end

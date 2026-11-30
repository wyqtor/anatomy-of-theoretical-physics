import Mathlib.Tactic

/-- Schuller's Lecture 2, encoded "shallowly": a type `V` of sets with a membership relation,
and the axioms as fields. -/
class SchullerZF (V : Type) where
  mem : V → V → Prop
  ext : ∀ x y : V, (∀ z, mem z x ↔ mem z y) → x = y
  empty : ∃ e : V, ∀ y, ¬ mem y e
  pair : ∀ x y : V, ∃ p : V, ∀ z, mem z p ↔ (z = x ∨ z = y)
  union : ∀ x : V, ∃ u : V, ∀ z, mem z u ↔ ∃ y, mem y x ∧ mem z y
  sep : ∀ (φ : V → Prop) (x : V), ∃ s : V, ∀ z, mem z s ↔ (mem z x ∧ φ z)
  foundation : ∀ x : V, (∃ y, mem y x) → ∃ y, mem y x ∧ ¬ ∃ z, mem z y ∧ mem z x

namespace SchullerZF
variable {V : Type} [SchullerZF V]

instance : Membership V V := ⟨fun x z => mem z x⟩
example (x z : V) : (z ∈ x) = mem z x := rfl

theorem empty_unique : ∃! e : V, ∀ y : V, y ∉ e := by
  obtain ⟨e, he⟩ := (empty : ∃ e : V, ∀ y, ¬ mem y e)
  refine ⟨e, he, fun e' he' => ext _ _ fun z => ⟨fun h => absurd h (he' z), fun h => absurd h (he z)⟩⟩

theorem russell : ¬ ∃ u : V, ∀ x : V, x ∈ u := by
  rintro ⟨u, hu⟩
  obtain ⟨r, hr⟩ := sep (fun x : V => x ∉ x) u
  have h := hr r
  simp only [show mem r u from hu r, true_and] at h
  exact iff_not_self h

theorem no_two_cycle (a b : V) : ¬ (a ∈ b ∧ b ∈ a) := by
  rintro ⟨hab, hba⟩
  obtain ⟨p, hp⟩ := pair a b
  obtain ⟨y, hy, hdisj⟩ := foundation p ⟨a, (hp a).2 (Or.inl rfl)⟩
  rcases (hp y).1 hy with rfl | rfl
  · exact hdisj ⟨b, hba, (hp b).2 (Or.inr rfl)⟩
  · exact hdisj ⟨a, hab, (hp a).2 (Or.inl rfl)⟩

/-- The leak: no Axiom of Choice was assumed, yet the selector set exists,
because `sep` accepts *any* Lean predicate and Lean's metatheory has `Classical.choice`. -/
theorem choice_for_free (x : V)
    (hne : ∀ a, a ∈ x → ∃ b, b ∈ a)
    (hdisj : ∀ a a', a ∈ x → a' ∈ x → a ≠ a' → ¬ ∃ z, z ∈ a ∧ z ∈ a') :
    ∃ s : V, ∀ a, a ∈ x → ∃! b, b ∈ a ∧ b ∈ s := by
  classical
  obtain ⟨u, hu⟩ := union x
  let c : V → V := fun a => if h : ∃ b, b ∈ a then Classical.choose h else a
  have hc : ∀ a, a ∈ x → c a ∈ a := fun a ha => by
    have h := hne a ha; simp only [c, h, ↓reduceDIte]; exact Classical.choose_spec h
  obtain ⟨s, hs⟩ := sep (fun z => ∃ a, a ∈ x ∧ z = c a) u
  refine ⟨s, fun a ha => ⟨c a, ⟨hc a ha, (hs _).2 ⟨(hu _).2 ⟨a, ha, hc a ha⟩, a, ha, rfl⟩⟩, ?_⟩⟩
  rintro b ⟨hba, hbs⟩
  obtain ⟨-, a', ha', rfl⟩ := (hs b).1 hbs
  by_contra hne'
  exact hdisj a a' ha ha' (fun h => hne' (h ▸ rfl)) ⟨c a', hba, hc a' ha'⟩

end SchullerZF

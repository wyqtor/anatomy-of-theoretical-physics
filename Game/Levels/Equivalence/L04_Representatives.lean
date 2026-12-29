import Game.Metadata
import Game.Levels.Equivalence.L02_ClassEq

World "Equivalence"
Level 4
Title "One representative each"

Introduction "The notes remark: due to the axiom of choice, there is a complete system of representatives, a set `R` that contains exactly one element of every class.

You want to pick from every *class*, not for every *element*. If you picked for elements, two members of the same class might get different picks."

open Schuller

/-- There is a set $R$ that contains exactly one element of each class. -/
Statement representatives {M : Type} {r : M → M → Prop} (h : Equivalence r) :
    ∃ R : Set M, ∀ m, ∃! x, x ∈ R ∧ x ∈ cls r m := by
  Hint "Start with the promise you want to collect: every class has an element.
  `have hne : ∀ c : Set {M}, (∃ m, c = cls {r} m) → ∃ x, x ∈ c := by` and the proof on the next lines, indented."
  Branch
    refine ⟨Set.univ, ?_⟩
    Hint (strict := true) "Taking everyone loses uniqueness if a class has two members. Undo `refine`. Choose once per class, even if it has several names."
  Branch
    refine ⟨∅, ?_⟩
    Hint (strict := true) "Taking nobody leaves every inhabited class without a representative. Undo `refine`. Choose once per class, even if it has several names."
  have hne : ∀ c : Set M, (∃ m, c = cls r m) → ∃ x, x ∈ c := by
    Branch
      intro c packed
      Hint (strict := true) "Unpack `{packed}` to name a representative and replace the class by its definition."
      Hint (strict := true) (hidden := true) "`obtain ⟨m, rfl⟩ := {packed}`"
      obtain ⟨m, rfl⟩ := packed
    rintro c ⟨m, rfl⟩
    exact ⟨m, h.refl m⟩
  choose g hg using hne
  Hint "Now `{g} c hc` is the pick from the class `c`. Which set do all picks form?"
  Hint (hidden := true) "`refine ⟨\{x | ∃ c hc, x = {g} c hc}, ?_⟩`"
  refine ⟨{x | ∃ c hc, x = g c hc}, ?_⟩
  intro m
  refine ⟨g (cls r m) ⟨m, rfl⟩, ⟨⟨cls r m, ⟨m, rfl⟩, rfl⟩, hg (cls r m) ⟨m, rfl⟩⟩, ?_⟩
  Hint "Uniqueness: another element of `R` in this class is the pick of some class `cls {r} m'`."
  Branch
    intro y packed
    Hint (strict := true) "Unpack `{packed}` to recover which class supplied this pick and why the pick also belongs to the class under consideration."
    Hint (strict := true) (hidden := true) "`obtain ⟨⟨c, ⟨m', hm'⟩, hy⟩, hym⟩ := {packed}`"
    obtain ⟨⟨c, ⟨m', hm'⟩, hy⟩, hym⟩ := packed
  rintro y ⟨⟨c, ⟨m', hm'⟩, hy⟩, hym⟩
  have hyc := hg c ⟨m', hm'⟩
  rw [← hy, hm'] at hyc
  Hint "`{y}` lies in both classes. So they are the same class, by the level before last."
  have e : c = cls r m := by
    rw [hm', ← class_eq h hyc, ← class_eq h hym]
  rcases e with rfl
  exact hy

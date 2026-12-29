import Game.Metadata

World "Maps"
Level 1
Title "A map is a relation"

Introduction "In the notes, a map `φ : A → B` *is* a relation `R` such that for each `a` there is exactly one `b` with `R a b`. Only then does it make sense to
write `φ(a)` for that `b`. In Lean, a map is a function and gives you `φ a` directly. Show that every relation of this kind comes from a function."

/-- If for each $a$ there is exactly one $b$ with $R(a,b)$, then there is a map $\varphi$ with $R(a,b) \Leftrightarrow \varphi(a) = b$. -/
Statement relation_to_map {A B : Type} (R : A → B → Prop) (h : ∀ a, ∃! b, R a b) :
    ∃ φ : A → B, ∀ a b, R a b ↔ φ a = b := by
  Hint "`{h}` promises a `b` for every `a`. `choose φ hφ hu using {h}` collects these promises into one function `φ`, with `hφ` saying that it
  works and `hu` saying that nothing else does."
  Branch
    exfalso
    Hint (strict := true) "A unique output for each input is consistent. Equality on one type is an example. Undo `exfalso`. Use `choose` to collect the outputs and keep both parts of the uniqueness claim."
  choose φ hφ hu using h
  refine ⟨φ, ?_⟩
  intro a b
  constructor
  · intro hb
    Hint "`{hu} {a} {b}` compares `{b}` with `{φ} {a}`. Mind the direction of the equation: `.symm` turns one around."
    exact (hu a b hb).symm
  · Branch
      intro packed
      Hint (strict := true) "Use the equation in `{packed}` to replace the output by the chosen value."
      Hint (strict := true) (hidden := true) "`rcases {packed} with rfl`"
      rcases packed with rfl
    rintro rfl
    exact hφ a

NewDefinition symm

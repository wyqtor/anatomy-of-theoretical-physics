import GameApi

/-- Close the goal with a term of exactly its type. -/
TacticDoc exact
/-- Introduce a hypothesis / a universally quantified variable. -/
TacticDoc intro
/-- Destructure hypotheses: `obtain ⟨x, hx⟩ := h`. -/
TacticDoc obtain
/-- Like `obtain`, but on goal binders: `rintro ⟨a, b⟩`. -/
TacticDoc rintro
/-- Case split on a disjunction or substitute equalities: `rcases h with rfl | rfl`. -/
TacticDoc rcases
/-- Supply a term with holes `?_` that become new goals. -/
TacticDoc refine
/-- Rewrite with an equation or iff. -/
TacticDoc rw insert "rw [$,]"
/-- Simplify with a given list of lemmas. -/
TacticDoc simp
/-- Add an intermediate fact. -/
TacticDoc «have» insert "have $_ : $+ := by $;"
/-- Pick the left/right side of a disjunction. -/
TacticDoc left
/-- -/
TacticDoc right
/-- Classical case split. -/
TacticDoc by_cases
/-- Prove set equality pointwise. -/
TacticDoc ext
/-- Unfold a definition. -/
TacticDoc unfold
/-- Close goals in additive commutative groups. -/
TacticDoc abel
/-- Prove two things: `constructor`. -/
TacticDoc constructor
/-- Close a goal that contradicts a hypothesis. -/
TacticDoc exfalso
/-- Apply a lemma whose conclusion matches the goal. -/
TacticDoc apply
/-- Close a goal `a = a`, also when the two sides only agree after unfolding definitions. -/
TacticDoc rfl
/-- From `h : ∀ a, a ∈ x → ∃ b, P a b`, the call `choose c hc using h` produces a *function* `c` that
picks a `b` for every `a`, and `hc`, which says that each pick satisfies `P`. -/
TacticDoc choose

import GameApi

/-- `exact e` closes the goal if `e` is a proof of exactly the goal. A hypothesis `h` is a proof, and so
is a theorem with its arguments, like `h x hx`.

Lean reads a row of arguments from left to right: `g h hp` means `(g h) hp`. If one proof goes inside another, put it in parentheses: `g (h hp)`. -/
TacticDoc exact
/-- `intro x` for a goal `∀ x, …`, and `intro h` for a goal `P → Q` or `¬ P`. You get to assume what
stands on the left, and the goal is what stands on the right. -/
TacticDoc intro
/-- `obtain ⟨hp, hq⟩ := h` splits `h : P ∧ Q` into both proofs.
For `h : ∃ x, P x`, `obtain ⟨x, hx⟩ := h` gives the witness `x` and the proof `hx : P x`.
Type `\<` and `\>` for the brackets or copy `⟨⟩`. -/
TacticDoc obtain
/-- `intro` and `obtain` in one step: `rintro ⟨x, hx⟩`. The pattern `(h1 | h2)` splits an *or*, and the
pattern `rfl` uses an equation right away to replace one side by the other. -/
TacticDoc rintro
/-- `rcases h with h1 | h2` splits a hypothesis `h : P ∨ Q` into two cases. With `rfl` in place of a name,
an equation is used right away. `rcases n with _ | k` asks whether a number is zero or a successor.

An implication `h : P → Q` has no cases. Use it with `apply h`, or give it a proof `hp : P`: then `h hp` is a proof of `Q`. -/
TacticDoc rcases
/-- Like `exact`, but you may leave holes `?_`, and every hole becomes a new goal. For a goal
`∃ x, P x`, write `refine ⟨x, ?_⟩`. -/
TacticDoc refine
/-- `rw [h]` rewrites the goal with an equation or an equivalence `h`, from left to right.
`rw [← h]` goes from right to left, and `rw [h] at h'` rewrites a hypothesis instead of the goal. -/
TacticDoc rw insert "rw [$,]"
/-- Simplifies the goal with a large collection of known equations. `simp only [h1, h2]` uses just the ones in the
list, and `simp at h` simplifies a hypothesis. -/
TacticDoc simp
/-- `have h : P := proof` adds an intermediate fact. With `:= by` you prove it on the following lines, indented.
You may leave out `: P` if the proof says what it proves: `have hq := h hp`. -/
TacticDoc «have» insert "have $_ : $+ := by $;"
/-- With goal `P ∨ Q`, `left` commits to proving `P`. To split an assumption instead, use `rcases`. -/
TacticDoc left
/-- With goal `P ∨ Q`, `right` commits to proving `Q`. If this leaves you stuck, retry the choice. -/
TacticDoc right
/-- `by_cases h : P` splits the proof in two: once with `h : P`, and once with `h : ¬ P`. -/
TacticDoc by_cases
/-- `by_contra h` assumes the opposite of the goal, `h`. The new goal is `False`: find a contradiction. -/
TacticDoc by_contra
/-- `ext x` reduces an equation between sets to `x ∈ A ↔ x ∈ B`. -/
TacticDoc ext
/-- `funext a` reduces an equation between maps, `f = g`, to `f a = g a`. -/
TacticDoc funext
/-- `unfold name` replaces a definition by what it stands for. `unfold name at *` does so everywhere. -/
TacticDoc unfold
/-- Closes goals that only need the rules for `+` and `-`. -/
TacticDoc abel
/-- Splits a goal `P ∧ Q` or `P ↔ Q` into two goals. -/
TacticDoc constructor
/-- Replaces the goal by `False` and keeps the assumptions unchanged. Use it when your evidence already clashes. -/
TacticDoc exfalso
/-- `apply h` for `h : P → Q` and the goal `Q`. What is left to prove is `P`. -/
TacticDoc apply
/-- Closes a goal `a = a`, also if the two sides only agree after unfolding definitions. -/
TacticDoc rfl
/-- From `h : ∀ a, ∃ b, P a b`, the call `choose f hf using h` produces a *function* `f` that
picks a `b` for every `a`, and `hf`, which says that each pick satisfies `P`. This is where the axiom of choice
hides in Lean. -/
TacticDoc choose
/-- Lets the computer check all cases of a finite question, for example a truth table. `decide +kernel` is faster
if there are many cases. -/
TacticDoc decide
/-- Closes a goal that follows from the hypotheses by adding up equations and inequalities and multiplying them
with numbers. It does not multiply hypotheses with each other. -/
TacticDoc linarith
/-- Like `linarith`, but it also tries products of the hypotheses, for goals with squares. -/
TacticDoc nlinarith
/-- `linear_combination a * h + b * k` proves an equation by checking that it is `a` times the equation `h`
plus `b` times the equation `k`. -/
TacticDoc linear_combination
/-- Linear arithmetic for whole numbers, with `+`, `-`, `=`, `<`, `≤` and multiplication by fixed numbers. -/
TacticDoc omega
/-- Calculates with concrete numbers, for example in `1 / 2 < 1`. -/
TacticDoc norm_num
/-- Proves an equation that follows from the rules for `+`, `-` and `*` alone. -/
TacticDoc ring
/-- Clears denominators. It has to know that they are not zero, which it often finds out by itself. -/
TacticDoc field_simp
/-- Proves goals like `0 < s ^ 4` or `0 < 1 / (n + 1)`, by looking at how the expression is built. -/
TacticDoc positivity
/-- Moves a conversion between kinds of numbers inwards: the real number that belongs to the integer `m + n` becomes the
sum of the real numbers that belong to `m` and `n`. -/
TacticDoc push_cast
/-- Like `exact`, but it does not mind whether numbers are seen as natural, whole or real numbers. -/
TacticDoc exact_mod_cast
/-- `induction n` proves a statement about all `n`: once for zero, and once for a successor, where you may assume the
statement for the number before. This assumption is called `n_ih`. For a proof sequence it is the same, line by line. -/
TacticDoc induction

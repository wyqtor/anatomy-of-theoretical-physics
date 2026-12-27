import Game.Metadata

World "Logic"
Level 5
Title "The contrapositive"

Introduction "Schuller proves this theorem by comparing two columns of a truth table. It is also the answer to the
question why `⇒` is defined the way it is.

**Where do the parentheses go?** Right after this theorem, the notes agree on decreasing *binding strength* in the sequence
`¬`, `∧`, `∨`, `⇒`, `⇔`. Lean uses the same order, so `¬ q → ¬ p` means `(¬ q) → (¬ p)`.

Your proofs need one more rule, which is not in the notes. Writing a function next to its input, as in `h hp`, binds stronger than all
of these, and Lean reads such a row from left to right: `g h hp` means `(g h) hp`. If `g` should get the *result* of `h hp`, you have to
say so with parentheses: `g (h hp)`."

/-- $(p \Rightarrow q) \Leftrightarrow (\neg q \Rightarrow \neg p)$. -/
Statement contrapositive (p q : Prop) : (p → q) ↔ (¬ q → ¬ p) := by
  Hint "An equivalence is two implications. `constructor` gives you one goal for each."
  constructor
  · Hint "Assume everything you are allowed to assume. How many times can you `intro`? Remember what `¬ {p}` means."
    Hint (hidden := true) "Three times, because `¬ {p}` means `{p} → False`. `intro hpq hnq hp` does all three at once, and gives each
    assumption a name that you can recognize."
    intro hpq hnq hp
    Hint "You have `{hp}` and the way from `{p}` to `{q}`. Who objects to `{q}`?"
    Hint (hidden := true) "You use an implication by giving it a proof of its left side, so `{hpq} {hp}` is a proof of `{q}`. There are three ways to go on.

    **Forwards:** `have hq := {hpq} {hp}` gives this proof the name `hq`. Then `exact {hnq} hq`.

    **Backwards:** `apply {hnq}` turns the goal `False` into `{q}`, because `¬ {q}` means `{q} → False`. Then `apply {hpq}`.

    **In one line:** `exact {hnq} ({hpq} {hp})`. Without the parentheses, Lean would give `{hpq}` to `{hnq}`, which wants a proof of `{q}` and not an
    implication."
    Branch
      have hq := hpq hp
      Hint "Now you have a proof of `{q}` and a proof of `¬ {q}`."
      Hint (hidden := true) "`exact {hnq} {hq}`"
      exact hnq hq
    Branch
      apply hnq
      Hint "What gives you `{q}`?"
      Hint (hidden := true) "`apply {hpq}`"
      apply hpq
      exact hp
    exact hnq (hpq hp)
  · intro h hp
    Hint "There is no direct way to `{q}`. A proposition is true or false and nothing else, so suppose it is false: `by_contra hnq`."
    by_contra hnq
    Hint "`{h}` takes two inputs, one after the other. Which ones?"
    Hint (hidden := true) "`{h} {hnq}` is a proof of `¬ {p}`, which is again a function, and it waits for `{hp}`. So `exact {h} {hnq} {hp}`.
    No parentheses this time: Lean reads this as `({h} {hnq}) {hp}`, and that is what you want."
    exact h hnq hp

Conclusion "Written in one line, the two halves end with `exact hnq (hpq hp)` and `exact h hnq hp`. The first one needs its parentheses,
because `hpq` has to do its work before `hnq` gets the result. The second one needs none, because `h` takes both inputs itself, one after the other.

Only the second half needed `by_contra`, that is, the rule that every proposition is true or false.
Schuller builds that rule into the definition of a proposition."

NewTactic constructor by_contra «have»

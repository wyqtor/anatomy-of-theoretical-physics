import Game.Metadata

World "Axioms"
Level 4
Title "Choice for free"

Introduction "Here is the leak. The axioms of this world do *not* include the axiom of choice. Schuller's
version of it says: if the elements of `x` are non-empty and mutually disjoint, then some set `s`
contains exactly one element of each element of `x`.

You are about to prove it anyway. While you do, watch for the step that should not be possible."

variable {V : Type} [SchullerZF V]

/-- If the elements of $x$ are non-empty and mutually disjoint, there is a set $s$ with
$\forall a \in x,\ \exists!\, b \in a,\ b \in s$. -/
Statement choice_for_free (x : V) (hne : ∀ a : V, a ∈ x → ∃ b : V, b ∈ a)
    (hdisj : ∀ a a' : V, a ∈ x → a' ∈ x → a ≠ a' → ¬ ∃ z : V, z ∈ a ∧ z ∈ a') :
    ∃ s : V, ∀ a : V, a ∈ x → ∃! b : V, b ∈ a ∧ b ∈ s := by
  Hint "The set `s` will be carved out of a bigger set by comprehension. Every element you want to pick
  is an element of an element of `{x}`. Which axiom collects those?"
  obtain ⟨u, hu⟩ := SchullerZF.union' x
  Hint "Now pick one element from each `a ∈ {x}`. `{hne}` only says that each `a` *has* one.
  `choose c hc using {hne}` turns that into a function `c` that does the picking."
  choose c hc using hne
  Hint "Comprehension needs a predicate that is true of exactly the picked elements. How do you say
  \"`z` is the pick of some `a`\" using `{c}`?"
  Hint (hidden := true) "`obtain ⟨s, hs⟩ := SchullerZF.sep' (fun z => ∃ a, ∃ h : a ∈ {x}, z = {c} a h) {u}`"
  obtain ⟨s, hs⟩ := SchullerZF.sep' (fun z => ∃ a, ∃ h : a ∈ x, z = c a h) u
  Hint "`{s}` is the selector set. Supply it, and take an arbitrary element of `{x}`."
  refine ⟨s, ?_⟩
  intro a ha
  Hint "Which element of `{a}` lies in `{s}`? Supply it, and leave its uniqueness for later."
  Hint (hidden := true) "`refine ⟨{c} {a} {ha}, ⟨{hc} {a} {ha}, ?_⟩, ?_⟩`"
  refine ⟨c a ha, ⟨hc a ha, ?_⟩, ?_⟩
  · Hint "Use `{hs}` from right to left: the pick must lie in `{u}` and satisfy the predicate."
    exact (hs (c a ha)).2 ⟨(hu (c a ha)).2 ⟨a, ha, hc a ha⟩, a, ha, rfl⟩
  · Hint "Suppose `b` is another element of both `{a}` and `{s}`. Being in `{s}`, it is the pick of some `a'`."
    rintro b ⟨hba, hbs⟩
    obtain ⟨-, a', ha', rfl⟩ := (hs b).1 hbs
    Hint "Either `{a'}` is `{a}`, or it is not. What does `{hdisj}` say in the second case?"
    by_cases h : a = a'
    · rcases h with rfl
      rfl
    · exact absurd ⟨c a' ha', hba, hc a' ha'⟩ (hdisj a a' ha ha' h)

Conclusion "So choice came for free, and that is a flaw of the *encoding*, not a theorem of ZF.

The suspicious step was handing `c` to comprehension. In real set theory, the predicate must be a
*formula* written with `∈`, `=`, connectives and quantifiers. Here it may be any Lean predicate, and Lean's own
logic can make choices, which is what `choose` did. Lean keeps a record: `#print axioms` lists
`Classical.choice` for this level. Encoding formulas as data would close the leak, at the price of a
much heavier game."

NewTactic choose by_cases rfl
NewTheorem SchullerZF.union'

import Game.Metadata
import Game.Levels.Axioms

World "Constructions"
Level 12
Title "Choice for free"

Introduction "Here is a leak in this game. The axioms of `SchullerZF` do *not* include the axiom of choice. It says: if the elements of `x` are non-empty and
mutually disjoint, then some set `s` contains exactly one element of each element of `x`.

You are about to prove it anyway. While you do, watch for the step that should not be possible."

open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If the elements of $x$ are non-empty and mutually disjoint, there is a set $s$ with
$\forall a \in x,\ \exists!\, b \in a,\ b \in s$. -/
Statement choice_for_free (x : V) (hne : ∀ a : V, a ∈ x → ∃ b : V, b ∈ a)
    (hdisj : ∀ a a' : V, a ∈ x → a' ∈ x → a ≠ a' → ¬ ∃ z : V, z ∈ a ∧ z ∈ a') :
    ∃ s : V, ∀ a : V, a ∈ x → ∃! b : V, b ∈ a ∧ b ∈ s := by
  Hint "Pick one element from each `a ∈ {x}`. `{hne}` only says that each `a` *has* one.
  `choose c hc using {hne}` turns that into a function `c` that does the picking."
  Branch
    refine ⟨BigUnion x, ?_⟩
    Hint (strict := true) "The union keeps every candidate, including two different elements of the same member. Retry `refine`. Choose one element per member before collecting them."
  choose c hc using hne
  Hint "The set `s` will be carved out of `BigUnion {x}` by comprehension. How do you say \"`z` is the pick of some `a`\" using `{c}`?"
  Hint (hidden := true) "`obtain ⟨s, hs⟩ := comprehension (fun z => ∃ a, ∃ h : a ∈ {x}, z = {c} a h) (BigUnion {x})`"
  obtain ⟨s, hs⟩ := comprehension (fun z => ∃ a, ∃ h : a ∈ x, z = c a h) (BigUnion x)
  Hint "`{s}` is the selector set. Supply it, and take an arbitrary element of `{x}`."
  refine ⟨s, ?_⟩
  intro a ha
  Hint "Which element of `{a}` lies in `{s}`? Supply it, and leave its uniqueness for later."
  Hint (hidden := true) "`refine ⟨{c} {a} {ha}, ⟨{hc} {a} {ha}, ?_⟩, ?_⟩`"
  refine ⟨c a ha, ⟨hc a ha, ?_⟩, ?_⟩
  · Hint "Use `{hs}` from right to left: the pick must lie in the union and satisfy the predicate."
    exact (hs (c a ha)).2 ⟨mem_BigUnion.2 ⟨a, ha, hc a ha⟩, a, ha, rfl⟩
  · Hint "Suppose `b` is another element of both `{a}` and `{s}`. Being in `{s}`, it is the pick of some `a'`."
    Branch
      intro b packed
      Hint (strict := true) "Unpack `{packed}` into membership of the original set and membership of the selector."
      Hint (strict := true) (hidden := true) "`obtain ⟨hba, hbs⟩ := {packed}`"
      obtain ⟨hba, hbs⟩ := packed
    rintro b ⟨hba, hbs⟩
    obtain ⟨-, a', ha', rfl⟩ := (hs b).1 hbs
    Hint "Either `{a'}` is `{a}`, or it is not. What does `{hdisj}` say in the second case?"
    by_cases h : a = a'
    · rcases h with rfl
      Hint "Both sides are the same thing now. The tactic `rfl` closes such goals."
      rfl
    · exact absurd ⟨c a' ha', hba, hc a' ha'⟩ (hdisj a a' ha ha' h)

Conclusion "So choice came for free, and that is a flaw of the *encoding*, not a theorem of ZF.

The suspicious step was handing `c` to comprehension. In real set theory, the predicate must be a *formula* written with `∈`, `=`, connectives and
quantifiers. Here it may be any Lean predicate, and Lean's own logic can make choices, which is what `choose` did. Lean keeps a record: `#print axioms`
lists `Classical.choice` for this level.

One more thing. The notes write the condition on `x` as a formula, and it says something else: it asks that `x` is non-empty, not its elements, and that
`a ∩ b = ∅` also for `a = b`. The version in this level is the one they describe in words."

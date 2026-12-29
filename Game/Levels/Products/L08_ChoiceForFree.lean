import Game.Metadata
import Game.Levels.Products.L07_SetOfPicks

World "Products"
Level 8
Title "Bonus · Choice for free"

Introduction "The axiom of choice: if the members of `x` are non-empty and mutually disjoint, then some set `s` contains exactly one element of each member of `x`.

The axioms of this game do *not* include it. You are about to prove it anyway. While you do, watch for the step that should not be possible.

The plan: `choose` one element from each member, collect the picks with the last level, and check that no member got two."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If the elements of $x$ are non-empty and mutually disjoint, there is a set $s$ with
$\forall a \in x,\ \exists!\, b \in a,\ b \in s$. -/
Statement choice_for_free (x : V) (hne : ∀ a : V, a ∈ x → ∃ b : V, b ∈ a)
    (hdisj : ∀ a a' : V, a ∈ x → a' ∈ x → a ≠ a' → ¬ ∃ z : V, z ∈ a ∧ z ∈ a') :
    ∃ s : V, ∀ a : V, a ∈ x → ∃! b : V, b ∈ a ∧ b ∈ s := by
  Hint "Make a function out of the many *there-is* in `{hne}`."
  Hint (hidden := true) "`choose c hc using {hne}`"
  Branch
    refine ⟨BigUnion x, ?_⟩
    Hint (strict := true) "The union contains every element of every member, not just one of each. Press *Retry* and choose first."
  choose c hc using hne
  Hint "Collect the picks."
  Hint (strict := true) (hidden := true) "`obtain ⟨s, hs⟩ := picks_exist {x} {c} {hc}`"
  obtain ⟨s, hs⟩ := picks_exist x c hc
  Hint (hidden := true) "`refine ⟨{s}, ?_⟩`"
  refine ⟨s, ?_⟩
  Hint (hidden := true) "`intro a ha`"
  Branch
    intro a
    Hint (hidden := true) "`intro ha`"
    intro ha
  intro a ha
  Hint "Which element of `{a}` lies in `{s}`? Offer it. It has to lie in `{a}` and in `{s}`, and it has to be the only one."
  Hint (hidden := true) "`refine ⟨{c} {a} {ha}, ⟨{hc} {a} {ha}, ?_⟩, ?_⟩`"
  refine ⟨c a ha, ⟨hc a ha, ?_⟩, ?_⟩
  · Hint "Use `{hs}` from right to left."
    Hint (hidden := true) "`exact ({hs} ({c} {a} {ha})).2 ⟨{a}, {ha}, rfl⟩`"
    exact (hs (c a ha)).2 ⟨a, ha, rfl⟩
  · Hint "Suppose `b` lies in `{a}` and in `{s}` as well."
    Hint (hidden := true) "`rintro b ⟨hba, hbs⟩`"
    Branch
      Branch
        intro b
        Hint (hidden := true) "`intro h`"
        intro h
      intro b h
      Hint (hidden := true) "`obtain ⟨hba, hbs⟩ := {h}`"
      obtain ⟨hba, hbs⟩ := h
    rintro b ⟨hba, hbs⟩
    Hint "Since `{b}` lies in `{s}`, it is the pick from some member `a'`."
    Hint (hidden := true) "`obtain ⟨a', ha', rfl⟩ := ({hs} {b}).1 {hbs}`"
    obtain ⟨a', ha', rfl⟩ := (hs b).1 hbs
    Hint "Is `{a'}` the same member as `{a}`?"
    Hint (strict := true) (hidden := true) "`by_cases h : {a} = {a'}`"
    by_cases h : a = a'
    · Hint "Then it is the same pick, because `{a}` and `{a'}` are the same set."
      Hint (hidden := true) "`simp [{h}]`"
      Branch
        rcases h with rfl
        rfl
      simp [h]
    · Hint "Then the two members would have an element in common."
      Hint (hidden := true) "`exact absurd ⟨{c} {a'} {ha'}, {hba}, {hc} {a'} {ha'}⟩ ({hdisj} {a} {a'} {ha} {ha'} {h})`"
      exact absurd ⟨c a' ha', hba, hc a' ha'⟩ (hdisj a a' ha ha' h)

Conclusion "So choice came for free, and that is a flaw of the *encoding*, not a theorem of ZF.

The suspicious step was handing `c` to comprehension. In real set theory, the predicate must be a *formula* written with `∈`, `=`, connectives and quantifiers. Here it may be any Lean predicate, and Lean's own logic can make choices, which is what `choose` did. Lean keeps a record: `#print axioms` lists `Classical.choice` for this level.

One more thing. The notes write the condition on `x` as a formula, and it says something else: it asks that `x` is non-empty, not its elements, and that `a ∩ b = ∅` also for `a = b`. The version in this level is the one they describe in words."

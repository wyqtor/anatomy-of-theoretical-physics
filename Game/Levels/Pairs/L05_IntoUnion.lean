import Game.Metadata
import Game.Levels.Pairs.L04_Singleton

World "Pairs"
Level 5
Title "Into a union"

Introduction "The union `u` of a set `r` puts the elements of all the members of `r` into one bag. Its rule is

`hu : ∀ z, z ∈ u ↔ ∃ y, y ∈ r ∧ z ∈ y`.

For example, if `r` is `{{1, 2}, {2, 3}}`, then `u` is `{1, 2, 3}`. Note that `r` itself has only two elements.

To put `z` into the union, name the set in the middle. If `hc : c ∈ r` and `hz : z ∈ c`, the *there-is* on the right has the proof `⟨c, hc, hz⟩`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $b \in r$ and $z \in b$, then $z \in \bigcup r$. -/
Statement (r u b z : V) (hu : ∀ z : V, z ∈ u ↔ ∃ y : V, y ∈ r ∧ z ∈ y) (hb : b ∈ r) (hz : z ∈ b) :
    z ∈ u := by
  Hint "Which rule, in which direction, and which set in the middle?"
  Hint (hidden := true) "`exact ({hu} {z}).2 ⟨{b}, {hb}, {hz}⟩`"
  Branch
    rw [hu z]
    exact ⟨b, hb, hz⟩
  Branch
    apply (hu z).2
    Hint (hidden := true) "`exact ⟨{b}, {hb}, {hz}⟩`"
    exact ⟨b, hb, hz⟩
  exact (hu z).2 ⟨b, hb, hz⟩

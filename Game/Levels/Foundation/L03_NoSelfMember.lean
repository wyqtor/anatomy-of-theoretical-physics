import Game.Metadata
import Game.Levels.Foundation.L02_FoundationSingle

World "Foundation"
Level 3
Title "No set contains itself"

Introduction "The notes call this an immediate consequence. With the last level it is: `x` and `{x}` have nothing in common. What would they have in common if `x ∈ x`?"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- $x \notin x$. -/
Statement no_self_member (x : V) : x ∉ x := by
  Hint (hidden := true) "`intro hx`"
  Branch
    intro hx
  intro hx
  Hint (strict := true) "Contradict `foundation_single {x}`: name an element that lies in `{x}` and in `\{{x}}`."
  Hint (hidden := true) "`exact foundation_single {x} ⟨{x}, {hx}, mem_Single.2 rfl⟩`"
  Branch
    apply foundation_single x
    Hint (hidden := true) "`exact ⟨{x}, {hx}, mem_Single.2 rfl⟩`"
    exact ⟨x, hx, mem_Single.2 rfl⟩
  Branch
    obtain ⟨y, hy, hdisj⟩ := foundation' x ⟨x, hx⟩
    Hint (strict := true) "Foundation may have picked another element, and there is no reason why `{y}` should be `{x}`. Press *Retry* and feed it a set where it has no choice."
  Branch
    obtain ⟨y, hy, hdisj⟩ := foundation' (Single x) ⟨x, mem_Single.2 rfl⟩
    Hint (hidden := true) "`rw [mem_Single] at {hy}`"
    rw [mem_Single] at hy
    Hint (hidden := true) "`rw [{hy}] at {hdisj}`"
    rw [hy] at hdisj
    Hint (hidden := true) "`exact {hdisj} ⟨{x}, {hx}, mem_Single.2 rfl⟩`"
    exact hdisj ⟨x, hx, mem_Single.2 rfl⟩
  exact foundation_single x ⟨x, hx, mem_Single.2 rfl⟩

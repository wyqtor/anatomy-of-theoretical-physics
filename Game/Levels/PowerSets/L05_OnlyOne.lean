import Game.Metadata
import Game.Levels.PowerSets.L04_AllFour

World "PowerSets"
Level 5
Title "Recognise a singleton"

Introduction "The other direction is harder: a subset of `{a, b}` is one of these four, but which one? You need a way to *recognise* a set.

First the singleton. If `a` lies in `c`, and everything in `c` is equal to `a`, then `c = {a}`."



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If $a \in c$ and every element of $c$ is $a$, then $c = \{a\}$. -/
Statement eq_single {a c : V} (ha : a ∈ c) (hc : ∀ z : V, z ∈ c → z = a) : c = Single a := by
  Hint "Two sets are equal if they have the same elements."
  Hint (hidden := true) "`apply ext'`"
  apply ext'
  Hint (hidden := true) "`intro z`"
  intro z
  Hint (hidden := true) "`rw [mem_Single]`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [mem_Single]
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "One of your assumptions says exactly this."
    Hint (hidden := true) "`exact {hc} {z}`"
    Branch
      intro hz
      Hint (hidden := true) "`exact {hc} {z} {hz}`"
      exact hc z hz
    exact hc z
  · Hint (hidden := true) "`intro h`"
    intro h
    Hint (hidden := true) "`rw [{h}]`, then `exact {ha}`"
    rw [h]
    Hint (hidden := true) "`exact {ha}`"
    exact ha

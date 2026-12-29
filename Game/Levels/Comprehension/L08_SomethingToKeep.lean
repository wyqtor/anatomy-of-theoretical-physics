import Game.Metadata
import Game.Levels.Comprehension.L07_NothingToKeep

World "Comprehension"
Level 8
Title "Something to keep"

Introduction "Now there is a `w ∈ m` with the property. Replace the bad ones by `w`. The relation is long, so here is the line to copy. It uses `keep_or_send` for *exactly one*:

```
obtain ⟨s, hs⟩ := replacement' (fun x y => (P x ∧ x = y) ∨ (¬ P x ∧ w = y)) (keep_or_send P w) m
```

Then `z ∈ s` means that `z` came from some `x ∈ m`. Either `x` was kept, or it was sent to `w`. All of this fits into one pattern:

```
rintro ⟨x, hx, (⟨hPx, rfl⟩ | ⟨hn, rfl⟩)⟩
```"



open SchullerZF

variable {V : Type} [SchullerZF V]

/-- If some $w \in m$ has the property $P$, then $\{z \in m \mid P(z)\}$ is a set. -/
Statement comprehension_some (P : V → Prop) (m w : V) (hwm : w ∈ m) (hw : P w) :
    ∃ s : V, ∀ z : V, z ∈ s ↔ (z ∈ m ∧ P z) := by
  Hint (strict := true) (hidden := true) "`obtain ⟨s, hs⟩ := replacement' (fun x y => ({P} x ∧ x = y) ∨ (¬ {P} x ∧ {w} = y)) (keep_or_send {P} {w}) {m}`"
  obtain ⟨s, hs⟩ := replacement' (fun x y => (P x ∧ x = y) ∨ (¬ P x ∧ w = y)) (keep_or_send P w) m
  Hint (hidden := true) "`refine ⟨{s}, ?_⟩`"
  refine ⟨s, ?_⟩
  Hint (hidden := true) "`intro z`"
  intro z
  Hint (hidden := true) "`rw [{hs} {z}]`"
  Branch
    constructor
    Hint (strict := true) "You split a little too early, so you would have to do the next step twice. Press *Retry*, use `rw` first, and split after that."
  rw [hs z]
  Hint (hidden := true) "`constructor`"
  constructor
  · Hint "Where did `{z}` come from?"
    Hint (hidden := true) "`rintro ⟨x, hx, (⟨hPx, rfl⟩ | ⟨hn, rfl⟩)⟩`"
    Branch
      intro h
      Hint (hidden := true) "`obtain ⟨x, hx, (⟨hPx, rfl⟩ | ⟨hn, rfl⟩)⟩ := {h}`"
      obtain ⟨x, hx, (⟨hPx, rfl⟩ | ⟨hn, rfl⟩)⟩ := h
    rintro ⟨x, hx, (⟨hPx, rfl⟩ | ⟨hn, rfl⟩)⟩
    · Hint "`{x}` was kept."
      Hint (hidden := true) "`exact ⟨{hx}, {hPx}⟩`"
      exact ⟨hx, hPx⟩
    · Hint "`{x}` was sent to `{w}`. So the question is whether `{w}` is one of the good ones."
      Hint (hidden := true) "`exact ⟨{hwm}, {hw}⟩`"
      exact ⟨hwm, hw⟩
  · Hint (hidden := true) "`rintro ⟨hz, hPz⟩`"
    Branch
      intro h
      Hint (hidden := true) "`obtain ⟨hz, hPz⟩ := {h}`"
      obtain ⟨hz, hPz⟩ := h
    rintro ⟨hz, hPz⟩
    Hint "Which `x` is replaced by `{z}`? A good one is kept."
    Hint (hidden := true) "`exact ⟨{z}, {hz}, Or.inl ⟨{hPz}, rfl⟩⟩`"
    exact ⟨z, hz, Or.inl ⟨hPz, rfl⟩⟩

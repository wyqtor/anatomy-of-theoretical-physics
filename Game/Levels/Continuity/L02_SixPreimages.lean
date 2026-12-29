import Game.Metadata

World "Continuity"
Level 2
Title "Six pre-images"

Introduction "The example from the notes. `M = {a, b, c}` with `{∅, {b}, {a, c}, M}`, and `N = {1, 2, 3}` with `{∅, {2}, {3}, {1, 3}, {2, 3}, N}`. The map is `φ(a) = 2`, `φ(b) = 1`, `φ(c) = 2`.

Lean starts counting at `0`. So `a, b, c` are `0, 1, 2`, and `1, 2, 3` are `0, 1, 2`, and `φ` is the list of its values, `![1, 0, 1]`.

Write down the six pre-images on paper first."

/-- $\mathrm{preim}_\varphi(S) \in \mathcal O_M$ for all six $S \in \mathcal O_N$. -/
Statement six_preimages :
    ∀ S ∈ ({∅, {1}, {2}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))),
      (Finset.univ.filter fun m : Fin 3 => (![1, 0, 1] : Fin 3 → Fin 3) m ∈ S) ∈
        ({∅, {1}, {0, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by
  decide

NewTactic decide

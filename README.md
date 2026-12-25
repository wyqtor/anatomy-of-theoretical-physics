# Geometric Anatomy: the Game (prototype)

A feasibility prototype: Schuller's GAoTP derivations as Lean Game Server levels.
Pinned to Lean `v4.36.0`, Mathlib `v4.36.0`, GameServer `v4.36.0`.

## Worlds (all levels compile; `MakeGame` validates the game)
- **Axioms** (Lecture 2): uniqueness of ∅, Russell, foundation ⇒ no 2-cycles, choice for free (the leak)
- **Topology** (Lecture 4): chaotic topology, redundancy of `∅ ∈ O`, induced topology (choice-free)
- **TangentSpace** (Lecture 9): commutator of derivations, `X_γ ⊕ X_δ = X_σ` in ℝ^d

## Scratch/ (experiments, not game levels)
- `ZF.lean` – includes `choice_for_free`: the shallow ZF encoding proves AC without an AC axiom
- `Topology.lean` – more of Lecture 4: quotient topology, standard topology on ℝ^d, bridge to Mathlib
- `Derivations.lean` – Lecture 9 algebra: Jacobi for End(V), `[ξ,-]` is a derivation
- `Velocity.lean` – `X_add`, `X_smul` in a normed space
- `ManifoldVelocity.lean` – Schuller's closure-under-⊕ proof on a genuine Mathlib manifold,
  including that σ is differentiable at 0
- `Transcription.lean` – Lean rejecting the transcribed quotient-topology definition (intended error)

## Run
    lake update -R   # fetches GameServer + Mathlib cache
    lake build
Play locally: see lean4game `doc/game/running_locally.md`.
Publish: push to a public GitHub repo, let the Action run, then import at adam.math.hhu.de/import.

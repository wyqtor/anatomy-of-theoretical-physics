# Geometric Anatomy · Logic Lab

Schuller's *Geometric Anatomy of Theoretical Physics* as Lean Game Server levels. Lectures 1 to 4 are complete, with the
topology sheet, and there are two levels from Lecture 9: 144 levels in 15 worlds.
Pinned to Lean `v4.36.0`, Mathlib `v4.36.0`, GameServer `v4.36.0`.

## Play Logic Lab

The `browser-version` branch publishes `geometric-anatomy.game` to the [browser release](https://github.com/wyqtor/anatomy-of-theoretical-physics/releases/tag/browser) after the sample solutions pass. Sites using the automatic updater can check for it at `/_updates`.

**Local browser playtest.** Open a [successful Logic Lab browser run](https://github.com/wyqtor/anatomy-of-theoretical-physics/actions/workflows/logic-lab.yml?query=branch%3Alogic-lab) while signed in to GitHub. Under Artifacts, download `logic-lab` and extract the entire zip. Run `py play.py` on Windows or `python3 play.py` on macOS and Linux from that directory. The launcher uses Python 3.9+ with no installed packages. Keep its window open and use a recent desktop Edge or Chrome at [127.0.0.1:8765](http://127.0.0.1:8765/). Stop with Ctrl+C. Game progress lives in that browser profile. The download stays available for 14 days after each build. No upload or deployment is needed.

**Codespaces.** Start a [new Codespace on `logic-lab`](https://codespaces.new/wyqtor/anatomy-of-theoretical-physics/tree/logic-lab). Wait for the first build, then open the forwarded port 3000 and choose **Logic 1 · Proofs and cases**. The first launch may take several minutes. Stop the Codespace after playing to stop using compute time.

The original 16 Logic results are still here. The other 14 levels introduce a smaller step or bring an old idea back in a new setting. The bosses in Proofs and cases (9), Implication and NAND (9) and Quantifiers and choice (11) start with all hints hidden. Try to solve them before opening help. The [previous 16-level Logic version](https://github.com/wyqtor/anatomy-of-theoretical-physics/tree/72b77c552eea3aeacaa8d49a7237d6d68c11a153) remains available for comparison. Logic Lab uses a separate game ID so renumbered puzzles cannot load the wrong saved proofs. Links to the previous game open the Logic Lab map.

This playtest groups the same 30 lessons into three worlds. Each has a natural
pause before the second topic. The game ID and proof order are unchanged.
The browser reads saves and bookmarks from both earlier Logic Lab layouts.
The asterisk still marks the first world awaiting a full revision.

| Original Logic levels | Playtest world | Same level numbers | Moved levels from the six-world map |
| --- | --- | --- | --- |
| 1–9 | 1 · Proofs and cases | `Logic` 1–5 | `Cases` 1–4 → 6–9 |
| 10–19 | 2 · Implication and NAND | `Contraposition` 1–4 | `Gates` 1–6 → 5–10 |
| 20–30 | 3 · Quantifiers and choice | `Quantifiers` 1–5 | `Witnesses` 1–6 → 6–11 |

## What is covered

Every statement that the notes prove in Lectures 1 to 4, most of the ones they leave to the reader, and every question of the topology
sheet that asks for a decision about a concrete example.

Not covered:

- Gödel's theorem (Lecture 1), which the notes state without proof
- that every logical operator of *any* number of variables can be built from nand (Lecture 1); the levels do ¬, ∧, ∨ and ⇒
- the construction of ℝ (Lecture 3), which the notes only sketch; from Lecture 4 on, ℝ is Mathlib's
- that the circle in the plane is homeomorphic to ℝ/~ (Lecture 4), which the notes do not claim to prove
- a few one-line examples with concrete numbers, such as `S(2) = 3` and `(2, 3) ~ (4, 6)` (Lecture 3)
- exercise 1 of the topology sheet (true or false?); most of its mathematical items appear as levels anyway

## Where the notes need a correction

- Lecture 2: `x × y ⊆ P(P(⋃{x, y}))` fails for the notes' own pair `(a, b) := {a, {a, b}}`. There is a level that shows it, and one that builds
  the product from a larger power set.
- Lecture 2: the formal condition in the axiom of choice asks that `x` is non-empty instead of its elements, and does not exclude `a = b`.
- Lecture 2: the set from the axiom of infinity contains ℕ but does not have to be equal to it.
- Lecture 3: *sibling* is not a relation that is symmetric and transitive but not reflexive (Equivalence, level 1).
- Lecture 4: the definition of the product topology lacks `p ∈ S × T`. As printed, it makes every set open (NewTopologies, level 9).
- Lecture 4: the quotient topology consists of the `U ⊆ M/~`, not `U ∈ M/~`.

## Levels

### Logic 1 · Proofs and cases (`Logic`, 9 levels)

1. A first tautology
2. Which proof fits?
3. Two facts in one
4. Run an implication backwards
5. Two links in a chain
6. Which side can you prove?
7. Or does not care about order
8. From a contradiction, anything
9. Boss · The silent port

### Logic 2 · Implication and NAND (`Contraposition`, 10 levels)

1. Both parts, in reverse
2. The missing log entry
3. A classical step
4. The contrapositive
5. One gate, two identical inputs
6. Inverting the output
7. The unknown switch
8. Invert both inputs
9. Boss · The last gate
10. How many gates are possible?

### Logic 3 · Quantifiers and choice (`Quantifiers`, 11 levels)

1. An arbitrary reading
2. Choose after seeing the input
3. Keep the same witness
4. What existence means
5. No counterexample
6. One key for every door
7. Commit before the input
8. The swap that fails
9. What makes a witness unique?
10. A keyring is a function
11. Boss · The detector array

### Lecture 1: what is a proof? (`ProofTheory`, 7 levels)

1. Rule (M) keeps tautologies
2. Every line is a tautology
3. Provable means tautology
4. A contradiction proves everything
5. Tautologies are useless as axioms
6. Propositional logic is consistent
7. Bonus: a careless rule (M)

### Lecture 2: the ZF axioms (`Axioms`, 10 levels)

1. Only one empty set
2. Equal means included both ways
3. Russell's paradox
4. Pairs have no order
5. A set with three elements
6. Replace the bad ones
7. Restricted comprehension
8. No set of all sets
9. The complement
10. The intersection

### Lecture 2: building with sets (`Constructions`, 12 levels)

1. The natural numbers exist
2. The successor is injective
3. Zero is not a successor
4. The subsets of a pair
5. All four are subsets
6. No set contains itself
7. No membership loops
8. Cancelling in a pair
9. Ordered pairs
10. The Cartesian product
11. A mistake in the notes
12. Choice for free

### Lecture 3: maps (`Maps`, 12 levels)

1. A map is a relation
2. Composition is associative
3. A bijection has an inverse
4. There is only one inverse
5. Only bijections have inverses
6. Pre-images of nothing and everything
7. Pre-images respect differences
8. Pre-images respect unions
9. Pre-images respect intersections
10. ℕ is infinite
11. Finite sets are not infinite
12. Every infinite set has a hotel

### Lecture 3: equivalence relations (`Equivalence`, 8 levels)

1. Are you your own sibling?
2. Every member speaks for its class
3. Equal or disjoint
4. One representative each
5. Even differences
6. Exactly two classes
7. Addition is well defined
8. Division is not

### Lecture 3: ℕ, ℤ and ℚ (`Numbers`, 15 levels)

1. 2 + 1 and 1 + 2
2. Zero from the left
3. Moving the successor
4. Addition is commutative
5. Addition is associative
6. No way back to zero
7. Differences without subtraction
8. Adding integers
9. 2 + (−3) = −1
10. Now there are inverses
11. ℕ inside ℤ
12. Fractions: transitivity
13. Adding fractions
14. Multiplying fractions
15. ℤ inside ℚ

### Lecture 4: topological spaces (`Topology`, 10 levels)

1. The chaotic topology
2. The discrete topology
3. The coarsest and the finest
4. Half of axiom (i) is redundant
5. Three points
6. How many topologies?
7. Sheet: is it a topology? (1)
8. Sheet: is it a topology? (2)
9. Open and closed
10. Open, closed, neither

### Lecture 4: the standard topology (`StandardTopology`, 13 levels)

1. Axiom (i)
2. Axiom (ii)
3. Axiom (iii)
4. It is a topology
5. Open intervals are open
6. Sheet: two intervals
7. Sheet: one end too many
8. Sheet: the other two
9. Open balls are open
10. Points are closed
11. Sheet: outside of a disc
12. Sheet: a disc with some of its edge
13. Sheet: a segment in the plane

### Lecture 4: new topologies from old (`NewTopologies`, 12 levels)

1. The induced topology
2. Open in a smaller space
3. The quotient topology
4. Two definitions, one topology
5. Winding up the line
6. Points on the circle are closed
7. Never alone on the circle
8. Points on the circle are not open
9. A missing condition
10. The product topology
11. A box in every ball
12. A ball in every box

### Lecture 4: convergence (`Convergence`, 5 levels)

1. Everything converges to everything
2. Only constants converge
3. The definition you know
4. 1 − 1/(n+1) converges to 1
5. The same sequence does not converge

### Lecture 4: continuity (`Continuity`, 8 levels)

1. Continuity for free
2. Six pre-images
3. One after the other
4. From open sets to ε and δ
5. And back
6. Pairing the open sets
7. Sheet: the identity, twice
8. Sheet: a function with a jump

### Lecture 9: tangent spaces (`TangentSpace`, 2 levels)

1. The commutator of derivations
2. Adding velocities

## How the files are organised

- `Game/Defs.lean`: the definitions, close to the wording of the notes, and a few estimates that the levels use
- `Game/Levels/<World>/`: one file for each level
- `Game/Doc/`: the reference pages that the player sees. `Levels.lean` has one for each theorem that a level proves.

By default, the game only lets a player use tactics and theorems that have been introduced. So a new level has to list what it needs in
`NewTactic`, `NewTheorem` or `NewDefinition`, unless an earlier world does it already. If the same item is introduced in two worlds, every later world that uses it depends on
both.

If a level uses a theorem from an earlier level of the same world, import that level. If the theorem comes from another world, import the
whole world (`import Game.Levels.Maps`, not one of its levels), or that world loses its title and introduction on the map.

## Scratch/ (experiments, not game levels)
These files import all of Mathlib. In a codespace, run `lake exe cache get` first to download the rest of it.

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

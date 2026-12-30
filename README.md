# Geometric Anatomy · Logic Lab

Schuller's *Geometric Anatomy of Theoretical Physics* as Lean Game Server levels. Lectures 1 to 4 are complete, with the
topology sheet, and there are two levels from Lecture 9: 236 levels in 28 worlds.
Pinned to Lean `v4.36.0`, Mathlib `v4.36.0`, GameServer `v4.36.0`.

## Play Logic Lab

The `browser-version` branch publishes `geometric-anatomy.game` to the [browser release](https://github.com/wyqtor/anatomy-of-theoretical-physics/releases/tag/browser) after the sample solutions pass. Sites using the automatic updater can check for it at `/_updates`. The game shows its version and the date of the last change to the left of the map, and the release page names the newest one.

**Local browser playtest.** Open a [successful Logic Lab browser run](https://github.com/wyqtor/anatomy-of-theoretical-physics/actions/workflows/logic-lab.yml?query=branch%3Alogic-lab) while signed in to GitHub. Under Artifacts, download `logic-lab` and extract the entire zip. Run `py play.py` on Windows or `python3 play.py` on macOS and Linux from that directory. The launcher uses Python 3.9+ with no installed packages. Keep its window open and use a recent desktop Edge or Chrome at [127.0.0.1:8765](http://127.0.0.1:8765/). Stop with Ctrl+C. Game progress lives in that browser profile. The download stays available for 14 days after each build. No upload or deployment is needed.

**Codespaces.** Start a [new Codespace on `logic-lab`](https://codespaces.new/wyqtor/anatomy-of-theoretical-physics/tree/logic-lab). Wait for the first build, then open the forwarded port 3000 and choose **Logic 1 · If, then**. The first launch may take several minutes. Stop the Codespace after playing to stop using compute time.

## How Lectures 1 and 2 are built

151 short levels, written along the lines of Justin Skycak's *The Math Academy Way*:

- **One new thing per level.** The introduction shows a worked example with other letters. The level asks for the same move.
- **Layers.** A level uses what came before it, and names the earlier level when an idea returns after a while.
- **Bosses** end most worlds. They bring no new move and start with all hints hidden.
- **Quizzes** (`QuizLogic`, `QuizSets`) show no hints that contain commands. Each hint names the level to go back to. They work best a day or two later.
- **Side roads.** `Nand`, `Proofs` and `Consistency` can wait. Nothing else depends on them.

Every theorem from the earlier layouts is still there with the same statement. Saved proofs, drafts and bookmarks from all earlier Logic Lab layouts
move to the new places when the page loads (`browser/logic-worlds.mjs`).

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

### Logic 1 · If, then (`Implication`, 9 levels)

1. Assume it, hand it in
2. Two assumptions
3. Use an implication
4. A rule with two inputs
5. Where the parentheses go
6. Two links in a chain
7. Name what you have found
8. Start from the goal
9. Boss · One input, two rules

### Logic 2 · And, or (`AndOr`, 9 levels)

1. Use an and
2. A fact and a rule
3. Prove an and
4. Prove an and in one line
5. An and inside an and
6. Prove an or
7. Use an or
8. Two roads, one goal
9. Boss · And over or

### Logic 3 · Not (`Negation`, 6 levels)

1. Use a not
2. From a contradiction, anything
3. Prove a not
4. The missing log entry
5. Not either
6. Boss · The silent port

### Logic 4 · If and only if (`Classical`, 10 levels)

1. Prove an equivalence
2. Use one direction
3. Replace equals by equals
4. Argue by contradiction
5. The other half
6. The contrapositive
7. One row at a time
8. Pick a side in each row
9. An implication in disguise
10. Boss · Not both

### Logic · NAND gates (`Nand`, 6 levels)

1. How many gates are possible?
2. Open the box
3. Not from nand
4. And from nand
5. Or from nand
6. Boss · Implication from nand

### Logic 5 · For all, there is (`Predicates`, 11 levels)

1. Use a for-all
2. Prove a for-all
3. Prove a there-is
4. The answer may depend on the question
5. Let Lean do the arithmetic
6. Use a there-is
7. Introduce and unpack at once
8. No example at all
9. There must be one
10. Schuller's definition of there-is
11. Boss · No counterexample

### Logic 6 · Order, uniqueness, choice (`Order`, 11 levels)

1. One key for every door
2. Choose first
3. Two equations that can't both hold
4. The swap that fails
5. Use an equation
6. Exactly one, the short way
7. Exactly one, the long way
8. Two definitions, one meaning
9. Lean's exactly one
10. A key ring is a function
11. Boss · The detector array

### Lecture 1: what is a proof? (`Proofs`, 8 levels)

1. True in every row
2. One bad row is enough
3. Rule (M) keeps tautologies
4. Reason (A): an axiom
5. Reason (T): a tautology
6. Two axioms on two lines
7. Reason (M): from two earlier lines
8. Boss · A contradiction proves everything

### Lecture 1: propositional logic is consistent (`Consistency`, 7 levels)

1. Induction on a proof
2. Tautologies are useless as axioms
3. An old line or the new one
4. Every line is a tautology
5. Provable means tautology
6. Boss · Propositional logic is consistent
7. Bonus · A careless rule (M)

### Quiz · Lecture 1 (`QuizLogic`, 6 levels)

1. Problem 1
2. Problem 2
3. Problem 3
4. Problem 4
5. Problem 5
6. Problem 6, a hard one

### Sets 1 · Elements and equality (`Sets`, 5 levels)

1. What a subset is
2. The first axiom: same elements, same set
3. Equal means included both ways
4. Two empty sets are equal
5. Boss · Only one empty set

### Sets 2 · Pairs and unions (`Pairs`, 9 levels)

1. Put an element in
2. What an element must be
3. Pairs have no order
4. A set with one element
5. Into a union
6. Out of a union
7. Which member was it?
8. The union of two sets
9. Boss · Three objects, one set

### Sets 3 · Russell and replacement (`Comprehension`, 9 levels)

1. A sentence that denies itself
2. Russell's paradox
3. The axiom of replacement
4. Write down a relation
5. Replace the bad ones: the good case
6. Replace the bad ones: both cases
7. Nothing to keep
8. Something to keep
9. Restricted comprehension

### Sets 4 · Carving out sets (`Carving`, 6 levels)

1. The common part of two sets
2. The complement
3. The barber
4. In every member, so in the union
5. The intersection of many sets
6. Boss · No set of all sets

### Sets 5 · Names and power sets (`PowerSets`, 9 levels)

1. What is certainly in there
2. The empty set is a subset
3. Element of, subset of
4. Four candidates
5. Recognise a singleton
6. Recognise a pair
7. The subsets of a singleton
8. One in, one out
9. Boss · The subsets of a pair

### Sets 6 · Infinity and the numbers (`Infinity`, 6 levels)

1. The successor is injective
2. Zero is not a successor
3. Inductive sets
4. What two inductive sets have in common
5. What all inductive sets have in common
6. Boss · The natural numbers exist

### Sets 7 · Foundation and ordered pairs (`Foundation`, 10 levels)

1. Nothing in common
2. Force foundation's hand
3. No set contains itself
4. Two possible picks
5. No membership loops
6. Cancelling in a pair
7. A pair is not its own element
8. The strange scenario
9. What is in an ordered pair
10. Boss · Ordered pairs

### Sets 8 · Products and choice (`Products`, 8 levels)

1. A pair in the power set
2. Where ordered pairs live
3. The Cartesian product
4. What the notes would need
5. Boxes in boxes
6. Boss · A mistake in the notes
7. The set of picks
8. Bonus · Choice for free

### Quiz · Lecture 2 (`QuizSets`, 6 levels)

1. Problem 1
2. Problem 2
3. Problem 3
4. Problem 4
5. Problem 5
6. Problem 6, a hard one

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

## Tests

- `python3 Test/unlocked.py`: replays every sample solution under the normal rules, where a tactic or theorem that has not been introduced yet is an error
- `lake env lean Test/FollowHints.lean`: finishes the levels of Lectures 1 and 2 with nothing but the hidden hints, and reports hints that stay on screen after they have been used
- `lake env lean Test/LogicLab.lean`: takes some typical wrong turns and checks which hint appears
- `node --test browser/logic-worlds.test.mjs`: saved games and bookmarks from earlier layouts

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

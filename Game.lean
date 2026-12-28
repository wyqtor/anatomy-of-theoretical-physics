import Game.Levels.Logic
import Game.Levels.Cases
import Game.Levels.Contraposition
import Game.Levels.Gates
import Game.Levels.Quantifiers
import Game.Levels.Witnesses
import Game.Levels.ProofTheory
import Game.Levels.Axioms
import Game.Levels.Constructions
import Game.Levels.Maps
import Game.Levels.Equivalence
import Game.Levels.Numbers
import Game.Levels.Topology
import Game.Levels.StandardTopology
import Game.Levels.NewTopologies
import Game.Levels.Convergence
import Game.Levels.Continuity
import Game.Levels.TangentSpace

Title "Geometric Anatomy · Logic Lab"
Introduction "
Frederic Schuller's *Lectures on the Geometric Anatomy of Theoretical Physics*, as a game. Prove statements from the lectures and practise the steps behind them. Lean checks each move.

Lectures 1 to 4 are complete: every statement that the notes prove, most of those that they leave to you (*it is easy to check*), and the topology sheet. After that comes a
glimpse of Lecture 9.

**If you have never used Lean**, start with *Logic 1 · First proofs*. Lecture 1 opens with six short worlds. Their 30 levels include three boss proofs that use only tools you already have.

**Evidence.** From your first implication to a fault diagnosis in *First proofs* and *Proof by cases*.

**Circuits.** Build proofs in both directions and reconstruct implication from NAND in *Contraposition* and *NAND gates*. Count the possible truth tables.

**Quantifiers.** Choose witnesses and certify an entire detector array in *Quantifiers* and *Choosing witnesses*.

The asterisk on the map marks the next world due for revision.

**If you are stuck**, there is usually a hint, and often a second one that you have to click on. Open it for a concrete next step.

**Where the notes are wrong**, there is a level about it. You will find out for yourself.
"

Info "
Based on the lecture notes of Frederic Schuller's course and on the topology sheet of the WE-Heraeus International Winter School on Gravity and Light.

What is not in here from Lectures 1 to 4:

- Gödel's theorem, which the notes state without proof
- the construction of `ℝ`, which the notes only sketch; from Lecture 4 on, `ℝ` is Lean's own
- that the circle in the plane and the circle as a quotient of the line are the same space
"

Dependency Logic → Cases → Contraposition → Gates → Quantifiers → Witnesses
Dependency Witnesses → ProofTheory
Dependency Witnesses → Axioms → Constructions
Dependency Witnesses → Maps → Equivalence → Numbers
Dependency Maps → Topology → StandardTopology → NewTopologies
Dependency StandardTopology → Convergence → Continuity → TangentSpace

Languages "en"
CaptionShort "Geometric Anatomy · Logic Lab"
CaptionLong "Schuller's Geometric Anatomy of Theoretical Physics, Lectures 1 to 4, one proof at a time."
CoverImage "images/cover.png"

MakeGame

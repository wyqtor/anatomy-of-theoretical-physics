import Game.Levels.Logic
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

Title "Geometric Anatomy: the Game"
Introduction "
Frederic Schuller's *Lectures on the Geometric Anatomy of Theoretical Physics*, as a game. Every level is a statement from the notes, and you
prove it. Lean checks each step.

Lectures 1 to 4 are complete: every statement that the notes prove, most of those that they leave to you (*it is easy to check*), and the topology sheet. After that comes a
glimpse of Lecture 9.

**If you have never used Lean**, start with the world *Lecture 1: logic*. It introduces the commands one at a time.

**If you are stuck**, there is usually a hint, and often a second one that you have to click on. The second one gives the exact command.

**Where the notes are wrong**, there is a level about it. You will find out for yourself.
"

Info "
Based on the lecture notes of Frederic Schuller's course and on the topology sheet of the WE-Heraeus International Winter School on Gravity and Light.

What is not in here from Lectures 1 to 4:

- Gödel's theorem, which the notes state without proof
- the construction of `ℝ`, which the notes only sketch; from Lecture 4 on, `ℝ` is Lean's own
- that the circle in the plane and the circle as a quotient of the line are the same space
"

Dependency Logic → ProofTheory
Dependency Logic → Axioms → Constructions
Dependency Logic → Maps → Equivalence → Numbers
Dependency Maps → Topology → StandardTopology → NewTopologies
Dependency StandardTopology → Convergence → Continuity → TangentSpace

Languages "en"
CaptionShort "Schuller's GAoTP in Lean"
CaptionLong "Schuller's Geometric Anatomy of Theoretical Physics, Lectures 1 to 4, one proof at a time."
CoverImage "images/cover.png"

MakeGame

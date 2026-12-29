import Game.Levels.Implication
import Game.Levels.AndOr
import Game.Levels.Negation
import Game.Levels.Classical
import Game.Levels.Nand
import Game.Levels.Predicates
import Game.Levels.Order
import Game.Levels.Proofs
import Game.Levels.Consistency
import Game.Levels.QuizLogic
import Game.Levels.Sets
import Game.Levels.Pairs
import Game.Levels.Comprehension
import Game.Levels.Carving
import Game.Levels.PowerSets
import Game.Levels.Infinity
import Game.Levels.Foundation
import Game.Levels.Products
import Game.Levels.QuizSets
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

**If you have never used Lean**, start with *Logic 1 · If, then*. Nothing is assumed.

**Lectures 1 and 2 are a course in small steps.** Each level adds one new thing, shows you a worked example of it, and then it is your turn. Most proofs take one to six lines. Later levels use what you have learned without explaining it again. The last level of a world is a *boss*: it brings everything together, and there you decide yourself what to use.

**If you are stuck**, there is usually a hint, and nearly always a second one that you have to click on, with the exact next step. In a boss level, try for a while before you open it.

**Two quizzes** mix the problems and give no commands away. Do each of them a day or two after you finish the lecture. That feels harder, and it is what makes things stay. Nothing waits for the quizzes, for *NAND gates* or for *What is a proof?*, so they are also good for a short session.

**Where the notes are wrong**, there is a level about it. You will find out for yourself.
"

Info "
Based on the lecture notes of Frederic Schuller's course and on the topology sheet of the WE-Heraeus International Winter School on Gravity and Light.

What is not in here from Lectures 1 to 4:

- Gödel's theorem, which the notes state without proof
- the construction of `ℝ`, which the notes only sketch; from Lecture 4 on, `ℝ` is Lean's own
- that the circle in the plane and the circle as a quotient of the line are the same space
"

Dependency Implication → AndOr → Negation → Classical → Predicates → Order
Dependency Classical → Nand
Dependency Predicates → Proofs → Consistency
Dependency Order → QuizLogic
Dependency Order → Sets → Pairs → Comprehension → Carving → PowerSets → Infinity → Foundation → Products → QuizSets
Dependency Order → Maps → Equivalence → Numbers
Dependency Maps → Topology → StandardTopology → NewTopologies
Dependency StandardTopology → Convergence → Continuity → TangentSpace

Languages "en"
CaptionShort "Geometric Anatomy · Logic Lab"
CaptionLong "Schuller's Geometric Anatomy of Theoretical Physics, Lectures 1 to 4, one proof at a time."
CoverImage "images/cover.png"

MakeGame

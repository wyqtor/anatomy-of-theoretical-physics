import Game.Levels.Axioms.L01_EmptyUnique
import Game.Levels.Axioms.L02_TwoInclusions
import Game.Levels.Axioms.L03_Russell
import Game.Levels.Axioms.L04_PairSymm
import Game.Levels.Axioms.L05_ThreeElements
import Game.Levels.Axioms.L06_FunctionalRelation
import Game.Levels.Axioms.L07_Comprehension
import Game.Levels.Axioms.L08_NoUniverse
import Game.Levels.Axioms.L09_Complement
import Game.Levels.Axioms.L10_Intersection

World "Axioms"
Title "Lecture 2: the ZF axioms"

Introduction "Schuller builds set theory on first-order logic. Lean is built on type theory instead, so here the axioms are *hypotheses* about a
type `V` whose terms are called sets.

This world goes from the empty set to the principle of restricted comprehension, which the notes derive from the axiom of replacement."

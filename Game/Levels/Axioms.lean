import Game.Levels.Axioms.L01_EmptyUnique
import Game.Levels.Axioms.L02_Russell
import Game.Levels.Axioms.L03_NoTwoCycle
import Game.Levels.Axioms.L04_ChoiceForFree

World "Axioms"
Title "Lecture 2: the ZF axioms"

Introduction "Schuller builds set theory on first-order logic. Lean is built on type theory instead,
so here the axioms are *hypotheses* about a type `V` of sets. That encoding has a leak, which the
last level of this world exposes."

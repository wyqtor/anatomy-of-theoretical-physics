import Game.Levels.Proofs.L01_EveryRow
import Game.Levels.Proofs.L02_OneBadRow
import Game.Levels.Proofs.L03_MKeepsTautologies
import Game.Levels.Proofs.L04_AxiomLine
import Game.Levels.Proofs.L05_TautologyLine
import Game.Levels.Proofs.L06_TwoAxioms
import Game.Levels.Proofs.L07_ModusPonens
import Game.Levels.Proofs.L08_ContradictoryAxioms

World "Proofs"
Title "Lecture 1: what is a proof?"

Introduction "So far you used proofs. The notes also say precisely what a proof *is*: a finite list of lines, where each line has one of three reasons.

- (A) It is an axiom.
- (T) It is a tautology.
- (M) It follows from two earlier lines `a` and `b`, because `a ∧ b ⇒ q` is a tautology.

In this world formulas and proofs are objects, and you prove things about them."

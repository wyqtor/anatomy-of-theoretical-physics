import Game.Levels.Logic.L01_FirstTautology
import Game.Levels.Logic.L02_KeepFirst
import Game.Levels.Logic.L03_Unpack
import Game.Levels.Logic.L04_RuleM
import Game.Levels.Logic.L05_Compose
import Game.Levels.Logic.L06_PickSide
import Game.Levels.Logic.L07_OrSymm
import Game.Levels.Logic.L08_ExFalso
import Game.Levels.Logic.L09_Eliminate
import Game.Levels.Logic.L10_AndSymm
import Game.Levels.Logic.L11_ForwardContra
import Game.Levels.Logic.L12_DoubleNegation
import Game.Levels.Logic.L13_Contrapositive
import Game.Levels.Logic.L14_NandNot
import Game.Levels.Logic.L15_NandAnd
import Game.Levels.Logic.L16_Split
import Game.Levels.Logic.L17_NandOr
import Game.Levels.Logic.L18_NandImp
import Game.Levels.Logic.L19_CountOperators
import Game.Levels.Logic.L20_EveryReading
import Game.Levels.Logic.L21_Witness
import Game.Levels.Logic.L22_CarryWitness
import Game.Levels.Logic.L23_ExistsDef
import Game.Levels.Logic.L24_ForallExists
import Game.Levels.Logic.L25_QuantifierOrder
import Game.Levels.Logic.L26_FixedWitness
import Game.Levels.Logic.L27_SwapFails
import Game.Levels.Logic.L28_ExistsUnique
import Game.Levels.Logic.L29_Collecting
import Game.Levels.Logic.L30_Relay

World "Logic"
Title "Lecture 1 · Logic Lab"

Introduction "A proof is a sequence of choices. After each move, read the new goal and check which assumptions you can use.

**1–9 · Evidence.** From your first implication to a fault diagnosis.

**10–18 · Circuits.** Build proofs in both directions and reconstruct implication from NAND.

**19–30 · Quantifiers.** Count truth tables, choose witnesses and certify an entire detector array.

Enter one tactic per line. Use *Show more help!* for a concrete move when available. On a boss level all the hints start hidden. If an accepted move leads nowhere, use *Retry* on that line or remove it in the editor."

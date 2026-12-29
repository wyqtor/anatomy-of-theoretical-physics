import Game
import GameServer.Runner
import GameServer.CheckProof.FindHints

/-!
Finish the levels of Lectures 1 and 2 with nothing but the hidden hints.
Run from the root after `lake build` with `lake env lean Test/FollowHints.lean`.

At every step the first command of a matching hidden hint is run. An error means that a
hint is missing, that its command fails, or that a hint is still on screen although the
player is already past it. In that last case the hint needs `(strict := true)`: a hint
without it also matches every later state with the same goal and more assumptions.
-/

set_option linter.all false
set_option tactic.hygienic false
set_option maxHeartbeats 0

open Lean Elab Tactic Command GameServer Meta

namespace FollowHints

/-- The quizzes have no commands in their hints, and Implication 1 shows its two in the visible ones. -/
def skipped (world : String) (level : Nat) : Bool := world.startsWith "Quiz" || (world, level) == ("Implication", 1)

def lectures : List String :=
  ["Implication", "AndOr", "Negation", "Classical", "Nand", "Predicates", "Order", "Proofs", "Consistency", "QuizLogic",
   "Sets", "Pairs", "Comprehension", "Carving", "PowerSets", "Infinity", "Foundation", "Products", "QuizSets"]

def tactics : List String :=
  ["exact", "intro", "constructor", "obtain", "rcases", "rintro", "refine", "rw", "simp", "have", "apply", "left", "right",
   "by_cases", "by_contra", "exfalso", "rfl", "induction", "linarith", "choose", "decide", "unfold"]

/-- The first command between backticks in the text of a hint. -/
def command? (text : String) : Option String :=
  (((text.splitOn "`").zipIdx.filter (·.2 % 2 == 1)).map (·.1)).find? fun code =>
    tactics.contains (code.takeWhile fun c => c.isAlphanum || c == '_').toString

def hiddenHints (level : GameLevel) : TacticM (List GameHint) :=
  return ((← findHints (← getMainGoal) level).filter (·.hidden)).toList

def runText (code : String) : TacticM Unit := do
  match Parser.runParserCategory (← getEnv) `tactic code "<hint>" with
  | .error e => throwError "`{code}` cannot be parsed: {e}"
  | .ok stx => Tactic.withoutRecover (Term.withoutErrToSorry (evalTactic stx))

partial def follow (name : String) (level : GameLevel) (fuel : Nat) : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  pruneSolvedGoals
  if fuel == 0 then throwError "{name}: the hints lead in a circle"
  let shown ← hiddenHints level
  -- hints that were written for exactly this state
  let own ← hiddenHints { level with hints := level.hints.map ({ · with strict := true }) }
  for h in shown do
    unless own.any (·.rawText == h.rawText) do logError m!"{name}: this hint stays too long: {h.text}\n{← getMainGoal}"
  let some code := (own ++ shown).findSome? (command? ·.text) | throwError "{name}: no command\n{← getMainGoal}"
  try runText code catch e => throwError "{name}: `{code}` fails\n{e.toMessageData}\n{← getMainGoal}"
  follow name level (fuel - 1)

elab "follow_hints " world:str idx:num : tactic => do
  let some level ← getLevel? ⟨`MyGame, world.getString.toName, idx.getNat⟩ | throwError "missing level"
  follow s!"{world.getString} {idx.getNat}" level 60

/-- State the level again, the way the game does it, and prove it with the hints. -/
def replay (world : String) (idx : Nat) : CommandElabM Unit := do
  let some level ← getLevel? ⟨`MyGame, world.toName, idx⟩ | throwError "missing {world} {idx}"
  let plain := fun (stx : Syntax) => stx.rewriteBottomUp (·.setInfo .none)
  let scope := { level.scope with
    varDecls := level.scope.varDecls.map (⟨plain ·.raw⟩), attrs := level.scope.attrs.map (⟨plain ·.raw⟩) }
  Command.withScope (fun _ => scope) do
    for decl in scope.openDecls do
      if let .simple ns _ := decl then activateScoped ns
    let goal : TSyntax ``Lean.Parser.Command.declSig := ⟨plain level.goal.raw⟩
    elabCommand (← `(command| theorem solved $goal := by {
      let_intros; $(⟨level.preamble⟩); follow_hints $(quote world) $(quote idx) }))

run_cmd do
  let some game ← getGame? `MyGame | throwError "missing game"
  let mut count : Nat := 0
  for name in lectures do
    let some world := game.worlds.nodes.get? name.toName | throwError "missing world {name}"
    for idx in [1:world.levels.size + 1] do
      unless skipped name idx do
        let before ← getEnv
        replay name idx
        setEnv before  -- forget the theorem again
        count := count + 1
  logInfo m!"Followed the hints through {count} levels"

end FollowHints

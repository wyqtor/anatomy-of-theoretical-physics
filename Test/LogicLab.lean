import Game
import GameServer.Runner
import GameServer.CheckProof.FindHints

/-!
Typical wrong turns and other routes: does the hint that was written for them appear?
Run from the root after `lake build` with `lake env lean Test/LogicLab.lean`.
See also `Test/unlocked.py` and `Test/FollowHints.lean`.
-/

set_option linter.all false
set_option tactic.hygienic false

/- Replay a wrong turn, check the actual hint matcher and restore the proof.
   A recovery hint must be visible. Also reject contradictory advice on a valid turn. -/
open Lean Elab Tactic

elab "checkLabHint " world:str idx:num snippet:str " after " seq:tacticSeq : tactic => do
  let some level ← GameServer.getLevel? ⟨`MyGame, Name.mkSimple world.getString, idx.getNat⟩
    | throwError "missing {world.getString} level {idx.getNat}"
  let before ← saveState
  evalTactic seq
  let hints ← GameServer.findHints (← getMainGoal) level
  let visible := (hints.filter (fun h => !h.hidden)).map (fun h => h.text)
  unless visible.size == 1 && visible.any (fun s => s.contains snippet.getString) do
    let target ← instantiateMVars (← (← getMainGoal).getType)
    logInfo m!"Player goal: {repr target}"
    for hint in level.hints do
      if hint.rawText.contains snippet.getString then
        GameServer.openAbstractCtxResult hint.goal fun _ pattern => do
          logInfo m!"Hint goal: {repr (← instantiateMVars pattern)}"
    throwError "unexpected visible hints at {world.getString} {idx.getNat}: {visible.toList}"
  before.restore

-- Names differ from the sample solutions on purpose.
example (p q : Prop) (h : p ∨ q) : q ∨ p := by
  checkLabHint "AndOr" 7 "before knowing which case" after left
  checkLabHint "AndOr" 7 "before knowing which case" after right
  rcases h with a | b
  · checkLabHint "AndOr" 7 "you promised" after left
    exact Or.inr a
  · exact Or.inl b

example (p q : Prop) : q → p ∨ q := by
  intro evidence
  checkLabHint "AndOr" 6 "promise the other side" after left
  right
  exact evidence

example (p q : Prop) (h : p ∧ ¬p) : q := by
  checkLabHint "Negation" 2 "still packed" after exfalso
  exact absurd h.1 h.2

example (p : Prop) (h : ¬ ¬ p) : p := by
  checkLabHint "Classical" 4 "only changes the goal" after exfalso
  checkLabHint "Classical" 4 "wants a proof of" after by_contra no
  by_contra no
  exact h no

example (p r : Prop) (a : p → r) (b : ¬ p → r) : r := by
  checkLabHint "Classical" 7 "nothing gives you one" after apply a
  checkLabHint "Classical" 7 "nothing gives you one" after apply b
  by_cases hp : p
  · exact a hp
  · exact b hp

example (p q r : Prop) (e : p ↔ q) (h : ¬ (q ∧ r)) : ¬ (p ∧ r) := by
  checkLabHint "Classical" 3 "This way works too" after intro both
  checkLabHint "Classical" 3 "instead of the goal" after rw [← e] at h
  rw [e]
  exact h

example : ∃ y : ℝ, ∀ x : ℝ, x + y = x := by
  checkLabHint "Order" 2 "choose another number" after refine ⟨1, ?_⟩
  refine ⟨0, ?_⟩
  intro x
  simp

example : (∀ x : ℝ, ∃ y : ℝ, x + y = 0) ∧ ¬ ∃ y : ℝ, ∀ x : ℝ, x + y = 0 := by
  constructor
  · intro x
    checkLabHint "Order" 4 "only true for" after refine ⟨0, ?_⟩
    refine ⟨-x, ?_⟩
    simp
  · rintro ⟨y, hy⟩
    have h0 := hy 0
    have h1 := hy 1
    linarith

open Schuller in
example (p q : Prop) : (p ∨ q) ↔ Nand (Nand p p) (Nand q q) := by
  checkLabHint "Nand" 5 "inner gates as well" after unfold Nand
  checkLabHint "Nand" 5 "too early" after constructor
  exact nand_or p q

/- Branch tactics are elaborated during the build. Reopen each strict visible
   trigger in a fresh local context and run the actual matcher. A more general
   hint must not drown out the specific advice, even if the goal is unchanged. -/
set_option maxHeartbeats 4000000 in
run_meta do
  let some game ← GameServer.getGame? `MyGame | throwError "missing game"
  let mut total : Nat := 0
  for (name, world) in game.worlds.nodes do
    let mut count : Nat := 0
    for (idx, level) in world.levels do
      for hint in level.hints do
        if !hint.strict || hint.hidden then continue
        count := count + 1
        GameServer.openAbstractCtxResult hint.goal fun _ target => do
          let goal ← Lean.Meta.mkFreshExprMVar target
          let matchesHere ← GameServer.findHints goal.mvarId! level
          let visible := (matchesHere.filter (fun h => !h.hidden)).map (fun h => h.rawText)
          unless visible == #[hint.rawText] do
            logError m!"{name} {idx} expected {hint.rawText}, got {visible.toList}"
    total := total + count
  logInfo m!"Checked {total} strict visible hints"


-- The quotient and continuity examples also check real moves and fresh names.
open Schuller in
example {A B : Type} (proj : A → B) (opens : Set (Set A)) (top : IsTopology opens) :
    IsTopology (quotientTop proj opens) := by
  checkLabHint "NewTopologies" 3 "open pre-image" after unfold quotientTop
  obtain ⟨emptyOpen, allOpen, interOpen, unionOpen⟩ := top
  refine ⟨emptyOpen, allOpen, ?_, ?_⟩
  · intro U u V v
    exact interOpen _ u _ v
  · intro family sub
    checkLabHint "NewTopologies" 3 "union lives in the target" after unfold quotientTop
    exact (quotient_isTopology proj opens ⟨emptyOpen, allOpen, interOpen, unionOpen⟩).2.2.2 family sub

open Schuller in
example {M N P : Type} {OM : Set (Set M)} {ON : Set (Set N)} {OP : Set (Set P)}
    (f : M → N) (g : N → P) (hf : IsCont OM ON f) (hg : IsCont ON OP g) :
    IsCont OM OP (g ∘ f) := by
  checkLabHint "Continuity" 3 "Pull it back" after unfold IsCont
  intro U hU
  checkLabHint "Continuity" 3 "No undo needed" after have pull := hg U hU
  exact hf _ (hg U hU)

open Schuller in
example {X Y : Type} [MetricSpace X] [MetricSpace Y] (f : X → Y)
    (hf : IsCont (Ostd X) (Ostd Y) f) :
    ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ x, dist x a < δ → dist (f x) (f a) < ε := by
  intro point tol pos
  checkLabHint "Continuity" 4 "double distances" after refine ⟨tol, pos, ?_⟩
  exact to_epsilon_delta f hf point tol pos


-- Also check that optional help actually matches the player's current context.
elab "checkLabHelp " world:str idx:num snippet:str " after " seq:tacticSeq : tactic => do
  let some level ← GameServer.getLevel? ⟨`MyGame, Name.mkSimple world.getString, idx.getNat⟩
    | throwError "missing {world.getString} level {idx.getNat}"
  let before ← saveState
  evalTactic seq
  let hints ← GameServer.findHints (← getMainGoal) level
  let hidden := (hints.filter (fun h => h.hidden)).map (fun h => h.text)
  unless hidden.size == 1 && hidden.any (fun s => s.contains snippet.getString) do
    throwError "unexpected optional help at {world.getString} {idx.getNat}: {hidden.toList}"
  before.restore

-- Use different names from the model solutions. The concrete command must
-- mention the player's hypothesis and disappear once the player unpacks it.
open Schuller in
example {X : Type} [MetricSpace X] (U : Set X) (hU : U ∈ Ostd X)
    (V : Set X) (hV : V ∈ Ostd X) : U ∩ V ∈ Ostd X := by
  checkLabHint "StandardTopology" 2 "membership proofs" after
    rw [mem_Ostd] at *
    intro x hx
  checkLabHelp "StandardTopology" 2 "obtain ⟨hpU, hpV⟩ := hx" after
    rw [mem_Ostd] at *
    intro x hx
  checkLabHint "StandardTopology" 2 "two radii" after
    rw [mem_Ostd] at *
    intro x hx
    obtain ⟨a, b⟩ := hx
  exact std_inter U hU V hV

open Schuller in
example {X : Type} [MetricSpace X] (C : Set (Set X)) (hC : C ⊆ Ostd X) :
    ⋃₀ C ∈ Ostd X := by
  checkLabHelp "StandardTopology" 3 "obtain ⟨U, hUC, hpU⟩ := hx" after
    rw [mem_Ostd]
    intro x hx
  exact std_union C hC

open Schuller Set in
example (a b : ℝ) : Ioo a b ∈ Ostd ℝ := by
  checkLabHelp "StandardTopology" 5 "obtain ⟨h1, h2⟩ := hx" after
    rw [mem_Ostd_real]
    intro x hx
  exact interval_open a b

example {A B : Type} (φ : A → B) (C : Set (Set B)) :
    φ ⁻¹' (⋃₀ C) = ⋃₀ {S | ∃ V ∈ C, S = φ ⁻¹' V} := by
  checkLabHelp "Maps" 8 "obtain ⟨V, hV, ha⟩ := hx" after
    ext x
    constructor
    intro hx
  exact preim_union φ C

example {M : Type} (r : M → M → Prop) (hsymm : ∀ p q, r p q → r q p)
    (htrans : ∀ p q s, r p q ∧ r q s → r p s) (hirr : ∀ p, ¬ r p p) : ¬ ∃ p q, r p q := by
  checkLabHelp "Equivalence" 1 "obtain ⟨p, q, h⟩ := siblingsFound" after intro siblingsFound
  exact siblings r hsymm htrans hirr

open Schuller in
example : Equivalence SameAngle := by
  refine ⟨circle_relation.refl, ?_, ?_⟩
  · checkLabHelp "NewTopologies" 5 "obtain ⟨n, hn⟩ := hx" after intro x y hx
    intro x y hx
    exact circle_relation.symm hx
  · checkLabHelp "NewTopologies" 5 "obtain ⟨n, hn⟩ := hFirst" after intro x y z hFirst hNext
    checkLabHelp "NewTopologies" 5 "obtain ⟨m, hm⟩ := hNext" after
      intro x y z hFirst hNext
      obtain ⟨k, hk⟩ := hFirst
    intro x y z hxy hyz
    exact circle_relation.trans hxy hyz

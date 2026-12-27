import Game
import GameServer.Runner
import GameServer.CheckProof.FindHints

/-!
Run from the root after `lake build` with `lake env lean Test/LogicLab.lean`.
The browser sweep uses difficulty 0. Here a locked item is an error. Use commands a
player can enter one at a time, including several alternatives offered by the hints.
-/

set_option linter.all false
set_option tactic.hygienic false

Runner "MyGame" "Logic" 1 (difficulty := 2) (inventory := []) := by
  intro reading
  exact reading

Runner "MyGame" "Logic" 2 (difficulty := 2) (inventory := []) := by
  intro a b
  exact a

Runner "MyGame" "Logic" 3 (difficulty := 2) (inventory := []) := by
  intro pair
  exact pair.2

Runner "MyGame" "Logic" 4 (difficulty := 2) (inventory := []) := by
  intro h
  obtain ⟨hp, rule⟩ := h
  apply rule
  exact hp

Runner "MyGame" "Logic" 5 (difficulty := 2) (inventory := []) := by
  intro f g hp
  have hq := f hp
  exact g hq

Runner "MyGame" "Logic" 6 (difficulty := 2) (inventory := []) := by
  intro hq
  right
  exact hq

Runner "MyGame" "Logic" 7 (difficulty := 2) (inventory := []) := by
  rcases h with hp | hq
  exact Or.inr hp
  exact Or.inl hq

Runner "MyGame" "Logic" 8 (difficulty := 2) (inventory := []) := by
  exact absurd h.1 h.2

Runner "MyGame" "Logic" 9 (difficulty := 2) (inventory := []) := by
  intro report
  obtain ⟨fault, cleared⟩ := report
  rcases fault with cable | port
  exfalso
  exact cleared cable
  exact port

Runner "MyGame" "Logic" 10 (difficulty := 2) (inventory := []) := by
  intro h
  constructor
  exact h.2
  exact h.1

Runner "MyGame" "Logic" 11 (difficulty := 2) (inventory := []) := by
  intro hnq hp
  exact hnq (f hp)

Runner "MyGame" "Logic" 12 (difficulty := 2) (inventory := []) := by
  by_contra hn
  exact h hn

Runner "MyGame" "Logic" 13 (difficulty := 2) (inventory := []) := by
  constructor
  exact logic_contra_forward p q
  intro g hp
  by_contra hnq
  exact g hnq hp

Runner "MyGame" "Logic" 14 (difficulty := 2) (inventory := []) := by
  unfold Nand
  constructor
  intro hn pair
  exact hn pair.1
  intro h hp
  exact h ⟨hp, hp⟩

Runner "MyGame" "Logic" 15 (difficulty := 2) (inventory := []) := by
  rw [← nand_not]
  unfold Nand
  constructor
  intro pair deny
  exact deny pair
  exact logic_double_neg (p ∧ q)

Runner "MyGame" "Logic" 16 (difficulty := 2) (inventory := []) := by
  by_cases hp : p
  exact onCase hp
  exact offCase hp

Runner "MyGame" "Logic" 17 (difficulty := 2) (inventory := []) := by
  rw [← nand_not p, ← nand_not q]
  unfold Nand
  constructor
  rintro (hp | hq) ⟨hnp, hnq⟩
  exact hnp hp
  exact hnq hq
  intro h
  by_cases hp : p
  left
  exact hp
  right
  by_contra hq
  exact h ⟨hp, hq⟩

Runner "MyGame" "Logic" 18 (difficulty := 2) (inventory := []) := by
  rw [← nand_not q]
  unfold Nand
  constructor
  rintro f ⟨hp, hnq⟩
  have hq := f hp
  exact hnq hq
  intro h hp
  by_contra hnq
  exact h ⟨hp, hnq⟩

Runner "MyGame" "Logic" 19 (difficulty := 2) (inventory := []) := by
  constructor
  decide
  decide

Runner "MyGame" "Logic" 20 (difficulty := 2) (inventory := []) := by
  intro x
  exact step x (h x)

Runner "MyGame" "Logic" 21 (difficulty := 2) (inventory := []) := by
  intro x
  refine ⟨x, ?_⟩
  rfl

Runner "MyGame" "Logic" 22 (difficulty := 2) (inventory := []) := by
  rintro ⟨a, ha⟩
  exact ⟨a, step a ha⟩

Runner "MyGame" "Logic" 23 (difficulty := 2) (inventory := []) := by
  constructor
  rintro ⟨x, hx⟩ h
  exact h x hx
  intro h
  by_contra hne
  apply h
  intro x hx
  exact hne ⟨x, hx⟩

Runner "MyGame" "Logic" 24 (difficulty := 2) (inventory := []) := by
  constructor
  rintro h ⟨x, hx⟩
  apply hx
  exact h x
  intro h x
  by_contra hx
  exact h ⟨x, hx⟩

Runner "MyGame" "Logic" 25 (difficulty := 2) (inventory := []) := by
  intro x
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hy x⟩

Runner "MyGame" "Logic" 26 (difficulty := 2) (inventory := []) := by
  refine ⟨0, ?_⟩
  intro x
  simp

Runner "MyGame" "Logic" 27 (difficulty := 2) (inventory := []) := by
  constructor
  intro x
  refine ⟨-x, ?_⟩
  simp
  rintro ⟨y, hy⟩
  have h0 := hy 0
  have h1 := hy 1
  linarith

Runner "MyGame" "Logic" 28 (difficulty := 2) (inventory := []) := by
  constructor
  rintro ⟨⟨x, hx⟩, hu⟩
  refine ⟨x, ?_⟩
  intro y
  constructor
  intro hy
  exact hu x y ⟨hx, hy⟩
  rintro rfl
  exact hx
  rintro ⟨x, hx⟩
  constructor
  refine ⟨x, ?_⟩
  exact (hx x).2 rfl
  rintro y z ⟨hy, hz⟩
  rw [← (hx y).1 hy, ← (hx z).1 hz]

Runner "MyGame" "Logic" 29 (difficulty := 2) (inventory := []) := by
  choose f hf using h
  exact ⟨f, hf⟩

Runner "MyGame" "Logic" 30 (difficulty := 2) (inventory := []) := by
  choose f hf using channels
  refine ⟨f, ?_⟩
  intro x
  apply logic_eliminate (T x (f x)) (S x (f x))
  exact ⟨hf x, off x (f x)⟩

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

example (p q : Prop) (h : p ∨ q) : q ∨ p := by
  checkLabHint "Logic" 7 "before learning" after left
  checkLabHint "Logic" 7 "too soon" after right
  rcases h with a | b
  · checkLabHint "Logic" 7 "Retry the choice" after left
    exact Or.inr a
  · checkLabHint "Logic" 7 "Retry the choice" after right
    exact Or.inl b

example (p : Prop) (h : ¬ ¬ p) : p := by
  checkLabHint "Logic" 12 "no denial" after exfalso
  checkLabHint "Logic" 12 "double negation" after by_contra hn
  by_contra hn
  exact h hn

example (p r : Prop) (a : p → r) (b : ¬ p → r) : r := by
  checkLabHint "Logic" 16 "on route" after apply a
  checkLabHint "Logic" 16 "cannot infer" after apply b
  by_cases hp : p
  · exact a hp
  · exact b hp

example : ∃ y : ℝ, ∀ x : ℝ, x + y = x := by
  checkLabHint "Logic" 26 "adding one" after refine ⟨1, ?_⟩
  refine ⟨0, ?_⟩
  intro x
  simp

-- Preserve the actual binders, connective and goal order of the level.
example : (∀ x : ℝ, ∃ y : ℝ, x + y = 0) ∧ ¬ ∃ y : ℝ, ∀ x : ℝ, x + y = 0 := by
  constructor
  · intro x
    checkLabHint "Logic" 27 "Zero preserves" after refine ⟨0, ?_⟩
    refine ⟨-x, ?_⟩
    simp
  · rintro ⟨y, hy⟩
    have h0 := hy 0
    checkLabHint "Logic" 27 "incompatible demands" after have h1 := hy 1
    have h1 := hy 1
    linarith

example (p q : Prop) : q → p ∨ q := by
  intro evidence
  checkLabHint "Logic" 6 "Use Retry" after left
  right
  exact evidence

example (p q : Prop) (h : p ∧ ¬p) : q := by
  checkLabHint "Logic" 8 "still packed" after exfalso
  exact absurd h.1 h.2

example {X Y : Type} (P : X → Y → Prop) (h : ∃ y, ∀ x, P x y) : ∀ x, ∃ y, P x y := by
  checkLabHint "Logic" 25 "master key" after intro door
  intro door
  obtain ⟨key, works⟩ := h
  exact ⟨key, works door⟩

-- Replay single introductions with player-chosen names, including both halves of each ↔.
example (p q r : Prop) : (p → q) → (q → r) → p → r := by
  checkLabHint "Logic" 5 "detector rule" after intro f1
  intro f1
  checkLabHint "Logic" 5 "Both rules" after intro f2
  intro f2
  checkLabHint "Logic" 5 "final result" after intro pulse
  intro pulse
  exact f2 (f1 pulse)

example (p q : Prop) : (p → q) ↔ (¬ q → ¬ p) := by
  constructor
  · checkLabHint "Logic" 13 "forward rule" after intro a
    intro a
    checkLabHint "Logic" 13 "aim for a contradiction" after intro a_1
    intro a_1
    checkLabHint "Logic" 13 "in parentheses" after intro a_2
    intro a_2
    exact a_1 (a a_2)
  · checkLabHint "Logic" 13 "take the premise" after intro a_1
    intro a_1
    checkLabHint "Logic" 13 "rule usable" after intro a_2
    intro a_2
    by_contra a
    exact a_1 a a_2

example {X : Type} (P : X → Prop) : (∀ x, P x) ↔ ¬ ∃ x, ¬ P x := by
  constructor
  · checkLabHint "Logic" 24 "assume one" after intro allGood
    intro allGood
    checkLabHint "Logic" 24 "Unpack" after intro bad
    intro bad
    checkLabHint "Logic" 24 "very same object" after obtain ⟨y, hy⟩ := bad
    obtain ⟨y, hy⟩ := bad
    exact hy (allGood y)
  · checkLabHint "Logic" 24 "arbitrary object" after intro noneBad
    intro noneBad
    checkLabHint "Logic" 24 "failed the test" after intro y
    intro y
    by_contra hy
    exact noneBad ⟨y, hy⟩

open Schuller in
example (p q : Prop) : (p ∨ q) ↔ Nand (Nand p p) (Nand q q) := by
  checkLabHint "Logic" 17 "both inner gates" after unfold Nand
  exact nand_or p q

open Schuller in
example (p q : Prop) : (p → q) ↔ Nand p (Nand q q) := by
  checkLabHint "Logic" 18 "the inner gate" after unfold Nand
  exact nand_imp p q

/- Branch tactics are elaborated during the build. Reopen each strict visible
   trigger in a fresh local context and run the actual matcher. A more general
   hint must not drown out the specific advice, even if the goal is unchanged. -/
set_option maxHeartbeats 4000000 in
run_meta do
  let some game ← GameServer.getGame? `MyGame | throwError "missing game"
  let mut total : Nat := 0
  for (name, world) in game.worlds.nodes do
    if name == `Logic then continue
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
    if count == 0 then logError m!"No recovery checks in {name}"
    total := total + count
  logInfo m!"Checked {total} strict visible hints outside Logic"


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


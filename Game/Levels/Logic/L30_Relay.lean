import Game.Metadata
import Game.Levels.Logic.L09_Eliminate

World "Logic"
Level 30
Title "Boss · The detector array"

Introduction "The lab has an array of detectors. For each detector `x`, at least one channel `y` carries a test pulse or a genuine signal. The test generator is disconnected. No channel carries a test pulse.

Assign each detector a channel and prove that every assigned channel carries a genuine signal. The assignment may depend on the detector. No new tools."

/-- If $\forall x,\ \exists y,\ T(x,y) \vee S(x,y)$ and $\forall x\,y,\ \neg T(x,y)$, then $\exists f,\ \forall x,\ S(x,f(x))$. -/
Statement logic_detector_array {X Y : Type} (T S : X → Y → Prop)
    (channels : ∀ x, ∃ y, T x y ∨ S x y) (off : ∀ x y, ¬ T x y) :
    ∃ f : X → Y, ∀ x, S x (f x) := by
  Hint (hidden := true) "Collect the channel choices first. `choose f hf using {channels}`."
  choose f hf using channels
  Hint (hidden := true) "Offer the assignment, leaving its guarantee open with `refine ⟨{f}, ?_⟩`."
  refine ⟨f, ?_⟩
  Hint (hidden := true) "Take one arbitrary detector. `intro x`."
  intro x
  Hint (hidden := true) "Which two explanations remain for this channel? Try `rcases {hf} {x} with ht | hs`. Or use your earlier theorem with `apply logic_eliminate ({T} {x} ({f} {x})) ({S} {x} ({f} {x}))`."
  Branch
    apply logic_eliminate (T x (f x)) (S x (f x))
    Hint (hidden := true) "Pair the two reports for this detector and its selected channel. `exact ⟨{hf} {x}, {off} {x} ({f} {x})⟩`."
    exact ⟨hf x, off x (f x)⟩
  rcases hf x with ht | hs
  · Hint (hidden := true) "The test pulse would be impossible. `exfalso`."
    exfalso
    Hint (hidden := true) "Use the same detector and channel in both reports. `exact {off} {x} ({f} {x}) {ht}`."
    exact off x (f x) ht
  · Hint (hidden := true) "`exact {hs}`"
    exact hs

Conclusion "This was the silent port again, once for each detector. Choice supplied a channel for each input. A proof by cases certified every channel selected.

In *What is a proof?* you will turn the tables. The next objects you investigate are proofs themselves."

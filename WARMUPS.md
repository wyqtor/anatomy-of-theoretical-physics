# Where would a warm-up actually help?

**Review for playtesting · 114 levels after Logic, 12 worlds. No new levels.** Numbers refer to the current game. Each link opens the original challenge and its sample proof.

A level makes the list when a player could understand one new step and still need a second, independent explanation to finish. I counted a new definition when the player must use it, even if Lean can hide the work behind `rfl` or `decide`. I counted a tactic when it changes how the player approaches the goal. Two names for the same operation, repeated cases and a long calculation do not by themselves earn a warm-up.

## What to watch first

1. **Proof Theory 2.** Can the player say what the induction hypothesis covers? If so, and the sticking point is `ls ++ [q]`, practise the list split alone. If the induction hypothesis itself is the mystery, start with the empty proof and the one-step extension.
2. **Maps 8 → New Topologies 3.** Ask which space the family `C` lives in, then which family the union axiom can accept. If the player cannot name the latter, practise transporting a family once in Maps. Reuse it at the quotient. If the player can name it but cannot show its members are open, use the short quotient exercise below.
3. **Continuity 1 → 3 → 4.** Ask for the type of `h S hS` before typing. If the direction of the pre-image is unclear, practise that at 1. If composition is the first sticking point, trace a point through both maps at 3. If both go well, save the time for the choice of ball at 4.

**Use the first repeated stall to pick one exercise.** Record the last move, the remaining goal, and what the player expected. Try the recovery hint first. A player who can explain the mathematics and needs only the spelling of a command is usually better served by a hidden hint.

## Nine questions to try during play

| Level | Ask before opening a hint |
| --- | --- |
| Proof Theory 2 | Can the induction hypothesis tell you about the new line, or only earlier lines? |
| Axioms 5 | In the union of `{{a,b},{c}}`, which set witnesses membership of `c`? |
| Maps 8 | What is one *set* in the family on the right? |
| Numbers 12 | Why would multiplying the goal by `s` help? |
| New Topologies 3 | Can the source union axiom accept `C` itself? |
| New Topologies 7 | Would proving the point lies on the circle tell you how close it is? |
| Convergence 4 | When the index increases, which way does the reciprocal move? |
| Continuity 4 | Which space contains the ball of radius `ε`, and which supplies `δ`? |
| Tangent Space 2 | What does the chain rule say for a single curve? |

## Candidate warm-ups

I marked nine levels **Try first** for a diagnostic question. The other 48 are a **Watch** list. The existing hints, another path through the game or a quick prediction on paper may be enough. I would keep all 57 intact until play shows where help is needed. The last column describes the smallest exercise I would try if the difficulty recurs. Where there are three skills, the warm-up supplies some of them as givens.

### Lecture 1 · Proof theory

| Level | What arrives together | Missing exercise |
| --- | --- | --- |
| [1 · Rule (M) keeps tautologies](Game/Levels/ProofTheory/L01_MKeepsTautologies.lean) · Watch | Formulas as data, evaluation in a Boolean row, then truth in every row. | Given one row `v` and `eval v a = true`, compute `eval v (neg a)`. Leave universal quantification to the main level. |
| [2 · Every line is a tautology](Game/Levels/ProofTheory/L02_EveryLine.lean) · **Try first** | Induction on an `IsProof` derivation, splitting a list into prefix and last line, and the three reasons a line is valid. | Given `x ∈ ls ++ [q]`, show `x ∈ ls ∨ x = q`. If induction itself is the obstacle, give the list split as a lemma and practise induction by copying an `IsProof` derivation with `nil` and `snoc`. |
| [3 · Provable means tautology](Game/Levels/ProofTheory/L03_ProvesIffTautology.lean) · Watch | `Proves` hides a prefix. Building a proof with `snoc` requires a separate justification for its last line. | Given `Tautology p`, construct `IsProof [] [p]`. Make the player identify the empty prefix before wrapping it as an existential. |
| [7 · a careless rule (M)](Game/Levels/ProofTheory/L07_LooseReading.lean) · Watch | The weakened rule allows an existential valuation. Different lines can exploit different rows. | Given a tautology already on the list, justify just `var 0` with one explicit valuation under the loose rule. Leave the opposite row and the explosion for the bonus. |

### Lecture 2 · Sets

| Level | What arrives together | Missing exercise |
| --- | --- | --- |
| [1 · Only one empty set](Game/Levels/Axioms/L01_EmptyUnique.lean) · Watch | The ZF axioms supply witnesses and extensionality. Lean packages the uniqueness argument in `∃!` differently from Choosing witnesses 4. | Given two sets with no members, prove them equal by comparing membership. Then the main task can concentrate on packaging uniqueness. |
| [5 · A set with three elements](Game/Levels/Axioms/L05_ThreeElements.lean) · **Try first** | Constructing a singleton by pairing an element with itself, then flattening a pair of sets with the union axiom. | Supply the pair of sets `p = {a, b}` and `q = {c}`. Show that `c` belongs to the union of `{p, q}` by naming the intermediate set. This tests exactly how many layers the union removes. |
| [7 · Restricted comprehension](Game/Levels/Axioms/L07_Comprehension.lean) · Watch | Replacement turns a functional relation into an image. The fallback construction also needs a separate empty case. | Supply a successful witness and `keep_or_send`. Show that every output of this relation on a member of `m` belongs to `m` and passes `P`. |

### Lecture 2 · Constructions

| Level | What arrives together | Missing exercise |
| --- | --- | --- |
| [1 · The natural numbers exist](Game/Levels/Constructions/L01_NaturalNumbers.lean) · Watch | The definition of inductive set and the construction of the least one by filtering an arbitrary inductive set. | Given `IsInductive I`, prove `Single ∅ ∈ I` using its two fields. |
| [6 · No set contains itself](Game/Levels/Constructions/L06_NoSelfMember.lean) · Watch | The foundation axiom and the trick of restricting its choice to a singleton. | Given the disjointness clause of foundation for `x` and its chosen member `y`, prove `a ∈ x → a ∉ y`. Leave the choice of the set to the player in level 6. |
| [9 · Ordered pairs](Game/Levels/Constructions/L09_OrderedPair.lean) · Watch | The asymmetric coding of an ordered pair and the use of membership cycles to rule out a swapped match. | From `x = Pair a b` and `a = Pair x y`, derive a two-cycle. Supply the two equalities, so there is no case tree yet. |
| [10 · The Cartesian product](Game/Levels/Constructions/L10_Product.lean) · Watch | Power sets and big unions as membership tests, plus designing a bound for this particular ordered-pair encoding. | Given `a ∈ U` and `b ∈ U`, prove `Pair a b ∈ Power U`. Then ask which of the two members of `OPair a b` needs that larger set. |
| [12 · Choice for free](Game/Levels/Constructions/L12_ChoiceForFree.lean) · Watch | A choice function takes a membership proof as input. Disjointness must then force two picks back to the same set. | Supply `c` and its specification. Show one chosen value belongs to `BigUnion x` and can be recorded as a pick. Leave uniqueness for the original proof. |

### Lecture 3 · Maps

| Level | What arrives together | Missing exercise |
| --- | --- | --- |
| [1 · A map is a relation](Game/Levels/Maps/L01_RelationToMap.lean) · Watch | Reading `∃!` on a route that can skip Axioms, then using `choose` to collect both a function and its uniqueness rule. | For one input `a`, unpack `∃! b, R a b`. Given two successful outputs, prove they agree. Skip this if Axioms 1 already made it routine. |
| [2 · Composition is associative](Game/Levels/Maps/L02_CompAssoc.lean) · Watch | Function composition and the new tactic `funext`. | For arbitrary `f`, prove `(fun x => f x) = f` by comparing values at one argument. Use only if the player cannot explain why a new variable appears. |
| [3 · A bijection has an inverse](Game/Levels/Maps/L03_InverseExists.lean) · Watch | Using surjectivity to build a right inverse and using injectivity to recover the other direction. | Give `ψ` and `∀ b, φ (ψ b) = b`. Prove `ψ (φ a) = a` for one `a` using injectivity. |
| [4 · There is only one inverse](Game/Levels/Maps/L04_InverseUnique.lean) · Watch | Evaluating a function equality with `congrFun` and choosing the intermediate composite that simplifies in two ways. | Given `ψ ∘ φ = id`, derive `ψ (φ a) = a`. Let the player decide which input to use in the main proof. |
| [6 · Pre-images of nothing and everything](Game/Levels/Maps/L06_PreimBasics.lean) · Watch | Lean sets as predicates on a type and the direction of pre-images. Two `rfl` steps can conceal both. | Given `φ a ∈ V`, prove `a ∈ φ ⁻¹' V` for an arbitrary set. Ask which type each set lives on. |
| [7 · Pre-images respect differences](Game/Levels/Maps/L07_PreimDiff.lean) · Watch | Set extensionality via `ext` and membership in a difference as a pair of positive and negative evidence. | Given `∀ x, x ∈ S ↔ x ∈ T`, prove `S = T` with `ext`. |
| [8 · Pre-images respect unions](Game/Levels/Maps/L08_PreimUnion.lean) · **Try first** | A union indexed by a family and the extra witness that explains where a pre-image in the new family came from. | Given `V ∈ C`, show `φ ⁻¹' V` belongs to the family of pre-images. Stop before taking the union. Later reuse this pattern with the quotient map. |
| [10 · ℕ is infinite](Game/Levels/Maps/L10_NatInfinite.lean) · Watch | Constructing a bijection onto a proper subset, splitting a natural into zero or successor, and using `omega`. | Prove every nonzero natural is a successor. Supply the shift and leave construction of the proper subset to the main level. |
| [12 · Every infinite set has a hotel](Game/Levels/Maps/L12_InfiniteHotel.lean) · Watch | Embedding a countable chain in an arbitrary infinite type and extending a shift by the identity off that chain. | Given an injection `e : ℕ → A`, show that `e (n+1)` can never equal `e 0`. That isolates the vacancy argument. |

### Lecture 3 · Equivalence classes

| Level | What arrives together | Missing exercise |
| --- | --- | --- |
| [2 · Every member speaks for its class](Game/Levels/Equivalence/L02_ClassEq.lean) · Watch | The fields of an equivalence relation and the direction of class membership needed for transitivity. | Given `a ∈ cls r m` and `x ∈ cls r a`, prove `x ∈ cls r m`. Leave the reverse inclusion for the main proof. |
| [4 · One representative each](Game/Levels/Equivalence/L04_Representatives.lean) · Watch | Choosing by class rather than by point, then using equality of classes to prove uniqueness of the chosen representative. | Given a selector `g` on classes and `a ∈ cls r m`, show that the picks for `cls r a` and `cls r m` agree by rewriting the classes first. |
| [5 · Even differences](Game/Levels/Equivalence/L05_ParityEquiv.lean) · Watch | Constructing an `Equivalence` record and transforming the integer witness for `SameParity`. | Given `n - m = 2 * k`, exhibit a witness for `m - n = 2 * j`. |
| [8 · Division is not](Game/Levels/Equivalence/L08_DivIllDefined.lean) · Watch | Refuting a proposed operation on classes and comparing values after casting integer representatives to rationals. | Hold the denominator fixed at `2`. Prove the input classes for `1` and `3` agree but their rational halves differ. |

### Lecture 3 · Numbers

| Level | What arrives together | Missing exercise |
| --- | --- | --- |
| [1 · 2 + 1 and 1 + 2](Game/Levels/Numbers/L01_TwoPlusOne.lean) · Watch | A new successor type and recursion on the second argument of addition. | With the numerals already written as successors, reduce `m + S zero` to `S m`. The current first calculation may suffice. |
| [7 · Differences without subtraction](Game/Levels/Numbers/L07_IntRelation.lean) · Watch | Moving from `NN` to pairs of Lean naturals and encoding differences without subtraction. | Show `(3, 5)` and `(1, 3)` satisfy `SameDiff` by writing the cross-sum equation first. |
| [9 · 2 + (−3) = −1](Game/Levels/Numbers/L09_Hallelujah.lean) · Watch | Equality of quotient representatives and addition of quotient classes. A single rewrite line can hide the distinction. | Without adding classes, show `ZZ.mk 2 3 = ZZ.mk 0 1` by the equality rule. |
| [12 · Fractions: transitivity](Game/Levels/Numbers/L12_RatTrans.lean) · **Try first** | Introducing a nonzero factor by cancellation backwards and discovering coefficients for `linear_combination`. | Given the two cross-product equations, prove `s * (p*u) = s * (q*t)` with the coefficients supplied. Ask where `s ≠ 0` first becomes necessary. |

### Lecture 4 · Topology

| Level | What arrives together | Missing exercise |
| --- | --- | --- |
| [1 · The chaotic topology](Game/Levels/Topology/L01_Chaotic.lean) · Watch | Reading the four fields of `IsTopology` and classifying the union of an arbitrary subfamily. | Given that every member of `C` is empty or universal and `univ ∉ C`, prove `⋃₀ C = ∅`. Include the empty family. |
| [5 · Three points](Game/Levels/Topology/L05_ThreePoints.lean) · Watch | Encoding a space using `Fin` and `Finset`, then deciding all topology conditions by computation. | Write the union of the two singletons on three points. Predict whether it belongs to the displayed family, then check only that membership with `decide`. |
| [8 · is it a topology? (2)](Game/Levels/Topology/L08_SheetTwoSets.lean) · Watch | Choosing a subfamily that witnesses failure and using decidability for a local contradiction inside a manual proof. | Supply the two offending singletons. Show that their union is missing, without yet assuming the family is a topology. |

### Lecture 4 · Standard topology

| Level | What arrives together | Missing exercise |
| --- | --- | --- |
| [1 · Axiom (i)](Game/Levels/StandardTopology/L01_EmptyWhole.lean) · Watch | Metric openness, the order of its quantifiers, and the contrast between a vacuous case and choosing a radius. | Given `hU : U ∈ Ostd X` and `hp : p ∈ U`, extract a positive radius and its containment rule with `mem_Ostd`. |
| [5 · Open intervals are open](Game/Levels/StandardTopology/L05_Interval.lean) · Watch | Reading the real interval form of openness and getting two linear inequalities out of a minimum. | Given `a < p < b` and `x` within the smaller margin, prove just `a < x` with `min_le_left`. |
| [7 · one end too many](Game/Levels/StandardTopology/L07_SheetHalfOpen.lean) · Watch | Negating a ball condition and constructing a point that depends on a radius chosen by someone else. | For arbitrary `r > 0`, give a point strictly between `1` and `1 + r`. The main level must still find the bad endpoint. |
| [9 · Open balls are open](Game/Levels/StandardTopology/L09_Ball.lean) · Watch | Recentring a ball and choosing the argument order for the triangle inequality. | Given `dist x q < r - dist q p`, prove `dist x p < r`. Let the player discover the margin in the full proof. |
| [12 · a disc with some of its edge](Game/Levels/StandardTopology/L12_SheetEdge.lean) · Watch | Coordinates in `Rd 2`, a squared distance test, and the first nonlinear estimate with `nlinarith`. | For `r > 0`, prove that moving `r/2` to the right of `(1,0)` stays within distance `r`. Supply the movement and leave the contradiction for the sheet. |

### Lecture 4 · New topologies

| Level | What arrives together | Missing exercise |
| --- | --- | --- |
| [1 · The induced topology](Game/Levels/NewTopologies/L01_Induced.lean) · Watch | Treating a subset as a type, reading a restriction as a pre-image, and lifting a whole family without selecting one witness per member. | For one ambient open `U`, show its restriction is induced-open using `U` itself. If this is easy, try just the forward membership direction for the union of all lifts. |
| [3 · The quotient topology](Game/Levels/NewTopologies/L03_Quotient.lean) · **Try first** | Quotient openness reverses the direction of the test. The union axiom needs a family on the source, then a rewrite by `preim_union`. | Given `C ⊆ quotientTop q O`, prove that `{S \| ∃ V ∈ C, S = q ⁻¹' V} ⊆ O`. Stop before taking the union. This is the diagnostic for Maps 8. |
| [4 · Two definitions, one topology](Game/Levels/NewTopologies/L04_TwoDefinitions.lean) · Watch | Recognising a set of classes as a family of sets, then replacing a representative by the current point. The world map allows players to arrive here without playing Equivalence. | Given `c = cls r m` and `x ∈ c`, prove `cls r x = c`. Reuse Equivalence 2 if already played. |
| [5 · Winding up the line](Game/Levels/NewTopologies/L05_CircleRelation.lean) · Watch | Encoding whole turns by integer witnesses inside a real equation and pushing the cast through negation and addition. | From `x = y + 2πn`, reverse the equation using the supplied witness `-n`. Isolate `push_cast` from the three equivalence laws. |
| [7 · Never alone on the circle](Game/Levels/NewTopologies/L07_CircleNearby.lean) · **Try first** | A rational parametrisation, clearing denominators with `field_simp` and `ring`, and proving a strict bound using positivity. | Given the coordinates in the introduction, establish just the unit-circle identity. Supply the distance identity for the next attempt if estimating distance is the separate obstacle. |
| [8 · Points on the circle are not open](Game/Levels/NewTopologies/L08_CirclePointNotOpen.lean) · Watch | Turning equality of sets into pointwise evidence with `Set.ext_iff` and moving a nearby ambient point into the subtype. | Given that the restriction of `U` equals the singleton and `x ∈ UnitCircle`, deduce `x ∈ U → x = pt 1 0`. |
| [9 · A missing condition](Game/Levels/NewTopologies/L09_PrintedProduct.lean) · Watch | Interpreting a product of sets and spotting the missing point condition in a quantified definition. | For any `U`, show `∅ ×ˢ T ⊆ U`. Ask which requirement would make that trick fail. Avoid giving away the puzzle if the player spots it. |
| [10 · The product topology](Game/Levels/NewTopologies/L10_Product.lean) · Watch | The corrected local box condition and rearranging two pairs of membership proofs for an intersection. | Given a point in two rectangles, put it in the rectangle made by intersecting corresponding sides. |
| [11 · A box in every ball](Game/Levels/NewTopologies/L11_BoxInBall.lean) · Watch | An indexed family of sides and the scale needed to bound Euclidean distance using every coordinate. | Given an interval of half-width `r/(d+1)` in one coordinate, derive the corresponding absolute-value bound. |
| [12 · A ball in every box](Game/Levels/NewTopologies/L12_BallInBox.lean) · Watch | Choosing a radius per coordinate and turning a finite family of radii into one bound for all coordinates. | Given positive radii `r i`, obtain one positive `ε` and show `dist x p < ε` implies the coordinate error is below `r i`. Supply `abs_coord_le_dist`. |

### Lecture 4 · Convergence

| Level | What arrives together | Missing exercise |
| --- | --- | --- |
| [1 · Everything converges to everything](Game/Levels/Convergence/L01_ChaoticConverges.lean) · Watch | Reading convergence as a statement about neighbourhoods and placing the cutoff after the choice of neighbourhood. | Given convergence and one specified open neighbourhood, extract an `N` that works in it. Ask which earlier inputs `N` may depend on. |
| [3 · The definition you know](Game/Levels/Convergence/L03_EpsilonN.lean) · Watch | Using a ball as a test neighbourhood and, in reverse, finding a ball inside an arbitrary neighbourhood. | From convergence, get eventual membership in one supplied ball of positive radius. Keep both directions together if the reverse step is familiar from Standard Topology. |
| [4 · 1 − 1/(n+1) converges to 1](Game/Levels/Convergence/L04_OneMinus.lean) · **Try first** | Finding a cutoff for a reciprocal, casting the index inequality into the reals, and reversing order for positive reciprocals. | Given `N < n`, prove `1 / (n+1) < 1 / (N+1)` in the reals. Supply the positivity evidence on the first attempt. |

### Lecture 4 · Continuity

| Level | What arrives together | Missing exercise |
| --- | --- | --- |
| [1 · Continuity for free](Game/Levels/Continuity/L01_ForFree.lean) · Watch | Unpacking `IsCont` and recognising which side of a map makes the condition automatic. | Given `h : IsCont OM ON φ`, `S ∈ ON` and `a ∈ φ ⁻¹' S`, exhibit an open neighbourhood of `a` by giving the pre-image and proving it is open. |
| [2 · Six pre-images](Game/Levels/Continuity/L02_SixPreimages.lean) · Watch | Decoding a finite map from its table and computing pre-images as filters. `decide` can do both without revealing which inputs were selected. | For the table `![1, 0, 1]`, predict the pre-image of the singleton containing `1` and check that it consists of `0` and `2`. |
| [4 · From open sets to ε and δ](Game/Levels/Continuity/L04_ToEpsilonDelta.lean) · **Try first** | Converting a tolerance into a target ball and reading a source radius from an open pre-image. | Prove `a ∈ φ ⁻¹' (Metric.ball (φ a) ε)` from `0 < ε`. Then ask which space supplies `δ`. |
| [6 · Pairing the open sets](Game/Levels/Continuity/L06_Homeomorphism.lean) · Watch | The definition of homeomorphism and cancelling two nested pre-images using a function identity. | Given only `ψ ∘ φ = id`, show `φ ⁻¹' (ψ ⁻¹' U) = U`. No continuity is needed for this part. |
| [8 · a function with a jump](Game/Levels/Continuity/L08_SheetJump.lean) · Watch | Separating the jump value from the left-hand values and forcing an input from the left into an open pre-image. | Under the same assumptions, show `1` belongs to the pre-image of `(1,3)` and no `x < 1` does. Leave the radius contradiction to the main level. |

### Lecture 9 · Tangent space preview

| Level | What arrives together | Missing exercise |
| --- | --- | --- |
| [1 · The commutator of derivations](Game/Levels/TangentSpace/L01_Commutator.lean) · Watch | Unfolding the Leibniz rule, expanding a composite linear map, and using `abel` to cancel additive terms. | Given two derivations, expand just `D₁ (D₂ (v * w))`. Supply the expansion with the maps in reverse order when practising cancellation separately. |
| [2 · Adding velocities](Game/Levels/TangentSpace/L02_VelocityAdd.lean) · **Try first** | Differentiating a shifted sum curve, composing a real derivative with a Fréchet derivative, and using linearity at a common base point. | For a single curve with `γ 0 = p`, prove `velocity γ f = fderiv ℝ f p (deriv γ 0)`. The original level can then focus on adding curves. |

## Levels I would keep together

- **Constructions 4** and **Topology 7** have many branches, each repeating the same membership test. The useful feedback is about choosing a side too early.
- **Numbers 13 and 14** practise finding coefficients after Numbers 12. Extra arithmetic alone does not require another introduction.
- **Continuity 3** has one new move once the pre-image rule is understood. Pull the set back through the second map first. If this is surprising, check pointwise membership in the composite pre-image before adding a level.
- **Continuity 5** reverses the construction from 4 using an open neighbourhood, a move also seen in Convergence 3. If the player reuses the output radius as the input radius, the recovery hint tests that misunderstanding directly.
- **Standard Topology 8 and 13** transfer the previous counterexample to a new endpoint or direction. Let the player try that transfer unaided.

I classified the remaining levels as one new idea or practice on their available route. These are predictions from the proofs. A playthrough should decide which ones hold up.

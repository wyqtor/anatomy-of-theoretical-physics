import GameApi
import Game.Defs

/-! The theorems that the levels prove. Once a level is solved, its theorem is available in later levels. -/

/-! ### Logic -/

/-- $p \Rightarrow p$ holds in both rows of its truth table.

```
tautology_id (p : Prop) : p → p
``` -/
TheoremDoc tautology_id as "tautology_id" in "Logic"

/-- $p \Rightarrow (q \Rightarrow p)$.

```
logic_keep_first (p q : Prop) : p → q → p
``` -/
TheoremDoc logic_keep_first as "logic_keep_first" in "Logic"

/-- $p \wedge q \Rightarrow q$.

```
logic_take_second (p q : Prop) : p ∧ q → q
``` -/
TheoremDoc logic_take_second as "logic_take_second" in "Logic"

/-- $(p \wedge (p \Rightarrow q)) \Rightarrow q$ (modus ponens).

```
modus_ponens (p q : Prop) : (p ∧ (p → q)) → q
``` -/
TheoremDoc modus_ponens as "modus_ponens" in "Logic"

/-- $(p \Rightarrow q) \Rightarrow (q \Rightarrow r) \Rightarrow p \Rightarrow r$.

```
logic_compose (p q r : Prop) : (p → q) → (q → r) → p → r
``` -/
TheoremDoc logic_compose as "logic_compose" in "Logic"

/-- $q \Rightarrow (p \vee q)$.

```
logic_offer_right (p q : Prop) : q → p ∨ q
``` -/
TheoremDoc logic_offer_right as "logic_offer_right" in "Logic"

/-- $(p \vee q) \Rightarrow (q \vee p)$.

```
or_swap (p q : Prop) (h : p ∨ q) : q ∨ p
``` -/
TheoremDoc or_swap as "or_swap" in "Logic"

/-- $(p \wedge \neg p) \Rightarrow q$ for arbitrary $q$.

```
ex_falso (p q : Prop) (h : p ∧ ¬ p) : q
``` -/
TheoremDoc ex_falso as "ex_falso" in "Logic"

/-- $((p \vee q) \wedge \neg p) \Rightarrow q$ (disjunctive syllogism).

```
logic_eliminate (p q : Prop) : ((p ∨ q) ∧ ¬ p) → q
``` -/
TheoremDoc logic_eliminate as "logic_eliminate" in "Logic"

/-- $(p \wedge q) \Rightarrow (q \wedge p)$.

```
logic_and_swap (p q : Prop) : p ∧ q → q ∧ p
``` -/
TheoremDoc logic_and_swap as "logic_and_swap" in "Logic"

/-- $(p \Rightarrow q) \Rightarrow (\neg q \Rightarrow \neg p)$.

```
logic_contra_forward (p q : Prop) (f : p → q) : ¬ q → ¬ p
``` -/
TheoremDoc logic_contra_forward as "logic_contra_forward" in "Logic"

/-- $\neg\neg p \Rightarrow p$ by classical contradiction.

```
logic_double_neg (p : Prop) (h : ¬ ¬ p) : p
``` -/
TheoremDoc logic_double_neg as "logic_double_neg" in "Logic"

/-- $(p \Rightarrow q) \Leftrightarrow (\neg q \Rightarrow \neg p)$.

```
contrapositive (p q : Prop) : (p → q) ↔ (¬ q → ¬ p)
``` -/
TheoremDoc contrapositive as "contrapositive" in "Logic"

/-- $\neg p \Leftrightarrow (p \uparrow p)$.

```
nand_not (p : Prop) : ¬ p ↔ Nand p p
``` -/
TheoremDoc nand_not as "nand_not" in "Logic"

/-- $p \wedge q \Leftrightarrow (p \uparrow q) \uparrow (p \uparrow q)$.

```
nand_and (p q : Prop) : (p ∧ q) ↔ Nand (Nand p q) (Nand p q)
``` -/
TheoremDoc nand_and as "nand_and" in "Logic"

/-- Given $p \Rightarrow r$ and $\neg p \Rightarrow r$, prove $r$ by cases.

```
logic_switch (p r : Prop) (onCase : p → r) (offCase : ¬ p → r) : r
``` -/
TheoremDoc logic_switch as "logic_switch" in "Logic"

/-- $p \vee q \Leftrightarrow (p \uparrow p) \uparrow (q \uparrow q)$.

```
nand_or (p q : Prop) : (p ∨ q) ↔ Nand (Nand p p) (Nand q q)
``` -/
TheoremDoc nand_or as "nand_or" in "Logic"

/-- $(p \Rightarrow q) \Leftrightarrow p \uparrow (q \uparrow q)$.

```
nand_imp (p q : Prop) : (p → q) ↔ Nand p (Nand q q)
``` -/
TheoremDoc nand_imp as "nand_imp" in "Logic"

/-- There are four unary and sixteen binary Boolean operators.

```
count_operators :
    Fintype.card (Bool → Bool) = 4 ∧ Fintype.card (Bool → Bool → Bool) = 16
``` -/
TheoremDoc count_operators as "count_operators" in "Logic"

/-- If every $x$ satisfies $P$ and $P(x)$ always implies $Q(x)$, every $x$ satisfies $Q$.

```
logic_every {X : Type} (P Q : X → Prop) (h : ∀ x, P x) (step : ∀ x, P x → Q x) : ∀ x, Q x
``` -/
TheoremDoc logic_every as "logic_every" in "Logic"

/-- $\forall x,\ \exists y,\ x = y$.

```
logic_echo (X : Type) : ∀ x : X, ∃ y : X, x = y
``` -/
TheoremDoc logic_echo as "logic_echo" in "Logic"

/-- $(\exists x,\ P(x)) \Rightarrow (\exists x,\ Q(x))$ given $\forall x,\ P(x) \Rightarrow Q(x)$.

```
logic_carry {X : Type} (P Q : X → Prop) (step : ∀ x, P x → Q x) : (∃ x, P x) → ∃ x, Q x
``` -/
TheoremDoc logic_carry as "logic_carry" in "Logic"

/-- $(\exists x,\ P(x)) \Leftrightarrow \neg(\forall x,\ \neg P(x))$.

```
exists_def {X : Type} (P : X → Prop) : (∃ x, P x) ↔ ¬ ∀ x, ¬ P x
``` -/
TheoremDoc exists_def as "exists_def" in "Logic"

/-- $(\forall x,\ P(x)) \Leftrightarrow \neg(\exists x,\ \neg P(x))$.

```
forall_iff_not_exists {X : Type} (P : X → Prop) : (∀ x, P x) ↔ ¬ ∃ x, ¬ P x
``` -/
TheoremDoc forall_iff_not_exists as "forall_iff_not_exists" in "Logic"

/-- $(\exists y,\ \forall x,\ P(x,y)) \Rightarrow (\forall x,\ \exists y,\ P(x,y))$.

```
exists_forall_swap {X Y : Type} (P : X → Y → Prop) (h : ∃ y, ∀ x, P x y) :
    ∀ x, ∃ y, P x y
``` -/
TheoremDoc exists_forall_swap as "exists_forall_swap" in "Logic"

/-- $\exists y \in \mathbb{R},\ \forall x \in \mathbb{R},\ x + y = x$.

```
logic_fixed_addend : ∃ y : ℝ, ∀ x : ℝ, x + y = x
``` -/
TheoremDoc logic_fixed_addend as "logic_fixed_addend" in "Logic"

/-- Every real number has an additive inverse, but no real number is an inverse of all of them.

```
swap_fails : (∀ x : ℝ, ∃ y : ℝ, x + y = 0) ∧ ¬ ∃ y : ℝ, ∀ x : ℝ, x + y = 0
``` -/
TheoremDoc swap_fails as "swap_fails" in "Logic"

/-- $(\exists x,\ P(x)) \wedge (\forall y\, z,\ P(y) \wedge P(z) \Rightarrow y=z)$ is equivalent to $\exists x,\ \forall y,\ P(y) \Leftrightarrow x=y$.

```
exists_unique_iff {X : Type} (P : X → Prop) :
    ((∃ x, P x) ∧ ∀ y z, P y ∧ P z → y = z) ↔ ∃ x, ∀ y, P y ↔ x = y
``` -/
TheoremDoc exists_unique_iff as "exists_unique_iff" in "Logic"

/-- If $\forall x,\ \exists y,\ P(x,y)$, there is a function $f$ with $\forall x,\ P(x,f(x))$.

```
collecting {X Y : Type} (P : X → Y → Prop) (h : ∀ x, ∃ y, P x y) :
    ∃ f : X → Y, ∀ x, P x (f x)
``` -/
TheoremDoc collecting as "collecting" in "Logic"

/-- If $\forall x,\ \exists y,\ T(x,y) \vee S(x,y)$ and $\forall x\,y,\ \neg T(x,y)$, then $\exists f,\ \forall x,\ S(x,f(x))$.

```
logic_detector_array {X Y : Type} (T S : X → Y → Prop)
    (channels : ∀ x, ∃ y, T x y ∨ S x y) (off : ∀ x y, ¬ T x y) :
    ∃ f : X → Y, ∀ x, S x (f x)
``` -/
TheoremDoc logic_detector_array as "logic_detector_array" in "Logic"

/-- $(p \wedge q) \wedge r \Rightarrow p \wedge (q \wedge r)$.

```
logic_and_assoc (p q r : Prop) : (p ∧ q) ∧ r → p ∧ (q ∧ r)
``` -/
TheoremDoc logic_and_assoc as "logic_and_assoc" in "Logic"

/-- $\neg(p \wedge \neg p)$.

```
logic_no_clash (p : Prop) : ¬ (p ∧ ¬ p)
``` -/
TheoremDoc logic_no_clash as "logic_no_clash" in "Logic"

/-- $(\neg q \Rightarrow \neg p) \Rightarrow (p \Rightarrow q)$.

```
logic_contra_backward (p q : Prop) (g : ¬ q → ¬ p) : p → q
``` -/
TheoremDoc logic_contra_backward as "logic_contra_backward" in "Logic"

/-- $(p \Rightarrow q) \Leftrightarrow (\neg p \vee q)$.

```
logic_imp_or (p q : Prop) : (p → q) ↔ (¬ p ∨ q)
``` -/
TheoremDoc logic_imp_or as "logic_imp_or" in "Logic"

/-- $(\forall x,\ \neg P(x)) \Rightarrow \neg(\exists x,\ P(x))$.

```
logic_none {X : Type} (P : X → Prop) (h : ∀ x, ¬ P x) : ¬ ∃ x, P x
``` -/
TheoremDoc logic_none as "logic_none" in "Logic"

/-- $\neg(\forall x,\ \neg P(x)) \Rightarrow \exists x,\ P(x)$.

```
logic_some {X : Type} (P : X → Prop) (h : ¬ ∀ x, ¬ P x) : ∃ x, P x
``` -/
TheoremDoc logic_some as "logic_some" in "Logic"

/-- From the long definition of $\exists!$ to the short one.

```
unique_long_short {X : Type} (P : X → Prop) (x : X) (hx : P x)
    (hu : ∀ y z, P y ∧ P z → y = z) : ∃ x, ∀ y, P y ↔ x = y
``` -/
TheoremDoc unique_long_short as "unique_long_short" in "Logic"

/-- From the short definition of $\exists!$ to the long one.

```
unique_short_long {X : Type} (P : X → Prop) (x : X) (hx : ∀ y, P y ↔ x = y) :
    P x ∧ ∀ y z, P y ∧ P z → y = z
``` -/
TheoremDoc unique_short_long as "unique_short_long" in "Logic"

/-- Exactly one $y$ is equal to $x$.

```
logic_exactly_one {X : Type} (x : X) : ∃! y : X, x = y
``` -/
TheoremDoc logic_exactly_one as "logic_exactly_one" in "Logic"


/-! ### What a proof is -/

/-- If $a$, $b$ and $a \wedge b \Rightarrow q$ are tautologies, then so is $q$.

```
M_preserves_tautology {a b q : Formula} (ha : Tautology a) (hb : Tautology b)
  (h : Tautology (Formula.impl (Formula.conj a b) q)) : Tautology q
``` -/
TheoremDoc M_preserves_tautology as "M_preserves_tautology" in "Proofs"

/-- In a proof without axioms, every line is a tautology.

```
every_line_tautology {ls : List Formula} (h : IsProof [] ls) (q : Formula) :
  q ∈ ls → Tautology q
``` -/
TheoremDoc every_line_tautology as "every_line_tautology" in "Proofs"

/-- $\vdash p$ if, and only if, $p$ is a tautology.

```
proves_iff_tautology (p : Formula) : Proves [] p ↔ Tautology p
``` -/
TheoremDoc proves_iff_tautology as "proves_iff_tautology" in "Proofs"

/-- From the axioms $s$ and $\neg s$, every proposition $q$ can be proven.

```
contradictory_axioms (s q : Formula) : Proves [s, Formula.neg s] q
``` -/
TheoremDoc contradictory_axioms as "contradictory_axioms" in "Proofs"

/-- A proof that uses a tautology $t$ as an axiom is also a proof without it.

```
drop_tautology {t : Formula} (ht : Tautology t) {ax ls : List Formula}
  (h : IsProof (t :: ax) ls) : IsProof ax ls
``` -/
TheoremDoc drop_tautology as "drop_tautology" in "Proofs"

/-- Propositional logic is consistent: $\exists q : \neg (\vdash q)$.

```
propositional_logic_consistent : Consistent []
``` -/
TheoremDoc propositional_logic_consistent as "propositional_logic_consistent" in "Proofs"

/-- With the careless reading of (M), every proposition $q$ has a proof without axioms.

```
loose_reading_explodes (q : Formula) : ∃ ls, IsLooseProof [] (ls ++ [q])
``` -/
TheoremDoc loose_reading_explodes as "loose_reading_explodes" in "Proofs"

/-- An axiom may be written down as the next line.

```
proof_add_axiom {ax ls : List Formula} {p : Formula} (h : IsProof ax ls) (hp : p ∈ ax) :
    IsProof ax (ls ++ [p])
``` -/
TheoremDoc proof_add_axiom as "proof_add_axiom" in "Proofs"

/-- Every tautology has a proof without axioms.

```
proof_of_tautology {p : Formula} (hp : Tautology p) : Proves [] p
``` -/
TheoremDoc proof_of_tautology as "proof_of_tautology" in "Proofs"

/-- Two axioms, written below each other, are a proof.

```
proof_two_axioms {ax : List Formula} {a b : Formula} (ha : a ∈ ax) (hb : b ∈ ax) :
    IsProof ax [a, b]
``` -/
TheoremDoc proof_two_axioms as "proof_two_axioms" in "Proofs"

/-- Every line of the longer list is an old line, or the new one.

```
line_old_or_new {ls : List Formula} {p q : Formula} (h : q ∈ ls ++ [p]) : q ∈ ls ∨ q = p
``` -/
TheoremDoc line_old_or_new as "line_old_or_new" in "Proofs"


/-! ### Sets -/

/-- There is exactly one set with no elements: $\exists!\, e,\ \forall y,\ y \notin e$.

```
empty_unique {V : Type} [SchullerZF V] : ∃! e, ∀ (y : V), y ∉ e
``` -/
TheoremDoc empty_unique as "empty_unique" in "ZF"

/-- $x = y \Leftrightarrow (x \subseteq y) \wedge (y \subseteq x)$.

```
eq_iff_subset {V : Type} [SchullerZF V] (x y : V) : x = y ↔ x ⊆ y ∧ y ⊆ x
``` -/
TheoremDoc eq_iff_subset as "eq_iff_subset" in "ZF"

/-- There is no set $u$ with $\forall x : (x \notin x \Leftrightarrow x \in u)$.

```
russell {V : Type} [SchullerZF V] : ¬∃ u, ∀ (x : V), x ∉ x ↔ x ∈ u
``` -/
TheoremDoc russell as "russell" in "ZF"

/-- $\{x, y\} = \{y, x\}$.

```
pair_symm {V : Type} [SchullerZF V] {x y p q : V} (hp : ∀ (z : V), z ∈ p ↔ z = x ∨ z = y)
  (hq : ∀ (z : V), z ∈ q ↔ z = y ∨ z = x) : p = q
``` -/
TheoremDoc pair_symm as "pair_symm" in "ZF"

/-- For all $a, b, c$ there is a set whose elements are exactly $a$, $b$ and $c$.

```
three_elements {V : Type} [SchullerZF V] (a b c : V) : ∃ s, ∀ (z : V), z ∈ s ↔ z = a ∨ z = b ∨ z = c
``` -/
TheoremDoc three_elements as "three_elements" in "ZF"

/-- The relation $R(x,y) := (P(x) \wedge x = y) \vee (\neg P(x) \wedge w = y)$ is functional.

```
keep_or_send {V : Type} [SchullerZF V] (P : V → Prop) (w x : V) : ∃! y, P x ∧ x = y ∨ ¬P x ∧ w = y
``` -/
TheoremDoc keep_or_send as "keep_or_send" in "ZF"

/-- If $m$ is a set and $P$ a predicate, then $\{z \in m \mid P(z)\}$ is a set.

```
comprehension {V : Type} [SchullerZF V] (P : V → Prop) (m : V) : ∃ s, ∀ (z : V), z ∈ s ↔ z ∈ m ∧ P z
``` -/
TheoremDoc comprehension as "comprehension" in "ZF"

/-- There is no set $u$ with $\forall x,\ x \in u$.

```
no_universe {V : Type} [SchullerZF V] : ¬∃ u, ∀ (x : V), x ∈ u
``` -/
TheoremDoc no_universe as "no_universe" in "ZF"

/-- $m \setminus u$ is a set.

```
complement {V : Type} [SchullerZF V] (m u : V) : ∃ c, ∀ (z : V), z ∈ c ↔ z ∈ m ∧ z ∉ u
``` -/
TheoremDoc complement as "complement" in "ZF"

/-- If $x$ is non-empty, there is a set whose elements are exactly the common elements of all $b \in x$.

```
intersection {V : Type} [SchullerZF V] (x : V) (hx : ∃ b, b ∈ x) : ∃ i, ∀ (a : V), a ∈ i ↔ ∀ b ∈ x, a ∈ b
``` -/
TheoremDoc intersection as "intersection" in "ZF"


/-- There is an inductive set that is contained in every inductive set.

```
naturals_exist {V : Type} [SchullerZF V] : ∃ N, IsInductive N ∧ ∀ (J : V), IsInductive J → N ⊆ J
``` -/
TheoremDoc naturals_exist as "naturals_exist" in "ZF"

/-- $\{a\} = \{b\} \Rightarrow a = b$.

```
single_injective {V : Type} [SchullerZF V] {a b : V} (h : Single a = Single b) : a = b
``` -/
TheoremDoc single_injective as "single_injective" in "ZF"

/-- $\{a\} \neq \emptyset$.

```
single_ne_empty {V : Type} [SchullerZF V] (a : V) : Single a ≠ ∅
``` -/
TheoremDoc single_ne_empty as "single_ne_empty" in "ZF"

/-- If $c \subseteq \{a, b\}$, then $c$ is $\emptyset$, $\{a\}$, $\{b\}$ or $\{a, b\}$.

```
subset_pair {V : Type} [SchullerZF V] (a b c : V) (h : c ⊆ Pair a b) :
  c = ∅ ∨ c = Single a ∨ c = Single b ∨ c = Pair a b
``` -/
TheoremDoc subset_pair as "subset_pair" in "ZF"

/-- $\emptyset$, $\{a\}$, $\{b\}$ and $\{a, b\}$ are subsets of $\{a, b\}$.

```
all_four {V : Type} [SchullerZF V] (a b c : V)
  (h : c = ∅ ∨ c = Single a ∨ c = Single b ∨ c = Pair a b) : c ⊆ Pair a b
``` -/
TheoremDoc all_four as "all_four" in "ZF"

/-- $x \notin x$.

```
no_self_member {V : Type} [SchullerZF V] (x : V) : x ∉ x
``` -/
TheoremDoc no_self_member as "no_self_member" in "ZF"

/-- No two sets contain each other: $\neg(a \in b \wedge b \in a)$.

```
no_two_cycle {V : Type} [SchullerZF V] (a b : V) : ¬(a ∈ b ∧ b ∈ a)
``` -/
TheoremDoc no_two_cycle as "no_two_cycle" in "ZF"

/-- $\{a, y\} = \{a, b\} \Rightarrow y = b$.

```
pair_cancel {V : Type} [SchullerZF V] {a b y : V} (h : Pair a y = Pair a b) : y = b
``` -/
TheoremDoc pair_cancel as "pair_cancel" in "ZF"

/-- With $(x, y) := \{x, \{x, y\}\}$: if $(x, y) = (a, b)$, then $x = a$ and $y = b$.

```
ordered_pair {V : Type} [SchullerZF V] {x y a b : V} (h : OPair x y = OPair a b) : x = a ∧ y = b
``` -/
TheoremDoc ordered_pair as "ordered_pair" in "ZF"

/-- $x \times y$ is a set.

```
product_exists {V : Type} [SchullerZF V] (x y U : V) (hx : x ⊆ U) (hy : y ⊆ U) :
  ∃ p, ∀ (z : V), z ∈ p ↔ ∃ a b, a ∈ x ∧ b ∈ y ∧ z = OPair a b
``` -/
TheoremDoc product_exists as "product_exists" in "ZF"

/-- There are $a \in x$ and $b \in y$ with $(a, b) \notin \mathcal P(\mathcal P(\bigcup\{x, y\}))$.

```
notes_container_too_small {V : Type} [SchullerZF V] :
  ∃ x y a b,
    a ∈ x ∧
      b ∈ y ∧ OPair a b ∉ Power (Power (BigUnion (Pair x y)))
``` -/
TheoremDoc notes_container_too_small as "notes_container_too_small" in "ZF"

/-- If the elements of $x$ are non-empty and mutually disjoint, there is a set $s$ with $\forall a \in x,\ \exists!\, b \in a,\ b \in s$.

```
choice_for_free {V : Type} [SchullerZF V] (x : V) (hne : ∀ a ∈ x, ∃ b, b ∈ a)
  (hdisj : ∀ (a a' : V), a ∈ x → a' ∈ x → a ≠ a' → ¬∃ z ∈ a, z ∈ a') : ∃ s, ∀ a ∈ x, ∃! b, b ∈ a ∧ b ∈ s
``` -/
TheoremDoc choice_for_free as "choice_for_free" in "ZF"

/-- If $x \subseteq y$ and $y \subseteq x$, then $x = y$.

```
eq_of_subsets {x y : V} (h1 : x ⊆ y) (h2 : y ⊆ x) : x = y
``` -/
TheoremDoc eq_of_subsets as "eq_of_subsets" in "ZF"

/-- Two sets without elements are equal.

```
empty_sets_equal {e e' : V} (he : ∀ y : V, y ∉ e) (he' : ∀ y : V, y ∉ e') : e = e'
``` -/
TheoremDoc empty_sets_equal as "empty_sets_equal" in "ZF"

/-- For every $a$ there is a set whose only element is $a$.

```
singleton_exists (a : V) : ∃ s : V, ∀ z : V, z ∈ s ↔ z = a
``` -/
TheoremDoc singleton_exists as "singleton_exists" in "ZF"

/-- For all $a, b$ there is a set whose elements are those of $a$ and those of $b$.

```
binary_union (a b : V) : ∃ u : V, ∀ z : V, z ∈ u ↔ z ∈ a ∨ z ∈ b
``` -/
TheoremDoc binary_union as "binary_union" in "ZF"

/-- No proposition is equivalent to its own negation.

```
no_self_denial (p : Prop) : ¬ (¬ p ↔ p)
``` -/
TheoremDoc no_self_denial as "no_self_denial" in "ZF"

/-- For a map $f$, the image $\{f(x) \mid x \in m\}$ is a set.

```
image_exists (f : V → V) (m : V) : ∃ i : V, ∀ y : V, y ∈ i ↔ ∃ x : V, x ∈ m ∧ f x = y
``` -/
TheoremDoc image_exists as "image_exists" in "ZF"

/-- If $P(x)$, the only $y$ with $(P(x) \wedge x = y) \vee (\neg P(x) \wedge w = y)$ is $x$.

```
keep_good (P : V → Prop) (w x : V) (hx : P x) :
    ∃! y : V, (P x ∧ x = y) ∨ (¬ P x ∧ w = y)
``` -/
TheoremDoc keep_good as "keep_good" in "ZF"

/-- If no element of $m$ has the property $P$, then $\{z \in m \mid P(z)\}$ is a set.

```
comprehension_none (P : V → Prop) (m : V) (h : ¬ ∃ w : V, w ∈ m ∧ P w) :
    ∃ s : V, ∀ z : V, z ∈ s ↔ (z ∈ m ∧ P z)
``` -/
TheoremDoc comprehension_none as "comprehension_none" in "ZF"

/-- If some $w \in m$ has the property $P$, then $\{z \in m \mid P(z)\}$ is a set.

```
comprehension_some (P : V → Prop) (m w : V) (hwm : w ∈ m) (hw : P w) :
    ∃ s : V, ∀ z : V, z ∈ s ↔ (z ∈ m ∧ P z)
``` -/
TheoremDoc comprehension_some as "comprehension_some" in "ZF"

/-- $\emptyset \in \mathcal P(x)$.

```
empty_mem_power (x : V) : ∅ ∈ Power x
``` -/
TheoremDoc empty_mem_power as "empty_mem_power" in "ZF"

/-- $\{a\} \in \mathcal P(x) \Leftrightarrow a \in x$.

```
single_mem_power (a x : V) : Single a ∈ Power x ↔ a ∈ x
``` -/
TheoremDoc single_mem_power as "single_mem_power" in "ZF"

/-- If $a \in c$ and every element of $c$ is $a$, then $c = \{a\}$.

```
eq_single {a c : V} (ha : a ∈ c) (hc : ∀ z : V, z ∈ c → z = a) : c = Single a
``` -/
TheoremDoc eq_single as "eq_single" in "ZF"

/-- If $c \subseteq \{a, b\}$ contains $a$ and $b$, then $c = \{a, b\}$.

```
eq_pair {a b c : V} (h : c ⊆ Pair a b) (ha : a ∈ c) (hb : b ∈ c) : c = Pair a b
``` -/
TheoremDoc eq_pair as "eq_pair" in "ZF"

/-- If $c \subseteq \{a, b\}$ contains $a$ but not $b$, then $c = \{a\}$.

```
eq_single_left {a b c : V} (h : c ⊆ Pair a b) (ha : a ∈ c) (hb : b ∉ c) : c = Single a
``` -/
TheoremDoc eq_single_left as "eq_single_left" in "ZF"

/-- $x$ and $\{x\}$ have no common element.

```
foundation_single (x : V) : ¬ ∃ z : V, z ∈ x ∧ z ∈ Single x
``` -/
TheoremDoc foundation_single as "foundation_single" in "ZF"

/-- $a$ or $b$ has no element in common with $\{a, b\}$.

```
foundation_pair (a b : V) :
    (¬ ∃ z : V, z ∈ a ∧ z ∈ Pair a b) ∨ (¬ ∃ z : V, z ∈ b ∧ z ∈ Pair a b)
``` -/
TheoremDoc foundation_pair as "foundation_pair" in "ZF"

/-- $\{x, y\} \neq x$.

```
pair_ne_first (x y : V) : Pair x y ≠ x
``` -/
TheoremDoc pair_ne_first as "pair_ne_first" in "ZF"

/-- It is impossible that $x = \{a, b\}$ and $\{x, y\} = a$.

```
pair_trap {x y a b : V} (h1 : x = Pair a b) (h2 : Pair x y = a) : False
``` -/
TheoremDoc pair_trap as "pair_trap" in "ZF"

/-- If $a, b \in U$, then $\{a, b\} \in \mathcal P(U)$.

```
pair_mem_power {a b U : V} (ha : a ∈ U) (hb : b ∈ U) : Pair a b ∈ Power U
``` -/
TheoremDoc pair_mem_power as "pair_mem_power" in "ZF"

/-- If $a, b \in U$, then $(a, b) \subseteq U \cup \mathcal P(U)$.

```
opair_subset {a b U : V} (ha : a ∈ U) (hb : b ∈ U) :
    OPair a b ⊆ BigUnion (Pair U (Power U))
``` -/
TheoremDoc opair_subset as "opair_subset" in "ZF"

/-- If $(a, b) \in \mathcal P(\mathcal P(U))$, then $a \subseteq U$.

```
first_subset {a b U : V} (h : OPair a b ∈ Power (Power U)) : a ⊆ U
``` -/
TheoremDoc first_subset as "first_subset" in "ZF"

/-- $\emptyset \notin \{\{\emptyset\}\}$.

```
empty_not_in_box : (∅ : V) ∉ Single (Single (∅ : V))
``` -/
TheoremDoc empty_not_in_box as "empty_not_in_box" in "ZF"

/-- If $c$ picks an element from each $a \in x$, the picks form a set.

```
picks_exist (x : V) (c : ∀ a : V, a ∈ x → V) (hc : ∀ (a : V) (h : a ∈ x), c a h ∈ a) :
    ∃ s : V, ∀ z : V, z ∈ s ↔ ∃ a, ∃ h : a ∈ x, z = c a h
``` -/
TheoremDoc picks_exist as "picks_exist" in "ZF"


/-! ### Maps -/

/-- If for each $a$ there is exactly one $b$ with $R(a,b)$, then there is a map $\varphi$ with $R(a,b) \Leftrightarrow \varphi(a) = b$.

```
relation_to_map {A B : Type} (R : A → B → Prop) (h : ∀ (a : A), ∃! b, R a b) : ∃ φ, ∀ (a : A) (b : B), R a b ↔ φ a = b
``` -/
TheoremDoc relation_to_map as "relation_to_map" in "Maps"

/-- $\xi \circ (\psi \circ \varphi) = (\xi \circ \psi) \circ \varphi$.

```
comp_associative {A B C D : Type} (φ : A → B) (ψ : B → C) (ξ : C → D) : ξ ∘ ψ ∘ φ = (ξ ∘ ψ) ∘ φ
``` -/
TheoremDoc comp_associative as "comp_associative" in "Maps"

/-- If $\varphi : A \to B$ is injective and surjective, there is a map $\psi$ with $\psi \circ \varphi = \mathrm{id}_A$ and $\varphi \circ \psi = \mathrm{id}_B$.

```
inverse_exists {A B : Type} (φ : A → B) (hi : Injective φ) (hs : Surjective φ) :
  ∃ ψ, ψ ∘ φ = id ∧ φ ∘ ψ = id
``` -/
TheoremDoc inverse_exists as "inverse_exists" in "Maps"

/-- If $\psi \circ \varphi = \mathrm{id}_A$ and $\varphi \circ \chi = \mathrm{id}_B$, then $\psi = \chi$.

```
inverse_unique {A B : Type} (φ : A → B) (ψ χ : B → A) (h : ψ ∘ φ = id) (k : φ ∘ χ = id) : ψ = χ
``` -/
TheoremDoc inverse_unique as "inverse_unique" in "Maps"

/-- A map with a two-sided inverse is injective and surjective.

```
only_bijections {A B : Type} (φ : A → B) (ψ : B → A) (h : ψ ∘ φ = id) (k : φ ∘ ψ = id) :
  Injective φ ∧ Surjective φ
``` -/
TheoremDoc only_bijections as "only_bijections" in "Maps"

/-- $\mathrm{preim}_\varphi(\emptyset) = \emptyset$ and $\mathrm{preim}_\varphi(B) = A$.

```
preim_empty_univ {A B : Type} (φ : A → B) : φ ⁻¹' ∅ = ∅ ∧ φ ⁻¹' univ = univ
``` -/
TheoremDoc preim_empty_univ as "preim_empty_univ" in "Maps"

/-- $\mathrm{preim}_\varphi(U \setminus V) = \mathrm{preim}_\varphi(U) \setminus \mathrm{preim}_\varphi(V)$.

```
preim_diff {A B : Type} (φ : A → B) (U V : Set B) : φ ⁻¹' (U \ V) = φ ⁻¹' U \ φ ⁻¹' V
``` -/
TheoremDoc preim_diff as "preim_diff" in "Maps"

/-- $\mathrm{preim}_\varphi(\bigcup C) = \bigcup_{V \in C} \mathrm{preim}_\varphi(V)$.

```
preim_union {A B : Type} (φ : A → B) (C : Set (Set B)) : φ ⁻¹' ⋃₀ C = ⋃₀ {S | ∃ V ∈ C, S = φ ⁻¹' V}
``` -/
TheoremDoc preim_union as "preim_union" in "Maps"

/-- $\mathrm{preim}_\varphi(\bigcap C) = \bigcap_{V \in C} \mathrm{preim}_\varphi(V)$.

```
preim_inter {A B : Type} (φ : A → B) (C : Set (Set B)) : φ ⁻¹' ⋂₀ C = ⋂₀ {S | ∃ V ∈ C, S = φ ⁻¹' V}
``` -/
TheoremDoc preim_inter as "preim_inter" in "Maps"

/-- There are a proper subset $B \subset \mathbb N$ and a bijection $\varphi : \mathbb N \to B$.

```
nat_infinite : ∃ B, B ≠ univ ∧ ∃ φ, (∀ (n : ℕ), φ n ∈ B) ∧ Injective φ ∧ ∀ b ∈ B, ∃ n, φ n = b
``` -/
TheoremDoc nat_infinite as "nat_infinite" in "Maps"

/-- If $A$ is finite and $\varphi : A \to B \subseteq A$ is injective, then $B = A$.

```
finite_not_infinite {A : Type} [Finite A] (B : Set A) (φ : A → A) (hB : ∀ (a : A), φ a ∈ B)
  (hi : Injective φ) : B = univ
``` -/
TheoremDoc finite_not_infinite as "finite_not_infinite" in "Maps"

/-- If $A$ is not finite, there is an injective map $\varphi : A \to A$ that is not surjective.

```
infinite_hotel {A : Type} [Infinite A] : ∃ φ, Injective φ ∧ ¬Surjective φ
``` -/
TheoremDoc infinite_hotel as "infinite_hotel" in "Maps"


/-! ### Equivalence -/

/-- If a relation is symmetric and transitive, and nobody is related to themselves, then nobody is related to anybody.

```
siblings {M : Type} (r : M → M → Prop) (hsymm : ∀ (p q : M), r p q → r q p)
  (htrans : ∀ (p q s : M), r p q ∧ r q s → r p s) (hirr : ∀ (p : M), ¬r p p) : ¬∃ p q, r p q
``` -/
TheoremDoc siblings as "siblings" in "Classes"

/-- $a \in [m] \Rightarrow [a] = [m]$.

```
class_eq {M : Type} {r : M → M → Prop} (h : Equivalence r) {a m : M} (ha : a ∈ cls r m) :
  cls r a = cls r m
``` -/
TheoremDoc class_eq as "class_eq" in "Classes"

/-- Either $[m] = [n]$ or $[m] \cap [n] = \emptyset$.

```
classes_disjoint {M : Type} {r : M → M → Prop} (h : Equivalence r) (m n : M) :
  cls r m = cls r n ∨ cls r m ∩ cls r n = ∅
``` -/
TheoremDoc classes_disjoint as "classes_disjoint" in "Classes"

/-- There is a set $R$ that contains exactly one element of each class.

```
representatives {M : Type} {r : M → M → Prop} (h : Equivalence r) : ∃ R, ∀ (m : M), ∃! x, x ∈ R ∧ x ∈ cls r m
``` -/
TheoremDoc representatives as "representatives" in "Classes"

/-- $m \sim n :\Leftrightarrow n - m \in 2\mathbb Z$ is an equivalence relation.

```
parity_equiv : Equivalence SameParity
``` -/
TheoremDoc parity_equiv as "parity_equiv" in "Classes"

/-- Every class is $[0]$ or $[1]$, and these two are different.

```
two_classes :
  (∀ (m : ℤ),
      cls SameParity m = cls SameParity 0 ∨
        cls SameParity m = cls SameParity 1) ∧
    cls SameParity 0 ≠ cls SameParity 1
``` -/
TheoremDoc two_classes as "two_classes" in "Classes"

/-- If $a \sim a'$ and $b \sim b'$, then $a + b \sim a' + b'$.

```
add_well_defined {a a' b b' : ℤ} (ha : SameParity a a') (hb : SameParity b b') :
  SameParity (a + b) (a' + b')
``` -/
TheoremDoc add_well_defined as "add_well_defined" in "Classes"

/-- There is no map $\star$ on classes with $[a] \star [b] = \frac a b$ for all $a, b$.

```
div_ill_defined :
  ¬∃ op, ∀ (a b : ℤ), op (cls SameParity a) (cls SameParity b) = ↑a / ↑b
``` -/
TheoremDoc div_ill_defined as "div_ill_defined" in "Classes"


/-! ### Numbers -/

/-- $2 + 1 = 3$ and $1 + 2 = 3$.

```
two_plus_one :
  NN.S (NN.S NN.zero) + NN.S NN.zero =
      NN.S (NN.S (NN.S NN.zero)) ∧
    NN.S NN.zero + NN.S (NN.S NN.zero) =
      NN.S (NN.S (NN.S NN.zero))
``` -/
TheoremDoc two_plus_one as "two_plus_one" in "Numbers"

/-- $0 + m = m$.

```
zero_add_nn (m : NN) : NN.zero + m = m
``` -/
TheoremDoc zero_add_nn as "zero_add_nn" in "Numbers"

/-- $S(m) + n = S(m + n)$.

```
succ_add_nn (m n : NN) : NN.S m + n = NN.S (m + n)
``` -/
TheoremDoc succ_add_nn as "succ_add_nn" in "Numbers"

/-- $m + n = n + m$.

```
add_comm_nn (m n : NN) : m + n = n + m
``` -/
TheoremDoc add_comm_nn as "add_comm_nn" in "Numbers"

/-- $(m + n) + p = m + (n + p)$.

```
add_assoc_nn (m n p : NN) : m + n + p = m + (n + p)
``` -/
TheoremDoc add_assoc_nn as "add_assoc_nn" in "Numbers"

/-- If $m + n = 0$ in $\mathbb N$, then $m = 0$.

```
no_inverses (m n : NN) (h : m + n = NN.zero) : m = NN.zero
``` -/
TheoremDoc no_inverses as "no_inverses" in "Numbers"

/-- $(m,n) \sim (p,q) :\Leftrightarrow m + q = p + n$ is an equivalence relation on $\mathbb N \times \mathbb N$.

```
same_diff_equiv : Equivalence SameDiff
``` -/
TheoremDoc same_diff_equiv as "same_diff_equiv" in "Numbers"

/-- If $(m,n) \sim (m',n')$ and $(p,q) \sim (p',q')$, then $(m+p, n+q) \sim (m'+p', n'+q')$.

```
int_add_well_defined {m n m' n' p q p' q' : ℕ} (h : SameDiff (m, n) (m', n'))
  (k : SameDiff (p, q) (p', q')) : SameDiff (m + p, n + q) (m' + p', n' + q')
``` -/
TheoremDoc int_add_well_defined as "int_add_well_defined" in "Numbers"

/-- $2 +_{\mathbb Z} (-3) = -1$.

```
hallelujah : ZZ.mk 2 0 + ZZ.mk 0 3 = ZZ.mk 0 1
``` -/
TheoremDoc hallelujah as "hallelujah" in "Numbers"

/-- Every integer $[(m, n)]$ has an additive inverse.

```
int_inverse (m n : ℕ) : ∃ p q, ZZ.mk m n + ZZ.mk p q = ZZ.mk 0 0
``` -/
TheoremDoc int_inverse as "int_inverse" in "Numbers"

/-- The map $\iota(n) = [(n, 0)]$ is injective and respects addition.

```
nat_into_int :
  (∀ (m n : ℕ), ZZ.mk m 0 = ZZ.mk n 0 → m = n) ∧
    ∀ (m n : ℕ), ZZ.mk m 0 + ZZ.mk n 0 = ZZ.mk (m + n) 0
``` -/
TheoremDoc nat_into_int as "nat_into_int" in "Numbers"

/-- If $(p,q) \sim (r,s)$ and $(r,s) \sim (t,u)$ with $s \neq 0$, then $(p,q) \sim (t,u)$.

```
rat_trans {p q r s t u : ℤ} (hs : s ≠ 0) (h : p * s = q * r) (k : r * u = s * t) : p * u = q * t
``` -/
TheoremDoc rat_trans as "rat_trans" in "Numbers"

/-- If $(p,q) \sim (p',q')$ and $(r,s) \sim (r',s')$, then $(ps + rq, qs) \sim (p's' + r'q', q's')$.

```
rat_add_well_defined {p q r s p' q' r' s' : ℤ} (h : p * q' = q * p') (k : r * s' = s * r') :
  (p * s + r * q) * (q' * s') = q * s * (p' * s' + r' * q')
``` -/
TheoremDoc rat_add_well_defined as "rat_add_well_defined" in "Numbers"

/-- If $(p,q) \sim (p',q')$ and $(r,s) \sim (r',s')$, then $(pr, qs) \sim (p'r', q's')$.

```
rat_mul_well_defined {p q r s p' q' r' s' : ℤ} (h : p * q' = q * p') (k : r * s' = s * r') :
  p * r * (q' * s') = q * s * (p' * r')
``` -/
TheoremDoc rat_mul_well_defined as "rat_mul_well_defined" in "Numbers"

/-- $(p, 1) \sim (r, 1) \Rightarrow p = r$.

```
int_into_rat {p r : ℤ} (h : p * 1 = 1 * r) : p = r
``` -/
TheoremDoc int_into_rat as "int_into_rat" in "Numbers"


/-! ### Topology -/

/-- $\{\emptyset, M\}$ is a topology on any set $M$.

```
chaotic {M : Type} : IsTopology {∅, univ}
``` -/
TheoremDoc chaotic as "chaotic" in "Topology"

/-- $\mathcal P(M)$ is a topology on any set $M$.

```
discrete {M : Type} : IsTopology univ
``` -/
TheoremDoc discrete as "discrete" in "Topology"

/-- $\{\emptyset, M\} \subseteq \mathcal O \subseteq \mathcal P(M)$ for every topology $\mathcal O$ on $M$.

```
coarsest_finest {M : Type} (O : Set (Set M)) (hO : IsTopology O) : {∅, univ} ⊆ O ∧ O ⊆ univ
``` -/
TheoremDoc coarsest_finest as "coarsest_finest" in "Topology"

/-- If $\mathcal O$ is closed under arbitrary unions, then $\emptyset \in \mathcal O$.

```
empty_mem_of_sUnion {M : Type} (O : Set (Set M)) (h : ∀ C ⊆ O, ⋃₀ C ∈ O) : ∅ ∈ O
``` -/
TheoremDoc empty_mem_of_sUnion as "empty_mem_of_sUnion" in "Topology"

/-- $\{\emptyset, \{a\}, \{b\}, \{a,b\}, \{a,b,c\}\}$ is a topology on $\{a,b,c\}$.

```
three_points : IsFinTopology {∅, {0}, {1}, {0, 1}, {0, 1, 2}}
``` -/
TheoremDoc three_points as "three_points" in "Topology"

/-- There is exactly 1 topology on a set with one point, and there are exactly 4 on a set with two points.

```
how_many : Finset.card {O | IsFinTopology O} = 1 ∧ Finset.card {O | IsFinTopology O} = 4
``` -/
TheoremDoc how_many as "how_many" in "Topology"

/-- $\{\emptyset, A, M\}$ is a topology on $M$, for any $A \subseteq M$.

```
one_set {M : Type} (A : Set M) : IsTopology {∅, A, univ}
``` -/
TheoremDoc one_set as "one_set" in "Topology"

/-- $\{\emptyset, \{1\}, \{2\}, \{1,2,3,4\}\}$ is not a topology on $\{1,2,3,4\}$.

```
two_sets : ¬IsFinTopology {∅, {0}, {1}, {0, 1, 2, 3}}
``` -/
TheoremDoc two_sets as "two_sets" in "Topology"

/-- $\emptyset$ and $M$ are both open and closed.

```
clopen {M : Type} (O : Set (Set M)) (hO : IsTopology O) : (∅ ∈ O ∧ ∅ᶜ ∈ O) ∧ univ ∈ O ∧ univᶜ ∈ O
``` -/
TheoremDoc clopen as "clopen" in "Topology"

/-- $\{a\}$ is open but not closed, $\{b,c\}$ is closed but not open, $\{b\}$ is neither.

```
neither_door (O : Finset (Finset (Fin 3))) (hO : O = {∅, {0}, {0, 1}, {0, 1, 2}}) :
  ({0} ∈ O ∧ {0}ᶜ ∉ O) ∧ ({1, 2} ∉ O ∧ {1, 2}ᶜ ∈ O) ∧ {1} ∉ O ∧ {1}ᶜ ∉ O
``` -/
TheoremDoc neither_door as "neither_door" in "Topology"


/-! ### StandardTopology -/

/-- $\emptyset \in \mathcal O_{\mathrm{std}}$ and $\mathbb R^d \in \mathcal O_{\mathrm{std}}$.

```
std_empty_whole (X : Type) [MetricSpace X] : ∅ ∈ Ostd X ∧ univ ∈ Ostd X
``` -/
TheoremDoc std_empty_whole as "std_empty_whole" in "Topology"

/-- $U, V \in \mathcal O_{\mathrm{std}} \Rightarrow U \cap V \in \mathcal O_{\mathrm{std}}$.

```
std_inter {X : Type} [MetricSpace X] (U : Set X) (hU : U ∈ Ostd X) (V : Set X) (hV : V ∈ Ostd X) :
  U ∩ V ∈ Ostd X
``` -/
TheoremDoc std_inter as "std_inter" in "Topology"

/-- $C \subseteq \mathcal O_{\mathrm{std}} \Rightarrow \bigcup C \in \mathcal O_{\mathrm{std}}$.

```
std_union {X : Type} [MetricSpace X] (C : Set (Set X)) (hC : C ⊆ Ostd X) : ⋃₀ C ∈ Ostd X
``` -/
TheoremDoc std_union as "std_union" in "Topology"

/-- $\mathcal O_{\mathrm{std}}$ is a topology.

```
std_isTopology (X : Type) [MetricSpace X] : IsTopology (Ostd X)
``` -/
TheoremDoc std_isTopology as "std_isTopology" in "Topology"

/-- $(a, b) \in \mathcal O_{\mathrm{std}}$.

```
interval_open (a b : ℝ) : Ioo a b ∈ Ostd ℝ
``` -/
TheoremDoc interval_open as "interval_open" in "Topology"

/-- $(0,1) \cup (2,3) \in \mathcal O_{\mathrm{std}}$.

```
two_intervals : Ioo 0 1 ∪ Ioo 2 3 ∈ Ostd ℝ
``` -/
TheoremDoc two_intervals as "two_intervals" in "Topology"

/-- $(0, 1] \notin \mathcal O_{\mathrm{std}}$.

```
half_open : Ioc 0 1 ∉ Ostd ℝ
``` -/
TheoremDoc half_open as "half_open" in "Topology"

/-- $[0, 1) \notin \mathcal O_{\mathrm{std}}$ and $[0, 1] \notin \mathcal O_{\mathrm{std}}$.

```
other_ends : Ico 0 1 ∉ Ostd ℝ ∧ Icc 0 1 ∉ Ostd ℝ
``` -/
TheoremDoc other_ends as "other_ends" in "Topology"

/-- $B_r(p) \in \mathcal O_{\mathrm{std}}$.

```
ball_open {X : Type} [MetricSpace X] (p : X) (r : ℝ) : Metric.ball p r ∈ Ostd X
``` -/
TheoremDoc ball_open as "ball_open" in "Topology"

/-- $\{a\}$ is closed in $\mathcal O_{\mathrm{std}}$.

```
points_closed {X : Type} [MetricSpace X] (a : X) : {a}ᶜ ∈ Ostd X
``` -/
TheoremDoc points_closed as "points_closed" in "Topology"

/-- $\{x \mid \|x - p\| > r\} \in \mathcal O_{\mathrm{std}}$.

```
outside_open {X : Type} [MetricSpace X] (p : X) (r : ℝ) : {x | r < dist x p} ∈ Ostd X
``` -/
TheoremDoc outside_open as "outside_open" in "Topology"

/-- If $(1,0) \in S$ and $x_1 \le 1$ for all $x \in S$, then $S \notin \mathcal O_{\mathrm{std}}$.

```
edge_not_open (S : Set (Rd 2)) (h1 : pt 1 0 ∈ S) (h2 : ∀ x ∈ S, x 0 ≤ 1) :
  S ∉ Ostd (Rd 2)
``` -/
TheoremDoc edge_not_open as "edge_not_open" in "Topology"

/-- $\{(x, 0) \mid 0 < x < 1\}$ is not open in $\mathbb R^2$.

```
segment_not_open : {x | x 1 = 0 ∧ 0 < x 0 ∧ x 0 < 1} ∉ Ostd (Rd 2)
``` -/
TheoremDoc segment_not_open as "segment_not_open" in "Topology"


/-! ### NewTopologies -/

/-- If $\mathcal O$ is a topology on $M$ and $N \subseteq M$, then $\mathcal O|_N$ is a topology on $N$.

```
induced_isTopology {M : Type} (O : Set (Set M)) (hO : IsTopology O) (N : Set M) : IsTopology (induced N O)
``` -/
TheoremDoc induced_isTopology as "induced_isTopology" in "Topology"

/-- $(0, 1]$ is open in $([-1,1], \mathcal O_{\mathrm{std}}|_{[-1,1]})$.

```
relatively_open : {x | 0 < ↑x} ∈ induced (Icc (-1) 1) (Ostd ℝ)
``` -/
TheoremDoc relatively_open as "relatively_open" in "Topology"

/-- If $\mathcal O$ is a topology on $M$, then $\{U \mid \mathrm{preim}_q(U) \in \mathcal O\}$ is a topology on $M/\sim$.

```
quotient_isTopology {M Q : Type} (q : M → Q) (O : Set (Set M)) (hO : IsTopology O) :
  IsTopology (quotientTop q O)
``` -/
TheoremDoc quotient_isTopology as "quotient_isTopology" in "Topology"

/-- $\bigcup U = \mathrm{preim}_q(U)$ for every set $U$ of equivalence classes.

```
two_definitions {M : Type} {r : M → M → Prop} (h : Equivalence r) (U : Set (Set M))
  (hU : ∀ c ∈ U, ∃ m, c = cls r m) : ⋃₀ U = cls r ⁻¹' U
``` -/
TheoremDoc two_definitions as "two_definitions" in "Topology"

/-- $x \sim y :\Leftrightarrow \exists\, n \in \mathbb Z : x = y + 2 \pi n$ is an equivalence relation on $\mathbb R$.

```
circle_relation : Equivalence SameAngle
``` -/
TheoremDoc circle_relation as "circle_relation" in "Topology"

/-- $S^1 \setminus \{a\}$ is open in $S^1$.

```
circle_point_closed (a : Rd 2) : {x | ↑x ≠ a} ∈ induced UnitCircle (Ostd (Rd 2))
``` -/
TheoremDoc circle_point_closed as "circle_point_closed" in "Topology"

/-- For every $r > 0$, the circle has a point $x \neq (1, 0)$ with $\|x - (1,0)\| < r$.

```
circle_nearby (r : ℝ) (hr : 0 < r) : ∃ x ∈ UnitCircle, dist x (pt 1 0) < r ∧ x ≠ pt 1 0
``` -/
TheoremDoc circle_nearby as "circle_nearby" in "Topology"

/-- $\{(1, 0)\}$ is not open in $S^1$.

```
circle_point_not_open : {x | ↑x = pt 1 0} ∉ induced UnitCircle (Ostd (Rd 2))
``` -/
TheoremDoc circle_point_not_open as "circle_point_not_open" in "Topology"

/-- With the definition as printed, *every* subset of $A \times B$ is open.

```
printed_product {A B : Type} (OA : Set (Set A)) (OB : Set (Set B)) (hA : IsTopology OA) (hB : IsTopology OB) :
  printedProductTop OA OB = univ
``` -/
TheoremDoc printed_product as "printed_product" in "Topology"

/-- The product topology is a topology.

```
product_isTopology {A B : Type} (OA : Set (Set A)) (OB : Set (Set B)) (hA : IsTopology OA) (hB : IsTopology OB) :
  IsTopology (productTop OA OB)
``` -/
TheoremDoc product_isTopology as "product_isTopology" in "Topology"

/-- $\mathcal O_{\mathrm{std}} \subseteq \mathcal O_{\mathbb R \times \dots \times \mathbb R}$.

```
box_in_ball (d : ℕ) : Ostd (Rd d) ⊆ productRd d
``` -/
TheoremDoc box_in_ball as "box_in_ball" in "Topology"

/-- $\mathcal O_{\mathbb R \times \dots \times \mathbb R} = \mathcal O_{\mathrm{std}}$.

```
product_eq_std (d : ℕ) : productRd d = Ostd (Rd d)
``` -/
TheoremDoc product_eq_std as "product_eq_std" in "Topology"


/-! ### Convergence -/

/-- In the chaotic topology, every sequence converges to every point.

```
chaotic_converges {M : Type} (q : ℕ → M) (a : M) : ConvergesTo {∅, univ} q a
``` -/
TheoremDoc chaotic_converges as "chaotic_converges" in "Topology"

/-- In the discrete topology, a sequence converges to $a$ exactly if it is definitely constant with value $a$.

```
discrete_converges {M : Type} (q : ℕ → M) (a : M) : ConvergesTo univ q a ↔ ∃ N, ∀ n > N, q n = a
``` -/
TheoremDoc discrete_converges as "discrete_converges" in "Topology"

/-- $q$ converges to $a$ in $\mathcal O_{\mathrm{std}}$ $\Leftrightarrow$ $\forall \varepsilon > 0 : \exists N : \forall n > N : \|q(n) - a\| < \varepsilon$.

```
epsilon_N {X : Type} [MetricSpace X] (q : ℕ → X) (a : X) :
  ConvergesTo (Ostd X) q a ↔ ∀ ε > 0, ∃ N, ∀ n > N, dist (q n) a < ε
``` -/
TheoremDoc epsilon_N as "epsilon_N" in "Topology"

/-- $q(n) = 1 - \frac{1}{n+1}$ converges to $1$ in $(\mathbb R, \mathcal O_{\mathrm{std}})$.

```
one_minus : ConvergesTo (Ostd ℝ) (fun n => 1 - 1 / (↑n + 1)) 1
``` -/
TheoremDoc one_minus as "one_minus" in "Topology"

/-- $q(n) = 1 - \frac{1}{n+1}$ converges to no point of $(\mathbb R, \mathcal P(\mathbb R))$.

```
not_discrete : ¬∃ a, ConvergesTo univ (fun n => 1 - 1 / (↑n + 1)) a
``` -/
TheoremDoc not_discrete as "not_discrete" in "Topology"


/-! ### Continuity -/

/-- Every map from a discrete space is continuous, and so is every map to a chaotic space.

```
for_free {M N : Type} (OM : Set (Set M)) (ON : Set (Set N)) (hM : IsTopology OM) (φ : M → N) :
  IsCont univ ON φ ∧ IsCont OM {∅, univ} φ
``` -/
TheoremDoc for_free as "for_free" in "Topology"

/-- $\mathrm{preim}_\varphi(S) \in \mathcal O_M$ for all six $S \in \mathcal O_N$.

```
six_preimages (S : Finset (Fin 3)) :
  S ∈ {∅, {1}, {2}, {0, 2}, {1, 2}, {0, 1, 2}} → {m | ![1, 0, 1] m ∈ S} ∈ {∅, {1}, {0, 2}, {0, 1, 2}}
``` -/
TheoremDoc six_preimages as "six_preimages" in "Topology"

/-- If $\varphi$ and $\psi$ are continuous, so is $\psi \circ \varphi$.

```
cont_comp {M N P : Type} {OM : Set (Set M)} {ON : Set (Set N)} {OP : Set (Set P)} (φ : M → N) (ψ : N → P)
  (hφ : IsCont OM ON φ) (hψ : IsCont ON OP ψ) : IsCont OM OP (ψ ∘ φ)
``` -/
TheoremDoc cont_comp as "cont_comp" in "Topology"

/-- If $\varphi$ is continuous for the standard topologies, then $\forall a : \forall \varepsilon > 0 : \exists \delta > 0 : \forall x : \|x - a\| < \delta \Rightarrow \|\varphi(x) - \varphi(a)\| < \varepsilon$.

```
to_epsilon_delta {X Y : Type} [MetricSpace X] [MetricSpace Y] (φ : X → Y)
  (h : IsCont (Ostd X) (Ostd Y) φ) (a : X) (ε : ℝ) :
  ε > 0 → ∃ δ > 0, ∀ (x : X), dist x a < δ → dist (φ x) (φ a) < ε
``` -/
TheoremDoc to_epsilon_delta as "to_epsilon_delta" in "Topology"

/-- If $\varphi$ satisfies the $\varepsilon$-$\delta$ condition, it is continuous for the standard topologies.

```
from_epsilon_delta {X Y : Type} [MetricSpace X] [MetricSpace Y] (φ : X → Y)
  (h : ∀ (a : X), ∀ ε > 0, ∃ δ > 0, ∀ (x : X), dist x a < δ → dist (φ x) (φ a) < ε) :
  IsCont (Ostd X) (Ostd Y) φ
``` -/
TheoremDoc from_epsilon_delta as "from_epsilon_delta" in "Topology"

/-- A homeomorphism gives a one-to-one pairing of the open sets.

```
pairing {M N : Type} {OM : Set (Set M)} {ON : Set (Set N)} (φ : M → N) (ψ : N → M) (h : ψ ∘ φ = id) (k : φ ∘ ψ = id)
  (hφ : IsCont OM ON φ) (hψ : IsCont ON OM ψ) :
  (∀ U ∈ OM, ψ ⁻¹' U ∈ ON ∧ φ ⁻¹' ψ ⁻¹' U = U) ∧ ∀ S ∈ ON, φ ⁻¹' S ∈ OM ∧ ψ ⁻¹' φ ⁻¹' S = S
``` -/
TheoremDoc pairing as "pairing" in "Topology"

/-- $\mathrm{id}$ is not continuous from the chaotic topology to $\{\emptyset, \{1\}, M\}$, but its inverse is continuous.

```
sheet_identity :
  ¬IsCont {∅, univ} {∅, {0}, univ} id ∧ IsCont {∅, {0}, univ} {∅, univ} id
``` -/
TheoremDoc sheet_identity as "sheet_identity" in "Topology"

/-- A function with a jump is not continuous for the standard topologies.

```
sheet_jump (f : ℝ → ℝ) (h1 : f 1 = 2) (h2 : ∀ x < 1, f x < 1) : ¬IsCont (Ostd ℝ) (Ostd ℝ) f
``` -/
TheoremDoc sheet_jump as "sheet_jump" in "Topology"


/-! ### TangentSpace -/

/-- If $D_1, D_2$ are derivations, so is $[D_1, D_2] = D_1 \circ D_2 - D_2 \circ D_1$.

```
commutator_isDerivation (D₁ D₂ : A →ₗ[K] A) (h₁ : IsDerivation D₁) (h₂ : IsDerivation D₂) :
  IsDerivation (D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁)
``` -/
TheoremDoc commutator_isDerivation as "commutator_isDerivation" in "Calculus"

/-- $X_{\sigma,p} = X_{\gamma,p} \oplus X_{\delta,p}$ on every differentiable $f$.

```
velocity_add (p : E) (γ δ : ℝ → E) (hγ0 : γ 0 = p) (hδ0 : δ 0 = p) (hγ : DifferentiableAt ℝ γ 0)
  (hδ : DifferentiableAt ℝ δ 0) (f : E → ℝ) (hf : DifferentiableAt ℝ f p) :
  velocity (fun t => γ t + δ t - p) f = velocity γ f + velocity δ f
``` -/
TheoremDoc velocity_add as "velocity_add" in "Calculus"

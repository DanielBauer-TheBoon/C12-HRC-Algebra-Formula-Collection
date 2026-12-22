import Block5_0.CausalFoundation

namespace Block5_3

/-- Reachability by a finite directed path. -/
inductive Reachable {V : Type} (edge : V → V → Prop) : V → V → Prop where
  | refl (v : V) : Reachable edge v v
  | step {u v w : V} : edge u v → Reachable edge v w → Reachable edge u w

/-- A nonempty directed path. -/
inductive PositivePath {V : Type} (edge : V → V → Prop) : V → V → Prop where
  | edge {u v} : edge u v → PositivePath edge u v
  | cons {u v w} : edge u v → PositivePath edge v w → PositivePath edge u w

/-- Finite DAG over a general finite vertex set. Acyclicity excludes every
    nonempty path from a vertex back to itself. -/
structure FiniteDAG (n : Nat) where
  edge : Fin n → Fin n → Prop
  acyclic : ∀ v, ¬ PositivePath edge v v

/-- Event poset: precedence is a partial order on event identities and labels
    are assigned independently to event occurrences. -/
structure EventPoset (n alphabetSize : Nat) where
  label : Fin n → Fin alphabetSize
  precedes : Fin n → Fin n → Prop
  refl : ∀ v, precedes v v
  trans : ∀ ⦃u v w⦄, precedes u v → precedes v w → precedes u w
  antisymm : ∀ ⦃u v⦄, precedes u v → precedes v u → u = v

/-- A label-preserving order isomorphism. -/
structure PosetIso {n m alphabetSize : Nat}
    (P : EventPoset n alphabetSize) (Q : EventPoset m alphabetSize) where
  forward : Fin n → Fin m
  inverse : Fin m → Fin n
  left_inverse : ∀ v, inverse (forward v) = v
  right_inverse : ∀ w, forward (inverse w) = w
  labels_match : ∀ v, P.label v = Q.label (forward v)
  order_forward : ∀ ⦃u v⦄, P.precedes u v → Q.precedes (forward u) (forward v)
  order_reflect : ∀ ⦃u v⦄, Q.precedes (forward u) (forward v) → P.precedes u v

/-- A complete finite ordering of the event carrier respecting precedence. -/
def Linearization {n alphabetSize : Nat}
    (P : EventPoset n alphabetSize) (events : List (Fin n)) : Prop :=
  events.Nodup ∧ (∀ v, v ∈ events) ∧
    ∀ u v, P.precedes u v → u ≠ v →
      ∃ i j : Nat, i < j ∧ List.get? events i = some u ∧ List.get? events j = some v

/-- Adjacency-independent swaps preserve word length. -/
def adjacentIndependentSwap {A : Type} (independent : A → A → Prop)
    (left right : List A) : Prop :=
  ∃ pre suf a b,
    left = pre ++ a :: b :: suf ∧
    right = pre ++ b :: a :: suf ∧ independent a b

theorem adjacentIndependentSwap_length {A : Type} {independent : A → A → Prop}
    {left right : List A} (h : adjacentIndependentSwap independent left right) :
    left.length = right.length := by
  rcases h with ⟨pre, suf, a, b, hl, hr, _⟩
  rw [hl, hr]
  simp

end Block5_3

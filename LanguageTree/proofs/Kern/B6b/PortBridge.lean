import B6b.DIC
import Block6_1.PuncturedObserverFluxAdapter
import block_3_6.FiberForms

/-! Exact 24-port readout on the retained, punctured 5×5×5 carrier.
The input keeps the original B6a data. A successful fiber is only a readout. -/
namespace B6b.PortBridge

open Block6_1 Block4_1 GeometryGrammarV01
abbrev Port24 := Fin 12 × Fin 2

def OnSupport (c : IntegerChain B625Edge) : Prop :=
  ∀ t ∈ c.terms, b625PuncturedEdgeSupport t.2 = true

/-- Two concrete sources in the released modules. Raw integer terms retain
their multiplicity, original orientation and order. -/
inductive B6State where
  | integerChain (raw : IntegerChain B625Edge) (admitted : OnSupport (b625NormalizeEdgeChain raw))
  | observer (state : ObserverState13) (pointAt : B625Vertex → ObserverPoint3)

def B6State.cochain : B6State → QFracCochainOn B625Edge
  | .integerChain raw _ => ⟨⟨1, by decide⟩, chainCoefficient (b625NormalizeEdgeChain raw)⟩
  | .observer state pointAt => b625PuncturedObserverFlux state pointAt

/-- Check the complete normalized support before admitting an external raw chain. -/
def checkIntegerChain (raw : IntegerChain B625Edge) : Option B6State :=
  let normalized := b625NormalizeEdgeChain raw
  if h : normalized.terms.all (fun t => b625PuncturedEdgeSupport t.2) = true then
    some (.integerChain raw (List.all_eq_true.mp h))
  else none

def frozenC1State : B6State := .integerChain (boundary2 b625PuncturedC2) (by
  intro t ht
  change b625PuncturedC1.terms.any _ = true
  exact List.any_eq_true.mpr ⟨t, ht, by simp⟩)

theorem integer_embedding (raw : IntegerChain B625Edge) (h) (e : B625Edge) :
    (B6State.integerChain raw h).cochain.denominator.val = 1 ∧
    (B6State.integerChain raw h).cochain.numerator e = chainCoefficient (b625NormalizeEdgeChain raw) e :=
  ⟨rfl, rfl⟩

private theorem fold_off (ts : List (Int × B625Edge)) (e : B625Edge)
    (h : ∀ t ∈ ts, t.2 ≠ e) (a : Int) :
    ts.foldl (fun acc t => if t.2 = e then acc + t.1 else acc) a = a := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons, if_neg (h t (by simp))]
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) a

theorem cochain_off_support (state : B6State) (e : B625Edge)
    (outside : b625PuncturedEdgeSupport e = false) : state.cochain.numerator e = 0 := by
  cases state with
  | observer s points => exact b625PuncturedObserverFlux_vanishes_off_support s points e outside
  | integerChain raw supported =>
    apply fold_off
    intro t ht he
    have inside := supported t ht
    rw [he, outside] at inside
    cases inside

def AdmittedEdge (e : B625Edge) : Prop :=
  b625PuncturedEdgeSupport e = true ∧ b625VertexCode e.1 < b625VertexCode e.2 ∧
  e.1 ≠ b625Core ∧ e.2 ≠ b625Core

instance (e : B625Edge) : Decidable (AdmittedEdge e) := by unfold AdmittedEdge; infer_instance

structure Selector where
  edge : Fin 12 → B625Edge
  admitted : ∀ i, AdmittedEdge (edge i)
  injective : ∀ i j, edge i = edge j → i = j

inductive SelectorError where | inadmissibleSelectedEdge | selectorCollision deriving Repr, DecidableEq

def checkSelector (edges : Fin 12 → B625Edge) : Except SelectorError Selector :=
  if ha : ∀ i, AdmittedEdge (edges i) then
    if hi : ∀ i j, edges i = edges j → i = j then .ok ⟨edges, ha, hi⟩
    else .error .selectorCollision
  else .error .inadmissibleSelectedEdge

def reverseEdge (e : B625Edge) : B625Edge := (e.2, e.1)

def directedEdge (sel : Selector) (p : Port24) : B625Edge :=
  if p.2 = 0 then sel.edge p.1 else reverseEdge (sel.edge p.1)

theorem opposite_edge (sel : Selector) (i : Fin 12) :
    directedEdge sel (i,1) = reverseEdge (directedEdge sel (i,0)) := rfl

private theorem no_reverse (sel : Selector) (i j : Fin 12) :
    sel.edge i ≠ reverseEdge (sel.edge j) := by
  intro h
  have hi := (sel.admitted i).2.1
  have hj := (sel.admitted j).2.1
  rw [h] at hi
  exact (Nat.lt_asymm hj hi)

theorem directed_injective (sel : Selector) (p q : Port24)
    (he : directedEdge sel p = directedEdge sel q) : p = q := by
  rcases p with ⟨i,o⟩
  rcases q with ⟨j,u⟩
  have two : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
  rcases two o with rfl | rfl <;> rcases two u with rfl | rfl
  · exact Prod.ext (sel.injective _ _ he) rfl
  · exact False.elim (no_reverse sel i j he)
  · exact False.elim (no_reverse sel j i he.symm)
  · have hh := congrArg reverseEdge he
    exact Prod.ext (sel.injective _ _ hh) rfl

structure Run where
  state : B6State
  selector : Selector
  scale : DIC.Positive

def Run.sourceValue (r : Run) (i : Fin 12) : DIC.RawFraction :=
  let c := r.state.cochain
  ⟨c.numerator (r.selector.edge i), ⟨c.denominator.val, c.denominator.property⟩⟩

def Run.product (r : Run) (i : Fin 12) : Int := (r.scale.val : Int) * (r.sourceValue i).numerator
def Run.divisor (r : Run) : Int := r.state.cochain.denominator.val

def IntegralAt (r : Run) (i : Fin 12) : Prop := r.divisor ∣ r.product i
instance (r : Run) (i : Fin 12) : Decidable (IntegralAt r i) := by unfold IntegralAt; infer_instance

/-- Quotient here is diagnostic even on rejection. Only an accepted run owns a fiber. -/
structure Division where
  edge : B625Edge
  numerator : Int
  denominator : Nat
  scale : Nat
  quotient : Int
  remainder : Int
  deriving Repr

def division (r : Run) (i : Fin 12) : Division :=
  ⟨r.selector.edge i, (r.sourceValue i).numerator, r.state.cochain.denominator.val,
   r.scale.val, r.product i / r.divisor, r.product i % r.divisor⟩

theorem division_certificate (r : Run) (i : Fin 12) :
    r.product i = r.divisor * (division r i).quotient + (division r i).remainder ∧
    0 ≤ (division r i).remainder ∧ (division r i).remainder < r.divisor := by
  have pos : 0 < r.divisor := Int.ofNat_pos.mpr r.state.cochain.denominator.property
  exact ⟨(Int.ediv_add_emod _ _).symm, Int.emod_nonneg _ (Int.ne_of_gt pos), Int.emod_lt_of_pos _ pos⟩

private inductive Scan {n : Nat} (p : Fin n → Prop) where
  | all (ok : ∀ i, p i)
  | first (i : Fin n) (bad : ¬ p i) (earlier : ∀ j, j.val < i.val → p j)

private def scan : (n : Nat) → (p : Fin n → Prop) → ((i : Fin n) → Decidable (p i)) → Scan p
  | 0, _, _ => .all (fun i => Fin.elim0 i)
  | n+1, p, dec =>
    letI := dec 0
    if h : p 0 then
      match scan n (fun i => p i.succ) (fun i => dec i.succ) with
      | .all ok => .all (Fin.cases h ok)
      | .first i bad before =>
        .first i.succ bad (Fin.cases (fun _ => h) (fun j hj => before j (Nat.lt_of_succ_lt_succ hj)))
    else .first 0 h (fun j hj => False.elim (Nat.not_lt_zero j.val hj))

/-- The arithmetic operands and Euclidean remainder travel with a rejection.
The equality ties every diagnostic field to the real selected edge. -/
structure NonIntegralPort (r : Run) where
  index : Fin 12
  row : Division
  sourceBound : row = division r index
  failed : ¬ IntegralAt r index
  earlier : ∀ j, j.val < index.val → IntegralAt r j

inductive Result (r : Run) where
  | accept (fiber : Block3_6.Fiber24)
      (exactScaled : ∀ i, r.divisor * fiber (i,0) = r.product i)
      (opposite : ∀ i, fiber (i,1) = -fiber (i,0))
  | nonIntegralPort (failure : NonIntegralPort r)

def project (r : Run) : Result r :=
  match scan 12 (IntegralAt r) (fun _ => inferInstance) with
  | .first i bad earlier => .nonIntegralPort ⟨i, division r i, rfl, bad, earlier⟩
  | .all ok =>
    .accept (fun (i,o) => let k := r.product i / r.divisor; if o = 0 then k else -k)
      (fun i => Int.mul_ediv_cancel_of_emod_eq_zero (Int.emod_eq_zero_of_dvd (ok i))) (fun _ => rfl)

def Result.accepted {r : Run} : Result r → Bool
  | .accept .. => true
  | .nonIntegralPort .. => false

theorem accepts_iff (r : Run) : (project r).accepted = true ↔ ∀ i, IntegralAt r i := by
  cases project r with
  | accept f exactScaled _ => exact ⟨fun _ i => ⟨f (i,0), (exactScaled i).symm⟩, fun _ => rfl⟩
  | nonIntegralPort failure =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (failure.failed (h failure.index))

theorem dic_agreement (r : Run) (i : Fin 12) :
    DIC.scaledCoefficient r.scale (r.sourceValue i) =
      (if IntegralAt r i then some (division r i).quotient else none) := by
  unfold DIC.scaledCoefficient
  change (if r.product i % r.divisor = 0 then some (r.product i / r.divisor) else none) = _
  by_cases h : IntegralAt r i
  · simp [h, (Int.dvd_iff_emod_eq_zero _ _).mp h, division]
  · have hr : r.product i % r.divisor ≠ 0 := fun hz => h ((Int.dvd_iff_emod_eq_zero _ _).mpr hz)
    simp [h, hr]

theorem rejection_remainder (r : Run) (i : Fin 12) (h : ¬ IntegralAt r i) :
    (division r i).remainder ≠ 0 := fun hz => h ((Int.dvd_iff_emod_eq_zero _ _).mpr hz)

theorem pair_balance (f : Block3_6.Fiber24) (opposite : ∀ i : Fin 12, f (i,1) = -f (i,0)) (i : Fin 12) :
    f (i,0) + f (i,1) = 0 := by rw [opposite]; exact Int.add_right_neg _

/-- For any accepted readout each positive port agrees with the Step-3 arithmetic. -/
theorem accepted_matches_dic (r : Run) (fiber : Block3_6.Fiber24)
    (exactScaled : ∀ i, r.divisor * fiber (i,0) = r.product i) (i : Fin 12) :
    DIC.scaledCoefficient r.scale (r.sourceValue i) = some (fiber (i,0)) := by
  have hd : IntegralAt r i := ⟨fiber (i,0), (exactScaled i).symm⟩
  rw [dic_agreement, if_pos hd]
  apply congrArg some
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.ofNat_pos.mpr r.state.cochain.denominator.property))
  exact (Int.mul_ediv_cancel_of_emod_eq_zero (Int.emod_eq_zero_of_dvd hd)).trans (exactScaled i).symm

theorem denominator_scale_accepts (state : B6State) (sel : Selector) :
    (project ⟨state, sel, ⟨state.cochain.denominator.val, state.cochain.denominator.property⟩⟩).accepted = true := by
  apply (accepts_iff _).mpr
  intro i
  exact ⟨_, rfl⟩

end B6b.PortBridge

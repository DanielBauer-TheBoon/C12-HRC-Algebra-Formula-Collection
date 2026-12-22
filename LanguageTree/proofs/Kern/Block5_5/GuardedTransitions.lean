import Block5_1.SymbolicFieldDynamics
import Block5_2.ExactSymbolicValues
import Block5_3.EventPoset

namespace Block5_5

abbrev State (n : Nat) := Fin n → Block5_1.QFrac

/-- Finite rational-expression language over exact QFrac constants. Division is
    absent; each operation is exact on positive-denominator QFrac pairs. -/
inductive RationalExpr (n : Nat) where
  | const (value : Block5_1.QFrac)
  | variable (index : Fin n)
  | add (left right : RationalExpr n)
  | sub (left right : RationalExpr n)
  | mul (left right : RationalExpr n)

/-- Evaluate an expression exactly in the declared QFrac carrier. -/
def evalExpr {n : Nat} (state : State n) : RationalExpr n → Block5_1.QFrac
  | .const value => value
  | .variable index => state index
  | .add left right => Block5_1.qfracAdd (evalExpr state left) (evalExpr state right)
  | .sub left right => Block5_1.qfracSub (evalExpr state left) (evalExpr state right)
  | .mul left right => Block4_1.qfracMul (evalExpr state left) (evalExpr state right)

abbrev RationalVectorMap (n : Nat) := Fin n → RationalExpr n

def evalVector {n : Nat} (map : RationalVectorMap n) (state : State n) : State n :=
  fun i => evalExpr state (map i)

inductive ThresholdCase where
  | below | equal | above
  deriving DecidableEq, Repr

/-- Compare exact rational values after the explicit B4.1 canonical-value map. -/
def classify (x threshold : Block5_1.QFrac) : ThresholdCase :=
  let xv := Block5_1.qfracCanonicalValue x
  let tv := Block5_1.qfracCanonicalValue threshold
  if xv < tv then .below else if xv = tv then .equal else .above

inductive BranchLabel where
  | belowThreshold | atThreshold | aboveThreshold | saturated
  deriving DecidableEq, Repr

inductive FailureCode where
  | invalidInput | missingBoundary | failedGuard
  | fuelExhausted
  deriving DecidableEq, Repr

inductive StepOutcome (n : Nat) where
  | advance (branch : BranchLabel) (next : State n)
  | saturated (next : State n)
  | arrested (state : State n)
  | failed (reason : FailureCode)

/-- Deterministic total rule with a fixed precedence: failure, arrest,
    saturation, then the strict/equality threshold branches. -/
structure GuardedTransition (n : Nat) where
  coordinate : Fin n
  threshold : Block5_1.QFrac
  below : RationalVectorMap n
  equal : RationalVectorMap n
  above : RationalVectorMap n
  failure : State n → Option FailureCode
  arrested : State n → Bool
  saturated : State n → Bool
  saturationResult : RationalVectorMap n

def step {n : Nat} (T : GuardedTransition n) (state : State n) : StepOutcome n :=
  match T.failure state with
  | some reason => .failed reason
  | none =>
    if T.arrested state then .arrested state
    else if T.saturated state then .saturated (evalVector T.saturationResult state)
    else
      match classify (state T.coordinate) T.threshold with
      | .below => .advance .belowThreshold (evalVector T.below state)
      | .equal => .advance .atThreshold (evalVector T.equal state)
      | .above => .advance .aboveThreshold (evalVector T.above state)

theorem step_deterministic {n : Nat} (T : GuardedTransition n)
    (state : State n) {left right : StepOutcome n}
    (hleft : step T state = left) (hright : step T state = right) : left = right :=
  hleft.symm.trans hright

/-- Fuel-bounded execution makes partial/unfinished runs explicit. -/
def execute {n : Nat} (T : GuardedTransition n) : Nat → State n → StepOutcome n
  | 0, _ => .failed .fuelExhausted
  | fuel + 1, state =>
    match step T state with
    | .advance _ next => execute T fuel next
    | terminal => terminal

theorem execute_deterministic {n : Nat} (T : GuardedTransition n)
    (fuel : Nat) (state : State n) {left right : StepOutcome n}
    (hleft : execute T fuel state = left) (hright : execute T fuel state = right) :
    left = right := hleft.symm.trans hright

/-- A ranking certificate proves that every continuing transition strictly
    decreases a natural-number measure. -/
structure TerminationCertificate {n : Nat} (T : GuardedTransition n) where
  rank : State n → Nat
  decreases : ∀ state branch next,
    step T state = .advance branch next → rank next < rank state

/-- The state-dependent run uses rank(state)+1 fuel, rather than a caller
    chosen fuel bound. -/
def rankedRun {n : Nat} (T : GuardedTransition n)
    (certificate : TerminationCertificate T) (state : State n) : StepOutcome n :=
  execute T (certificate.rank state + 1) state

theorem execute_rank_bound_no_continue {n : Nat} (T : GuardedTransition n)
    (certificate : TerminationCertificate T) :
    ∀ fuel state, certificate.rank state < fuel →
      ∀ branch next, execute T fuel state ≠ .advance branch next := by
  intro fuel
  induction fuel with
  | zero =>
      intro state h branch next
      omega
  | succ fuel ih =>
      intro state h branch next
      cases hstep : step T state with
      | advance current nextState =>
          have hdec := certificate.decreases state current nextState hstep
          have hnext : certificate.rank nextState < fuel := by omega
          have hrec := ih nextState hnext branch next
          simpa [execute, hstep] using hrec
      | saturated value => simp [execute, hstep]
      | arrested value => simp [execute, hstep]
      | failed reason => simp [execute, hstep]

theorem rankedRun_terminates {n : Nat} (T : GuardedTransition n)
    (certificate : TerminationCertificate T) (state : State n)
    (branch : BranchLabel) (next : State n) :
    rankedRun T certificate state ≠ .advance branch next := by
  unfold rankedRun
  apply execute_rank_bound_no_continue T certificate
  omega

end Block5_5

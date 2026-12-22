import block_4_1.DiscreteVectorCalculus
import Block5_5.GuardedTransitions

/-!
B6.1 contract, attached to the frozen B4.1 and B5.5 interfaces. It contains no
new axioms or sorries. Arbitrary-vertex pointwise flux and curl claims remain
fields of a contract structure; concrete N=3 examples are now proof terms,
pending compiler elaboration. The generic `Div (Rot _) = 0` and global
`GradStar` cancellation theorems are reused directly from B4.1.

B5.5 returns `.arrested state` before saturation and threshold classification.
The B6 amount resolver is an explicitly separate post-arrest event handler;
it does not alter or bypass B5.5's step result.
-/

namespace Block6_1

open GeometryGrammarV01

abbrev QFrac := Block5_1.QFrac
abbrev Vertex (m n p : Nat) := Block4_1.GridVertex3 m n p
abbrev Edge (m n p : Nat) := Block4_1.EdgeSimplex3 m n p
abbrev Triangle (m n p : Nat) := Block4_1.TriangleSimplex3 m n p
abbrev Tetrahedron (m n p : Nat) := Block4_1.TetraSimplex3 m n p
abbrev EdgeCochain (m n p : Nat) :=
  Block4_1.QFracCochainOn (Edge m n p)

/-- Deterministic sparse lift: source→arrest, arrest→turn, turn→arrest. -/
def liftShellRuptureToC1 {m n p : Nat}
    (q : QFrac) (source arrest turn : Vertex m n p) : EdgeCochain m n p :=
  ⟨q.denominator, fun e =>
    if e = (source, arrest) ∨ e = (arrest, turn) ∨ e = (turn, arrest)
    then q.numerator else 0⟩

/-- The selected arrest-zone divergence value, in B4's exact QFrac encoding. -/
def arrestFluxAt {m n p : Nat}
    (q : QFrac) (source arrest turn : Vertex m n p) : QFrac :=
  Block4_1.qfracCochainValue
    (Block4_1.GradStar (liftShellRuptureToC1 q source arrest turn)) arrest

/-- The B4 curl witness on the ordered triangle (source, arrest, turn). -/
def ruptureCurlAt {m n p : Nat}
    (q : QFrac) (source arrest turn : Vertex m n p) : QFrac :=
  Block4_1.qfracCochainValue
    (Block4_1.Rot (liftShellRuptureToC1 q source arrest turn))
    (source, arrest, turn)

/-- Contract obligation: the singleton arrest-zone flux equals scalar transfer q. -/
def ArrestFluxGoal {m n p : Nat}
    (q : QFrac) (source arrest turn : Vertex m n p) : Prop :=
  Block5_1.qfracValueEq (arrestFluxAt q source arrest turn) q

/-- Contract obligation: this selected circulation is exactly 2q on its witness. -/
def RuptureCurlValueGoal {m n p : Nat}
    (q : QFrac) (source arrest turn : Vertex m n p) : Prop :=
  Block5_1.qfracValueEq (ruptureCurlAt q source arrest turn)
    ⟨2 * q.numerator, q.denominator⟩

/-- Honest bundle of proof obligations for an admissible positive transfer. -/
structure LiftShellRuptureContract {m n p : Nat}
    (q : QFrac) (source arrest turn : Vertex m n p) where
  source_ne_arrest : source ≠ arrest
  source_ne_turn : source ≠ turn
  arrest_ne_turn : arrest ≠ turn
  transfer_positive : 0 < q.numerator
  arrest_flux_matches_q : ArrestFluxGoal q source arrest turn
  curl_value_is_two_q : RuptureCurlValueGoal q source arrest turn
  curl_nontrivial : (ruptureCurlAt q source arrest turn).numerator ≠ 0

/-- B4.1 already proves the exact source-free identity for every lifted cochain. -/
theorem liftDivRotZero {m n p : Nat}
    (q : QFrac) (source arrest turn : Vertex m n p)
    (tetra : Tetrahedron m n p) :
    Block4_1.qfracCochainValue
        (Block4_1.Div (Block4_1.Rot
          (liftShellRuptureToC1 q source arrest turn))) tetra =
      Block4_1.qfracCochainValue
        (Block4_1.zeroQFracCochain q.denominator) tetra := by
  exact Block4_1.Div_Rot_zero
    (liftShellRuptureToC1 q source arrest turn) tetra

/-- Global signed flux cancels on B4's complete ordered-pair carrier.
    This is the frozen B4 theorem, exposed here at the B6 interface. -/
theorem liftGradStarTotalZero {m n p : Nat}
    (q : QFrac) (source arrest turn : Vertex m n p) :
    Block4_1.sumVertexInt
      (fun v => (Block4_1.GradStar
        (liftShellRuptureToC1 q source arrest turn)).numerator v) = 0 := by
  exact Block4_1.GradStar_total_zero
    (liftShellRuptureToC1 q source arrest turn)

/-- Exact q=max(0,S-θ), emitted only after the base B5.5 step has arrested. -/
def postArrestTransferAmount {n : Nat}
    (outcome : Block5_5.StepOutcome n) (shell threshold : QFrac) : Option QFrac :=
  match outcome with
  | .arrested _ =>
    match Block5_5.classify shell threshold with
    | .below => some Block5_1.qfracZero
    | .equal => some Block5_1.qfracZero
    | .above => some (Block5_1.qfracSub shell threshold)
  | _ => none

/-- The B6 transfer resolver emits no amount on an ordinary B5.5 advance. -/
theorem postArrestTransfer_none_on_advance {n : Nat}
    (branch : Block5_5.BranchLabel) (next : Block5_5.State n)
    (shell threshold : QFrac) :
    postArrestTransferAmount (.advance branch next) shell threshold = none := by
  rfl

/-- Concrete N=3 proof of arrest-zone flux for the sparse C1 lift. -/
def b6N3Q : QFrac := ⟨4, ⟨1, by decide⟩⟩

def b6N3Source : Vertex 2 2 2 :=
  (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)

def b6N3Arrest : Vertex 2 2 2 :=
  (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩)

def b6N3Turn : Vertex 2 2 2 :=
  (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩)

theorem b6N3ArrestFluxIsFour :
    ArrestFluxGoal b6N3Q b6N3Source b6N3Arrest b6N3Turn := by
  dsimp [ArrestFluxGoal, Block5_1.qfracValueEq, Block4_1.qfracCrossEq,
    arrestFluxAt, liftShellRuptureToC1, Block4_1.qfracCochainValue,
    Block4_1.GradStar]
  decide

theorem b6N3CurlIsEight :
    (ruptureCurlAt b6N3Q b6N3Source b6N3Arrest b6N3Turn).numerator = 8 := by
  decide

theorem b6N3CurlNontrivial :
    (ruptureCurlAt b6N3Q b6N3Source b6N3Arrest b6N3Turn).numerator ≠ 0 := by
  decide

/-- Failure keeps its B5.5 priority over arrest, saturation, and threshold. -/
theorem b5FailurePrecedesOtherGuards {n : Nat}
    (T : Block5_5.GuardedTransition n) (state : Block5_5.State n)
    (reason : Block5_5.FailureCode)
    (hfail : T.failure state = some reason) :
    Block5_5.step T state = .failed reason := by
  simp [Block5_5.step, hfail]

/-- Arrest keeps its B5.5 priority over saturation and threshold. -/
theorem b5ArrestPrecedesSaturationAndThreshold {n : Nat}
    (T : Block5_5.GuardedTransition n) (state : Block5_5.State n)
    (hfail : T.failure state = none) (harrest : T.arrested state = true) :
    Block5_5.step T state = .arrested state := by
  simp [Block5_5.step, hfail, harrest]

/-- Saturation keeps its B5.5 priority over strict/equality threshold branches. -/
theorem b5SaturationPrecedesThreshold {n : Nat}
    (T : Block5_5.GuardedTransition n) (state : Block5_5.State n)
    (hfail : T.failure state = none) (hnotArrested : T.arrested state = false)
    (hsaturated : T.saturated state = true) :
    Block5_5.step T state =
      .saturated (Block5_5.evalVector T.saturationResult state) := by
  simp [Block5_5.step, hfail, hnotArrested, hsaturated]

/-- Ledger values share one declared formal dimension; R stays scalar and typed. -/
structure LedgerSlice (baseCount : Nat) where
  dimension : Block5_1.FormalDimension baseCount
  shell : QFrac
  rotation : QFrac
  supportR : QFrac

private def qfracSum3 (a b c : QFrac) : QFrac :=
  Block5_1.qfracAdd (Block5_1.qfracAdd a b) c

/-- p_B6=(S'+T'+R'+O)-(S+T+R+I), kept separate from B5's pE. -/
def transitionResidual {baseCount : Nat}
    (before after : LedgerSlice baseCount) (input output : QFrac) : QFrac :=
  Block5_1.qfracSub
    (Block5_1.qfracAdd
      (qfracSum3 after.shell after.rotation after.supportR) output)
    (Block5_1.qfracAdd
      (qfracSum3 before.shell before.rotation before.supportR) input)

def LedgerBalanceGoal {baseCount : Nat}
    (before after : LedgerSlice baseCount) (input output : QFrac) : Prop :=
  Block5_1.qfracValueEq
    (transitionResidual before after input output) Block5_1.qfracZero

/-- Proposed closed transfer update; its ledger equality remains a theorem goal. -/
def pureTransferAfter {baseCount : Nat}
    (before : LedgerSlice baseCount) (transfer : Block5_1.Quantity baseCount)
    (_sameDimension : transfer.dimension = before.dimension) :
    LedgerSlice baseCount :=
  { before with
    shell := Block5_1.qfracSub before.shell transfer.value
    rotation := Block5_1.qfracAdd before.rotation transfer.value }

def PureTransferBalanceGoal {baseCount : Nat}
    (before : LedgerSlice baseCount) (transfer : Block5_1.Quantity baseCount)
    (sameDimension : transfer.dimension = before.dimension) : Prop :=
  LedgerBalanceGoal before
    (pureTransferAfter before transfer sameDimension)
    Block5_1.qfracZero Block5_1.qfracZero

/-- The proposed transfer leaves B5's support/energy residual R untouched. -/
theorem pureTransfer_supportR_unchanged {baseCount : Nat}
    (before : LedgerSlice baseCount) (transfer : Block5_1.Quantity baseCount)
    (sameDimension : transfer.dimension = before.dimension) :
    (pureTransferAfter before transfer sameDimension).supportR = before.supportR := by
  rfl

def b6DemoDimension : Block5_1.FormalDimension 0 := fun i => Fin.elim0 i

def b6DemoBefore : LedgerSlice 0 :=
  { dimension := b6DemoDimension
    shell := ⟨14, ⟨1, by decide⟩⟩
    rotation := ⟨3, ⟨2, by decide⟩⟩
    supportR := ⟨2, ⟨3, by decide⟩⟩ }

def b6DemoTransfer : Block5_1.Quantity 0 :=
  { dimension := b6DemoDimension
    value := ⟨4, ⟨1, by decide⟩⟩ }

/-- Exact closed-ledger residual for the declared S=14, T=3/2, R=2/3 fixture. -/
theorem b6DemoPureTransferBalance :
    PureTransferBalanceGoal b6DemoBefore b6DemoTransfer rfl := by
  dsimp [PureTransferBalanceGoal, LedgerBalanceGoal, transitionResidual,
    qfracSum3, pureTransferAfter, Block5_1.qfracValueEq,
    Block4_1.qfracCrossEq, Block5_1.qfracSub, Block5_1.qfracAdd,
    Block5_1.qfracZero]
  decide

end Block6_1

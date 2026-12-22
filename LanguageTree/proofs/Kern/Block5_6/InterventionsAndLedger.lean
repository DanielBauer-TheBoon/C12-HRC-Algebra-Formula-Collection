import Block5_5.GuardedTransitions

namespace Block5_6

abbrev State (n : Nat) := Block5_5.State n

/-- An intervention is an explicit state operator with an admissibility guard. -/
structure Intervention (n : Nat) where
  admissible : State n → Bool
  program : Block5_5.RationalVectorMap n
  eventType : Block5_0.EventType 3

inductive InterventionOutcome (n : Nat) where
  | accepted (after : State n)
  | rejected

/-- The `do` operator is distinct from an ordinary guarded transition. -/
def doOperator {n : Nat} (I : Intervention n) (baseline : State n) :
    InterventionOutcome n :=
  if I.admissible baseline then .accepted (Block5_5.evalVector I.program baseline) else .rejected

inductive LedgerEvent (n typeCount idCount : Nat) where
  | ordinaryTransition (event : Block5_0.EventOccurrence typeCount idCount)
      (before after : State n) (branch : Block5_5.BranchLabel)
  | passiveObservation (event : Block5_0.EventOccurrence typeCount idCount)
      (state : State n) (reading : List Block5_1.QFrac)
  | activeIntervention (event : Block5_0.EventOccurrence typeCount idCount)
      (baseline after : State n) (accepted : Bool)

/-- Projection of the post-event state; a passive observation records its
    observed snapshot without updating it. -/
def stateAfter {n t i : Nat} : LedgerEvent n t i → State n
  | .ordinaryTransition _ _ after _ => after
  | .passiveObservation _ state _ => state
  | .activeIntervention _ _ after _ => after

def stateBefore {n t i : Nat} : LedgerEvent n t i → State n
  | .ordinaryTransition _ before _ _ => before
  | .passiveObservation _ state _ => state
  | .activeIntervention _ before _ _ => before

theorem passiveObservation_state_unchanged {n t i : Nat}
    (event : Block5_0.EventOccurrence t i) (state : State n)
    (reading : List Block5_1.QFrac) :
    stateAfter (LedgerEvent.passiveObservation event state reading) =
      stateBefore (LedgerEvent.passiveObservation event state reading) := rfl

theorem doOperator_accepted_is_admissible {n : Nat}
    (I : Intervention n) (baseline after : State n)
    (accepted : doOperator I baseline = .accepted after) :
    I.admissible baseline = true ∧ after = Block5_5.evalVector I.program baseline := by
  by_cases h : I.admissible baseline = true
  · simp [doOperator, h] at accepted
    exact ⟨h, accepted.symm⟩
  · simp [doOperator, h] at accepted

/-- List order is ledger order; append adds later events after earlier events. -/
structure ProcessLedger (n typeCount idCount : Nat) where
  events : List (LedgerEvent n typeCount idCount)

def appendEvent {n t i : Nat} (ledger : ProcessLedger n t i)
    (event : LedgerEvent n t i) : ProcessLedger n t i :=
  ⟨ledger.events ++ [event]⟩

theorem appendEvent_preserves_prefix {n t i : Nat}
    (ledger : ProcessLedger n t i) (event : LedgerEvent n t i) :
    ∃ suffix, (appendEvent ledger event).events = ledger.events ++ suffix :=
  ⟨[event], rfl⟩

/-- Sequential `do` composition evaluates the second intervention only after
    the first has been accepted. -/
def sequenceDo {n : Nat} (first second : Intervention n) (baseline : State n) :
    InterventionOutcome n :=
  match doOperator first baseline with
  | .rejected => .rejected
  | .accepted middle => doOperator second middle

def InterventionEffect {n : Nat} (baseline after : State n) : Prop :=
  baseline ≠ after

theorem sequenceDo_accepted_contract {n : Nat}
    (first second : Intervention n) (baseline after : State n)
    (accepted : sequenceDo first second baseline = .accepted after) :
    first.admissible baseline = true ∧
      second.admissible (Block5_5.evalVector first.program baseline) = true ∧
      after = Block5_5.evalVector second.program
        (Block5_5.evalVector first.program baseline) := by
  unfold sequenceDo at accepted
  cases hfirst : doOperator first baseline with
  | rejected => simp [hfirst] at accepted
  | accepted middle =>
      have hf := doOperator_accepted_is_admissible first baseline middle hfirst
      cases hsecond : doOperator second middle with
      | rejected => simp [hfirst, hsecond] at accepted
      | accepted final =>
          have hs := doOperator_accepted_is_admissible second middle final hsecond
          have hfinal : final = after := by simpa [hfirst, hsecond] using accepted
          refine ⟨hf.1, ?_, ?_⟩
          · simpa [hf.2] using hs.1
          · calc
              after = final := hfinal.symm
              _ = Block5_5.evalVector second.program middle := hs.2
              _ = Block5_5.evalVector second.program
                  (Block5_5.evalVector first.program baseline) := by rw [hf.2]

theorem rejected_intervention_has_no_state_effect {n : Nat}
    (I : Intervention n) (baseline : State n)
    (rejected : doOperator I baseline = .rejected) :
    I.admissible baseline = false := by
  cases h : I.admissible baseline with
  | false => rfl
  | true => simp [doOperator, h] at rejected

/-- An accepted intervention's effect relation is exactly its declared
    program output; the effect proposition does not assert that a change occurs. -/
theorem accepted_intervention_effect_spec {n : Nat}
    (I : Intervention n) (baseline after : State n)
    (accepted : doOperator I baseline = .accepted after) :
    after = Block5_5.evalVector I.program baseline :=
  (doOperator_accepted_is_admissible I baseline after accepted).2

end Block5_6

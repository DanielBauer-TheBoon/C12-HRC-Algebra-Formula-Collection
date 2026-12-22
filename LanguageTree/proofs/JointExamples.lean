import JointReturn
import RankEvidence
import RouteEvidence
import Quartet
import RoundTrip
import Wege

namespace JointExamples
open ReturnCore
open ReturnCore.Status
open JointReturn

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- S14 drops z, retaining the number occupied at every XY address after a
    fixed permutation. Represent each of the eight counts 0,1,2 by 00,01,11
    at its original XY address, the smallest representative of that class. -/
def zCode (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if w % 4 = 2 then 1 else w % 4) + 4 * zCode (w/4) n
def s14 (w : Nat) := zCode w 8

theorem labels : Quartet.targets.map s14 = [0x3355,0x3553,0x53C5,0x55C3] := by decide

theorem isolate (x : Nat) (hx : x < 65536) :
    Observation.profile x = Quartet.record ∧ s14 x = 0x53C5 ↔ x = 0x53C5 := by
  rw [Quartet.exactClass x hx]
  constructor
  · intro h
    obtain ⟨mem,key⟩ := h
    simp only [Quartet.targets,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact False.elim ((by decide : s14 0x33A5 ≠ 0x53C5) key)
    · exact False.elim ((by decide : s14 0x35A3 ≠ 0x53C5) key)
    · rfl
    · exact False.elim ((by decide : s14 0x55C3 ≠ 0x53C5) key)
  · rintro rfl
    decide

def rows (ps : List (Nat × Nat)) :=
  ps.bind fun p => [((p.1 ^^^ p.2),RankEvidence.key p,0), ((p.1 ^^^ p.2),RankEvidence.key p,5)]

/-- The order inside the list of certificates is immaterial here. -/
def Q : List Case := rows Quartet.certificate.join

theorem fromActualPairs : rows (Quartet.targets.map Quartet.pairs).join = Q := by
  rw [Quartet.computed]
  rfl

theorem twoRoutesPerHistory : Q.length = 96 ∧ Q.Nodup := by decide
theorem outputBefore : report Q = (ambiguous,ambiguous,ambiguous) := by decide

def observation : Request :=
  ⟨fun x => s14 x == 0x53C5, fun _ => true, fun _ => true, fun _ => true⟩
def history : Request := {observation with build := (· == 0x006953AC)}
def tied : Request := {history with route := (· == 0)}
def wrong : Request := {observation with build := (· == 0x006933CC)}

theorem resolveWord :
    (accept Q observation).length = 24 ∧
    report (accept Q observation) = (unique,ambiguous,ambiguous) := by decide

theorem resolveHistory :
    accept Q history = [(0x53C5,0x006953AC,0),(0x53C5,0x006953AC,5)] ∧
    report (accept Q history) = (unique,unique,ambiguous) := by decide

theorem resolveRoute :
    accept Q tied = [(0x53C5,0x006953AC,0)] ∧
    report (accept Q tied) = (unique,unique,unique) := by decide

theorem wrongPair :
    progress Q wrong = (unique,incompatible,incompatible) ∧
    report (accept Q wrong) = (incompatible,incompatible,incompatible) := by decide

def book : Option (List Case) :=
  (RoundTrip.restore (0x033F,0x0104,0x0104) Side.received).map (fun p => rows [p])

theorem actualBook :
    book = some (RouteEvidence.choices.map RouteEvidence.row) ∧
    book.map report = some (unique,unique,ambiguous) := by
  unfold book
  rw [RoundTrip.recovered]
  decide

/-- Same visible output of distinct reversible paths prevents a unique inverse
    returning their source identifiers, exactly as in the 016 route module. -/
theorem routeCollision {A B I : Type} (p : I → Wege.Stufe A B)
    {i j : I} (ne : i ≠ j) (x : A) (eq : (p i).hin x = (p j).hin x) (reader : B → Option I) :
    ¬ (reader ((p i).hin x) = some i ∧ reader ((p j).hin x) = some j) :=
  Wege.gleicherAusgang p ne x eq reader

end JointExamples

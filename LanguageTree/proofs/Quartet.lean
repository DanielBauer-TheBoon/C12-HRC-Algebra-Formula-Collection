import Observation
import Trace

/- Independent supplement to the English review. Use the same 185 terms,
   the open 4 × 2 × 2 block, six phases starting at zero, and M48.
   Histories here are ordered shortest XOR sequences, without family names.
   No third reader is assumed. -/
namespace Quartet

set_option maxHeartbeats 10000000
set_option maxRecDepth 4096

def targets : List Nat := [0x33A5, 0x35A3, 0x53C5, 0x55C3]
def record : List Nat × List Nat :=
  ([0x3333,0x3693,0x9336,0x3333,0x3693,0x9336],
   [0x0001,0x0001,0x0016,0x0001,0x0001,0x0016])

theorem shared : targets.map Observation.profile = [record,record,record,record] := by
  decide

/-- S00 at phase 0 already restricts each digit to a four-way choice. -/
def pool : List Nat :=
  Observation.middle.bind fun a => Observation.middle.bind fun b =>
    Observation.middle.bind fun c => Observation.middle.map fun d =>
      4096*a + 256*b + 16*c + d

theorem cover (w : Nat) (hw : w < 65536) (h : Observation.s00 w = 0x3333) :
    w ∈ pool := by
  obtain ⟨_,_,a3,_⟩ := Observation.sliceFacts (w/4096) (by omega)
  obtain ⟨b,_,b3,_⟩ := Observation.sliceFacts (w/256%16) (by omega)
  obtain ⟨c,_,c3,_⟩ := Observation.sliceFacts (w/16%16) (by omega)
  obtain ⟨d,_,d3,_⟩ := Observation.sliceFacts (w%16) (by omega)
  unfold Observation.s00 at h
  exact List.mem_bind.mpr ⟨_, a3 (by omega), List.mem_bind.mpr ⟨_, b3 (by omega),
    List.mem_bind.mpr ⟨_, c3 (by omega), List.mem_map.mpr ⟨_, d3 (by omega), by omega⟩⟩⟩⟩

theorem filtered : pool.filter (fun w => Observation.profile w == record) = targets := by
  decide

theorem exactClass (w : Nat) (hw : w < 65536) :
    Observation.profile w = record ↔ w ∈ targets := by
  rw [← filtered, List.mem_filter, beq_iff_eq]
  refine ⟨fun h => ⟨cover w hw ?_, h⟩, And.right⟩
  exact congrArg (fun p : List Nat × List Nat => p.1.headD 0) h

/-- Once a first term and an output have been fixed, cancellation forces
    the second term. Only partners in the original vocabulary survive. -/
def pairs (w : Nat) : List (Nat × Nat) :=
  (Trace.vocabulary.filter fun a => Trace.vocabulary.any (fun b => b == (a ^^^ w))).map
    (fun a => (a, a ^^^ w))

theorem pairsIff (w x y : Nat) :
    (x,y) ∈ pairs w ↔
      (∀ a ∈ [x,y], a ∈ Trace.vocabulary) ∧ Trace.value [x,y] = w := by
  rw [pairs,List.mem_map,Trace.value,Trace.single]
  constructor
  · rintro ⟨a,ha,eq⟩
    rw [List.mem_filter,List.any_eq_true] at ha
    obtain ⟨ha,b,hb,h⟩ := ha
    have e : b = a ^^^ w := (beq_iff_eq _ _).mp h
    cases eq
    refine ⟨?_,Trace.cancel _ _⟩
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact ha
    · exact e ▸ hb
  · rintro ⟨leg,h⟩
    have e : x ^^^ w = y := by rw [← h,Trace.cancel]
    refine ⟨x,?_,by rw [e]⟩
    rw [List.mem_filter,List.any_eq_true]
    exact ⟨leg x (by simp),y,leg y (by simp),(beq_iff_eq _ _).mpr e.symm⟩

theorem examples :
    0x0069 ∈ Trace.vocabulary ∧
    (∀ b ∈ [0x33CC,0x35CA,0x53AC,0x55AA], b ∈ Trace.vocabulary) ∧
    [0x33CC,0x35CA,0x53AC,0x55AA].map (fun b => Trace.value [0x0069,b]) = targets := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  decide

theorem noSingle (w : Nat) (h : w ∈ targets) :
    w ≠ 0 ∧ w ∉ Trace.vocabulary := by
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem shortest (w : Nat) (hw : w ∈ targets) (xs : List Nat)
    (legal : ∀ a ∈ xs, a ∈ Trace.vocabulary) (out : Trace.value xs = w) :
    2 ≤ xs.length := by
  match xs with
  | [] => exact False.elim ((noSingle w hw).1 out.symm)
  | [x] =>
    rw [Trace.single] at out
    exact False.elim ((noSingle w hw).2 (out ▸ legal x (by simp)))
  | _::_::xs => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

def certificate : List (List (Nat × Nat)) := [
  [(0x0069,0x33CC), (0x0096,0x3333), (0x0690,0x3535), (0x0960,0x3AC5), (0x3333,0x0096), (0x33CC,0x0069), (0x3535,0x0690), (0x3AC5,0x0960), (0x5AA5,0x6900), (0x6900,0x5AA5), (0x9600,0xA5A5), (0xA5A5,0x9600)],
  [(0x0069,0x35CA), (0x0096,0x3535), (0x0690,0x3333), (0x0960,0x3CC3), (0x3333,0x0690), (0x3535,0x0096), (0x35CA,0x0069), (0x3CC3,0x0960), (0x5CA3,0x6900), (0x6900,0x5CA3), (0x9600,0xA3A3), (0xA3A3,0x9600)],
  [(0x0069,0x53AC), (0x0096,0x5353), (0x0690,0x5555), (0x0960,0x5AA5), (0x3AC5,0x6900), (0x5353,0x0096), (0x53AC,0x0069), (0x5555,0x0690), (0x5AA5,0x0960), (0x6900,0x3AC5), (0x9600,0xC5C5), (0xC5C5,0x9600)],
  [(0x0069,0x55AA), (0x0096,0x5555), (0x0690,0x5353), (0x0960,0x5CA3), (0x3CC3,0x6900), (0x5353,0x0690), (0x5555,0x0096), (0x55AA,0x0069), (0x5CA3,0x0960), (0x6900,0x3CC3), (0x9600,0xC3C3), (0xC3C3,0x9600)]]

theorem computed : targets.map pairs = certificate := by decide

theorem counts : (targets.map pairs).map List.length = [12,12,12,12] := by
  rw [computed]
  decide

theorem distinct : (targets.map pairs).join.Nodup := by
  rw [computed]
  decide

theorem total : (targets.map pairs).join.length = 48 := by
  rw [computed]
  decide

theorem widths :
    2^3 < (12 : Nat) ∧ (12 : Nat) ≤ 2^4 ∧
    2^5 < (48 : Nat) ∧ (48 : Nat) ≤ 2^6 := by decide

end Quartet

import PhaseCheck

/- Explicit lower bounds on the full 16-bit word space. These witnesses
   need not belong to D4. Each pair is a source and the common left
   rotation of its two reading rows. The lists certify collisions, not
   the absence of further sources. -/
namespace Fibres
open PhaseCheck Observation
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev Rows := List (Nat × Nat)
def target : Reading := profile 0x03A3

def aligned : Rows :=
  [(0x03A3,0),(0x03C3,0),(0x05A5,0),(0x05C5,0)]
def station : Rows := aligned ++
  [(0xA0A3,2),(0xA0A5,2),(0xC0C3,2),(0xC0C5,2),
   (0xA300,4),(0xA500,4),(0xC300,4),(0xC500,4)]
def unknown : Rows := station ++
  [(0xF0A3,1),(0xF0A5,1),(0xF0C3,1),(0xF0C5,1),
   (0xA350,3),(0xA550,3),(0xC330,3),(0xC530,3),
   (0x33F3,5),(0x35F5,5),(0x53F3,5),(0x55F5,5)]

def zero (k : Nat) := k == 0
def evenShift (k : Nat) := k < 6 && k%2 == 0
def free (k : Nat) := decide (k < 6)

def valid (allow : Nat → Bool) (x : Nat × Nat) : Bool :=
  x.1 < 65536 && allow x.2 && shift (profile x.1) x.2 == target

theorem alignedFour :
    aligned.length = 4 ∧ (aligned.map Prod.fst).Nodup ∧ aligned.all (valid zero) = true :=
  by decide

theorem stationTwelve :
    station.length = 12 ∧ (station.map Prod.fst).Nodup ∧
    station.all (valid evenShift) = true := by decide

theorem freeTwentyFour :
    unknown.length = 24 ∧ (unknown.map Prod.fst).Nodup ∧
    unknown.all (valid free) = true := by decide

/-- At the shared origin 0, assume n transitions advance the phase by
    n modulo six. Station 0 occurs at 0, 4 and 8 in a twelve-step block. -/
theorem stationBridge (k : Nat) :
    evenShift k = true ↔ ∃ n < 12, n%4 = 0 ∧ n%6 = k := by
  simp only [evenShift,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨hk,he⟩
    have choices : k = 0 ∨ k = 2 ∨ k = 4 := by omega
    rcases choices with rfl | rfl | rfl
    · exact ⟨0,by decide,rfl,rfl⟩
    · exact ⟨8,by decide,rfl,rfl⟩
    · exact ⟨4,by decide,rfl,rfl⟩
  · rintro ⟨n,_,hs,rfl⟩
    exact ⟨by omega,by omega⟩

/-- The extra field may depend on both the original word and the offset.
    The receiver sees only the common shifted reading and this field. -/
def Works (allow : Nat → Bool) (b : Nat) : Prop :=
  ∃ tag : Nat → Nat → Fin (2^b), ∃ read : Reading → Fin (2^b) → Option Nat,
    ∀ w < 65536, ∀ k, allow k = true →
      read (shift (profile w) k) (tag w k) = some w

theorem capacity {b : Nat} {xs : Rows} {allow : Nat → Bool}
    (nodup : (xs.map Prod.fst).Nodup) (ok : xs.all (valid allow) = true)
    (works : Works allow b) : xs.length ≤ 2^b := by
  obtain ⟨tag,read,correct⟩ := works
  let code := fun i : Fin xs.length => tag (xs.get i).1 (xs.get i).2
  have back (i : Fin xs.length) : read target (code i) = some (xs.get i).1 := by
    have v := List.all_eq_true.mp ok (xs.get i) (List.get_mem xs i.val i.isLt)
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    rw [← v.2]
    exact correct _ v.1.1 _ v.1.2
  have pos (i : Fin xs.length) : Rang.stelle (xs.get i).1 (xs.map Prod.fst) = i.val := by
    apply Rang.auslesen nodup
    rw [List.get?_eq_getElem?,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
    rfl
  apply Bit.kapazitaet code
  intro i j same
  have sameWord : (xs.get i).1 = (xs.get j).1 := by
    apply Option.some.inj
    rw [← back,← back,same]
  apply Fin.ext
  exact (pos i).symm.trans ((congrArg (fun w => Rang.stelle w (xs.map Prod.fst)) sameWord).trans (pos j))

theorem lower {b k : Nat} {xs : Rows} {allow : Nat → Bool}
    (nodup : (xs.map Prod.fst).Nodup) (ok : xs.all (valid allow) = true)
    (strict : 2^k < xs.length) (works : Works allow b) : k+1 ≤ b := by
  by_cases small : b ≤ k
  · have contra := Nat.le_trans (capacity nodup ok works)
      (Nat.pow_le_pow_right (by decide : 0 < 2) small)
    exact False.elim (Nat.not_lt_of_ge contra strict)
  · omega

theorem twoBits {b : Nat} (h : Works zero b) : 2 ≤ b :=
  lower (k:=1) alignedFour.2.1 alignedFour.2.2 (by decide) h

theorem fourBits {b : Nat} (h : Works evenShift b) : 4 ≤ b :=
  lower (k:=3) stationTwelve.2.1 stationTwelve.2.2 (by decide) h

theorem fiveBits {b : Nat} (h : Works free b) : 5 ≤ b :=
  lower (k:=4) freeTwentyFour.2.1 freeTwentyFour.2.2 (by decide) h

/-- Exact widths only for indexing the displayed witnesses. -/
theorem witnessWidths :
    Konkret.minimal aligned.length 1 2 ∧ Konkret.minimal station.length 1 4 ∧
    Konkret.minimal unknown.length 1 5 :=
  ⟨Konkret.grenze _ 1 1 (by decide) (by decide),
   Konkret.grenze _ 1 3 (by decide) (by decide),
   Konkret.grenze _ 1 4 (by decide) (by decide)⟩
end Fibres

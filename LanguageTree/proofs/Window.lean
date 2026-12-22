import Fourth
import Seven

/- The short time window and the small set of slots are distinct optimizations.
   Each slot is one preselected output of one reader at one aligned phase. -/
namespace Window
open Observation Nib Adaptive

def positions := [0,1,6,7,10,11]
def fields (w : Nat) := positions.map (slot w)
def trim (xs : List Nat) := xs.take 2 ++ (xs.drop 2).map (· % 16)
def thin (w : Nat) := trim (fields w)

/-- Read S00 at phases 0 and 1, plus the low nibble of M09 at 0,1,4,5. -/
theorem six (w v : Nat) (hw : w < 65536) (hv : v < 65536)
    (e : thin w = thin v) (tag : mark w = mark v) : w = v := by
  have s : s00 w = s00 v := congrArg (fun l : List Nat => l.getD 0 0) e
  have t : s00 (step w) = s00 (step v) := congrArg (fun l : List Nat => l.getD 1 0) e
  have m : m09 w % 16 = m09 v % 16 := congrArg (fun l : List Nat => l.getD 2 0) e
  have n : m09 (step w) % 16 = m09 (step v) % 16 :=
    congrArg (fun l : List Nat => l.getD 3 0) e
  have p : m09 (state w 4) % 16 = m09 (state v 4) % 16 :=
    congrArg (fun l : List Nat => l.getD 4 0) e
  have q : m09 (state (step w) 4) % 16 = m09 (state (step v) 4) % 16 :=
    congrArg (fun l : List Nat => l.getD 5 0) e
  have l0 := start (congrArg (· % 16) s) m
  have l1 := first l0 (start (congrArg (· % 16) t) n)
  have l2 := Fourth.transfer w v hw hv s p
  have l3 := third l1 l2 (Fourth.transfer _ _ (Digits.stepBound w hw) (Digits.stepBound v hv) t q)
  exact recover w v hw hv s t l0 l1 l2 l3 tag

def lookup (xs : List Nat) (k : Fin 4) : Option Nat :=
  (List.range 65536).find? fun x => decide (thin x = xs ∧ mark x = k)

theorem restore (w : Nat) (hw : w < 65536) :
    lookup (thin w) (mark w) = some w := by
  cases h : lookup (thin w) (mark w) with
  | none =>
    have bad := List.find?_eq_none.mp h w (List.mem_range.mpr hw)
    exact False.elim (bad (decide_eq_true ⟨rfl,rfl⟩))
  | some v =>
    unfold lookup at h
    have result := List.find?_some h
    have inside := List.mem_of_find?_eq_some h
    obtain ⟨q,r⟩ := of_decide_eq_true result
    exact congrArg some (six v w (List.mem_range.mp inside) hw q r)

end Window

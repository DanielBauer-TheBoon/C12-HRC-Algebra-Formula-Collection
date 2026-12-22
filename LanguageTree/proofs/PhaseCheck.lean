import Observation
import Quartet
import Konkret

/- A phase is a position within the same six readings. No external clock is used.
   The route and the rank convention remain fixed. -/
namespace PhaseCheck
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open Observation
abbrev Reading := List Nat × List Nat

def shift (r : Reading) (k : Nat) : Reading :=
  (r.1.drop k ++ r.1.take k, r.2.drop k ++ r.2.take k)

theorem shiftBack (r : Reading) (k : Nat)
    (ey : r.1.length = r.2.length) :
    shift (shift r k) (r.1.length - k) = r := by
  have one (u : List Nat) :
      (u.drop k ++ u.take k).drop (u.length - k) ++
      (u.drop k ++ u.take k).take (u.length - k) = u := by
    have e : (u.drop k).length = u.length - k := List.length_drop k u
    rw [← e, List.drop_left,List.take_left,List.take_append_drop]
  unfold shift
  dsimp
  exact Prod.ext (one r.1) (by rw [ey];exact one r.2)

def starts : List Nat := [0x000F,0x00F0,0x0F0F,0xF000,0x0F00,0xF0F0]

theorem sixSources : starts.Nodup ∧ starts.length = 6 ∧
    starts.all (fun w => Trace.vocabulary.contains w) = true ∧
    starts.map profile = (List.range 6).map (shift (profile 0x000F)) := by decide

theorem sixAligned : (starts.zip [0,5,4,3,2,1]).map
    (fun p => shift (profile p.1) p.2) = List.replicate 6 (profile 0x000F) := by decide

theorem separatePhase : Konkret.minimal 6 1 3 :=
  Konkret.grenze 6 1 2 (by decide) (by decide)

theorem knownPhase : Konkret.minimal 1 1 0 := Konkret.ohneRest

def pairs015 (w : Nat) :=
  ((Quartet.pairs w).filter (fun p => p.1 < p.2)).bind (fun p => [p,(p.2,p.1)])

theorem rankOne : (pairs015 0x033F).length = 4 ∧
   (pairs015 0x3F0C).length = 4 ∧
   (pairs015 0x033F)[1]? = some (0x0330,0x000F) ∧
   (pairs015 0x3F0C)[1]? = some (0x3C3C,0x0330) := by decide

theorem jointCollision :
   shift (profile 0x033F) 2 = profile 0x3F0C ∧
   (0x0330 ^^^ 0x000F : Nat) = 0x033F ∧
   (0x3C3C ^^^ 0x0330 : Nat) = 0x3F0C ∧
   0x033F ≠ (0x3F0C : Nat) := by decide

theorem noReader (read : Reading → Nat → Nat) :
    ¬ (read (shift (profile 0x033F) 2) 1 = 0x033F ∧ read (profile 0x3F0C) 1 = 0x3F0C) := by
  rw [jointCollision.1]
  exact fun h => jointCollision.2.2.2 (h.1.symm.trans h.2)
end PhaseCheck

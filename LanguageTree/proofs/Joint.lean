import Period
import Conclusion

/- Six fixed slots in the earliest possible prefix. The tag is read at
   state 2. A prefix is measured from time zero, inclusive. -/
namespace Joint
open Observation
def positions := [2,3,6,7,8,9]
def select (w : Nat) := Adaptive.mark (state w 2)
def six (w : Nat) := positions.map (slot w)
def order (r : List Nat) := r.take 2 ++ r.drop 4 ++ (r.drop 2).take 2
def read (r : List Nat) (k : Fin 4) :=
  (Window.lookup (Window.trim (order r)) k).map (fun v => state v 4)

theorem shift (w : Nat) (hw : w < 65536) :
    order (six w) = Window.fields (state w 2) := by
  change [s00 (state w 2),s00 (state w 3),m09 (state w 2),m09 (state w 3),
     m09 w,m09 (step w)] =
    [s00 (state w 2),s00 (state w 3),m09 (state w 2),m09 (state w 3),
     m09 (state w 6),m09 (step (state w 6))]
  rw [Period.loop w hw]

theorem roundtrip (w : Nat) (hw : w < 65536) : read (six w) (select w) = some w := by
  have h : state w 2 < 65536 := Digits.stepBound _ (Digits.stepBound w hw)
  unfold read
  rw [shift w hw]
  change (Window.lookup (Window.thin (state w 2)) (Adaptive.mark (state w 2))).map _ = _
  rw [Window.restore _ h]
  exact congrArg some (Period.loop w hw)

theorem works : SixMinimum.Works positions 2 := ⟨select,read,roundtrip⟩

def fromPrefix (r : PhaseCheck.Reading) : List Nat :=
  [r.1.getD 2 0,r.1.getD 3 0,r.2.getD 0 0,r.2.getD 1 0,r.2.getD 2 0,r.2.getD 3 0]

theorem sameDecoder (w : Nat) : fromPrefix (Prefix.prefix w 4) = six w := rfl
theorem earliest : Prefix.Works 4 2 := by
  refine ⟨select,fun obs k => read (fromPrefix obs) k,?_⟩
  intro w hw
  exact roundtrip w hw

theorem both :
    (∀ w < 65536, read (fromPrefix (Prefix.prefix w 4)) (select w) = some w) ∧
    positions.length = 6 ∧ (∀ j ∈ positions, j < 12) ∧
    (∀ n b, Prefix.Works n b → b ≤ 2 → 4 ≤ n) ∧
    (∀ js b, (∀ j ∈ js, j < 12) → SixMinimum.Works js b → b ≤ 2 → 6 ≤ js.length) :=
  ⟨roundtrip,rfl,by intro j h; simp [positions] at h; omega,Prefix.minimum,SixMinimum.minimum⟩

theorem originalExample :
    state 0x033F 2 = 0x3F0C ∧ six 0x033F = [0x3F03,0x033F,1,1,0x0104,1] ∧
    select 0x033F = 2 ∧ Adaptive.mark 0x033F = 3 := by decide
end Joint

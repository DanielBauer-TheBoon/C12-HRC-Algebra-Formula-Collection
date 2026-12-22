import Shape
import Ends
namespace Seven
open Observation Nib Ends Adaptive

/- The low S00 nibble at time 2 is redundant. S00 at times 0 and 1 is
   read in full. At times 2 and 3 we use only the indicated low fields. -/
structure Record where
  s0 : Nat
  s1 : Nat
  s3 : Nat
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  deriving DecidableEq

def project (u : Data) : Record := ⟨u.s0,u.s1,u.s3,u.m0,u.m1,u.m2,u.m3⟩
def data (w : Nat) := project (measure w)

theorem doubleHigh (w : Nat) : hi (step (step w)) 0 = xor (hi w 2) (hi w 0) := by
  rw [hi0,hi1,a0,cancel]

theorem tripleHigh (w : Nat) :
    hi (step (step (step w))) 0 = xor (xor (hi w 3) (a w 2)) (a w 0) := by
  rw [doubleHigh,hi2,hi0,dropThird]

theorem middle (w v : Nat) (hw : w < 65536) (hv : v < 65536)
    (s : s00 w = s00 v) (t : s00 (step w) = s00 (step v))
    (l : lo w 2 = lo v 2) (p : xor (lo w 3) (a w 2) = xor (lo v 3) (a v 2)) :
    Same w v 2 := by
  have matched : hi w 2 = hi v 2 := by
    by_cases same : hi w 2 = hi v 2
    · exact same
    obtain ⟨off, mismatch⟩ := Shape.highFlip w v 2 hw hv (by decide) s l same
    have lowChange : lo w 3 ≠ lo v 3 := by
      intro q
      rw [q,Bool.xor_left_inj] at p
      exact mismatch p
    obtain ⟨x,y⟩ := Shape.lowFlip w v 3 hw hv (by decide) s lowChange
    have e : lo (step w) 3 = lo (step v) 3 := by
      rw [outerLow w hw,outerLow v hv,x,y,l]
    have f : hi (step w) 3 ≠ hi (step v) 3 := by
      rw [outerHigh w hw,outerHigh v hv,x,y,Ne,Bool.xor_right_inj]
      exact same
    have zero := (Shape.highFlip _ _ 3 (Digits.stepBound w hw) (Digits.stepBound v hv)
        (by decide) t e f).1
    rw [outerLow w hw,x,off] at zero
    contradiction
  exact ⟨l,matched,Shape.fixed w v 2 hw hv (by decide) s l matched⟩

theorem seven (w v : Nat) (hw : w < 65536) (hv : v < 65536)
    (e : data w = data v) (h : mark w = mark v) : w = v := by
  have s : s00 w = s00 v := congrArg Record.s0 e
  have t : s00 (step w) = s00 (step v) := congrArg Record.s1 e
  have l0 : Same w v 0 := start (congrArg (· % 16) s) (congrArg Record.m0 e)
  have l1 : Same w v 1 := first l0 (start (congrArg (· % 16) t) (congrArg Record.m1 e))
  have x := lowBit (step (step w)) (step (step v)) (congrArg Record.m2 e)
  rw [doubleLow,doubleLow,l0.1,Bool.xor_right_inj] at x
  have last : Same (step (step (step w))) (step (step (step v))) 0 :=
    start (congrArg Record.s3 e) (congrArg Record.m3 e)
  have p := last.1
  have q := last.2.1
  rw [tripleLow,tripleLow,l0.2.2,Bool.xor_right_inj] at p
  have l2 := middle w v hw hv s t x p
  rw [l2.2.2,Bool.xor_right_inj] at p
  rw [tripleHigh,tripleHigh,l0.2.2,Bool.xor_right_inj,l2.2.2,Bool.xor_right_inj] at q
  exact recover w v hw hv s t l0 l1 l2 ⟨p,q,Shape.fixed w v 3 hw hv (by decide) s p q⟩ h

theorem restoreField (w v : Nat) (hw : w < 65536) (hv : v < 65536)
    (e : data w = data v) (h : mark w = mark v) :
    (measure w).s2 = (measure v).s2 := by
  rw [seven w v hw hv e h]

end Seven

namespace Seven
open Adaptive
/-- Each deletion is relative to the seven chosen fields and the same tag. -/
inductive Field where | s0 | s1 | s3 | m0 | m1 | m2 | m3

def erase (x : Record) : Field → Record
  | .s0 => {x with s0 := 0}
  | .s1 => {x with s1 := 0}
  | .s3 => {x with s3 := 0}
  | .m0 => {x with m0 := 0}
  | .m1 => {x with m1 := 0}
  | .m2 => {x with m2 := 0}
  | .m3 => {x with m3 := 0}

def witness : Field → Nat × Nat
  | .s0 => (0x0201,0x0207)
  | .s1 => (0x3222,0x3282)
  | .s3 => (0x4330,0x8330)
  | .m0 => (0x04A4,0x0838)
  | .m1 => (0x0030,0x00A0)
  | .m2 => (0x0300,0x0A00)
  | .m3 => (0x4333,0x8333)

theorem deletion (f : Field) :
    let w := (witness f).1
    let v := (witness f).2
    w < 65536 ∧ v < 65536 ∧ w ≠ v ∧ mark w = mark v ∧
    erase (data w) f = erase (data v) f := by
  cases f <;> decide

theorem fails (f : Field) (read : Record → Fin 4 → Option Nat) :
    ¬ ∀ w < 65536, read (erase (data w) f) (mark w) = some w := by
  intro valid
  obtain ⟨hw,hv,neq,tag,obs⟩ := deletion f
  have one := valid _ hw
  rw [tag,obs,valid _ hv] at one
  exact neq (Option.some.inj one.symm)

theorem changedTag : Observation.profile 0x03A3 = Observation.profile 0x03C3 ∧
    mark 0x03A3 = 3 ∧ mark 0x03C3 = 1 ∧
    read (Observation.profile 0x03A3) 1 = some 0x03C3 := by
  have same : Observation.profile 0x03A3 = Observation.profile 0x03C3 := by decide
  refine ⟨same,by decide,by decide,?_⟩
  rw [same]
  exact readBack 0x03C3 (by decide)
end Seven

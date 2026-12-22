import BindOrigin
import Fibres

/- The aligned class bound is an input to this module. Adaptive.covered
   proves it in Lean. The decoder for the other regimes stores the phase
   and the aligned ordinal as distinct fields. -/
namespace Closure
open Fibres PhaseCheck Observation

def Covered (rows : Reading → List Nat) : Prop :=
  ∀ w < 65536, w ∈ rows (profile w) ∧ (rows (profile w)).length ≤ 4

theorem aligned (rows : Reading → List Nat) (ok : Covered rows) : Works zero 2 := by
  refine ⟨fun w _ => Rang.intern 2 (rows (profile w)) w, fun r => Rang.lesen (rows r), ?_⟩
  intro w hw k hk
  have z : k = 0 := by simpa [zero] using hk
  subst k
  have trivialShift : shift (profile w) 0 = profile w := by simp [shift]
  rw [trivialShift]
  exact Rang.rueck (ok w hw).2 (ok w hw).1

theorem combine {allow : Nat → Bool} {b : Nat}
    (digit : Nat → Fin (2^b)) (undo : Fin (2^b) → Nat)
    (inv : ∀ k, allow k = true → undo (digit k) = k)
    (h : Works zero 2) : Works allow (b+2) := by
  obtain ⟨tag,read,law⟩ := h
  unfold Works
  rw [Nat.pow_add]
  refine ⟨fun w k => Rang.verbinden (digit k) (tag w 0),
          fun r j => read (shift r (6 - undo (Rang.trennen j).1)) (Rang.trennen j).2, ?_⟩
  intro w hw k hk
  dsimp only
  rw [Rang.ziffern]
  dsimp only
  rw [inv _ hk,BindOrigin.reverseSix _ (BindOrigin.sixProfile w)]
  have original := law w hw 0 (by decide)
  simpa [shift] using original

theorem station (h : Works zero 2) : Works evenShift 4 := by
  apply combine (b:=2) (fun k => ⟨k/2%4,by omega⟩) (fun i => 2*i.val) _ h
  intro k hk
  simp only [evenShift,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hk
  dsimp only
  omega

theorem anyPhase (h : Works zero 2) : Works free 5 := by
  apply combine (b:=3) (fun k => ⟨k%8,by omega⟩) Fin.val _ h
  intro k hk
  have u : k < 6 := of_decide_eq_true hk
  exact Nat.mod_eq_of_lt (by omega)

def Exact (allow : Nat → Bool) (b : Nat) := Works allow b ∧ ∀ j, Works allow j → b ≤ j
theorem widths (rows : Reading → List Nat) (ok : Covered rows) :
    Exact zero 2 ∧ Exact evenShift 4 ∧ Exact free 5 := by
  have h := aligned rows ok
  exact ⟨⟨h,fun _ => twoBits⟩,⟨station h,fun _ => fourBits⟩,⟨anyPhase h,fun _ => fiveBits⟩⟩
end Closure

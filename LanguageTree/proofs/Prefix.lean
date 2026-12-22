import PhaseCheck

/- All initial 16-bit masks are allowed. The two readers share a known
   starting index. Only equally long prefixes and a fixed-width tag are
   supplied to the decoder. Arbitrary slot selections are out of scope. -/
namespace Prefix

def «prefix» (w n : Nat) : PhaseCheck.Reading :=
  ((Observation.profile w).1.take n, (Observation.profile w).2.take n)

def Works (n b : Nat) : Prop :=
  ∃ tag : Nat → Fin (2^b), ∃ read : PhaseCheck.Reading → Fin (2^b) → Option Nat,
    ∀ w < 65536, read («prefix» w n) (tag w) = some w

def starts : List Nat :=
  [0x3003,0x3005,0x5003,0x5005,0xA003,0xA005,0xC003,0xC005]

theorem witnesses :
    starts.length = 8 ∧ starts.Nodup ∧
    starts.all (fun w => decide (w < 65536) && («prefix» w 3 == «prefix» 0x3003 3)) = true := by
  decide

theorem shorter (w v n m : Nat) (le : n ≤ m) (h : «prefix» w m = «prefix» v m) :
    «prefix» w n = «prefix» v n := by
  have e := congrArg (fun r : PhaseCheck.Reading => (r.1.take n, r.2.take n)) h
  simpa only [«prefix», List.take_take, Nat.min_eq_left le] using e

/-- At three paired readings or fewer, eight distinct inputs yield the
    same data. The tag must supply at least eight distinct values. -/
theorem capacity (n b : Nat) (h : Works n b) (le : n ≤ 3) : 8 ≤ 2^b := by
  obtain ⟨tag,read,law⟩ := h
  rw [← witnesses.1]
  apply Rang.noetig witnesses.2.1 tag (read («prefix» 0x3003 n))
  intro w hw
  have pair := List.all_eq_true.mp witnesses.2.2 w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pair
  rw [← shorter w 0x3003 n 3 le pair.2]
  exact law w pair.1

theorem minimum (n b : Nat) (h : Works n b) (hb : b ≤ 2) : 4 ≤ n := by
  by_cases le : n ≤ 3
  · have contra := Nat.le_trans (capacity n b h le) (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    exact False.elim ((by decide : ¬ 8 ≤ 2^2) contra)
  · omega

end Prefix

import Observation

/- A phase comprises two sensor values on the same state, S00 and S05.
   An error in one value affects at most one phase. A known erasure in
   either value can be handled by dropping that phase. No unknown shifts.
   This supplement concerns the starting word, not its derivation. -/
namespace Pair

set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 512

/-- Four sites of a YZ slice in reading order. -/
abbrev Four := Nat × Nat × Nat × Nat

def margins (d : Nat) : Four :=
  let a := d / 8 % 2
  let b := d / 4 % 2
  let c := d / 2 % 2
  let e := d % 2
  (a+b, c+e, a+c, b+e)

theorem slice : ∀ i j : Fin 16, Observation.digit i.val = Observation.digit j.val →
    margins i.val = margins j.val → i.val = j.val := by decide

/-- The sixteen Y and Z line sums suffice in the presence of S00. -/
def transverse (w : Nat) : Four × Four × Four × Four :=
  (margins (w/4096), margins (w/256%16), margins (w/16%16), margins (w%16))

theorem word (u v : Nat) (hu : u < 65536) (hv : v < 65536)
    (hs : Observation.s00 u = Observation.s00 v)
    (hm : transverse u = transverse v) : u = v := by
  have bu := (Observation.sliceFacts (u/256%16) (by omega)).1
  have cu := (Observation.sliceFacts (u/16%16) (by omega)).1
  have du := (Observation.sliceFacts (u%16) (by omega)).1
  have bv := (Observation.sliceFacts (v/256%16) (by omega)).1
  have cv := (Observation.sliceFacts (v/16%16) (by omega)).1
  have dv := (Observation.sliceFacts (v%16) (by omega)).1
  unfold Observation.s00 at hs
  unfold transverse at hm
  obtain ⟨a,b,c,d⟩ := Prod.mk.inj hm |>.imp_right (fun k =>
    (Prod.mk.inj k).imp_right (fun l => Prod.mk.inj l))
  have aux : ∀ i j : Nat, i < 16 → j < 16 → Observation.digit i = Observation.digit j →
      margins i = margins j → i = j := fun i j hi hj => slice ⟨i,hi⟩ ⟨j,hj⟩
  have h₀ := aux _ _ (by omega) (by omega) (by omega) a
  have h₁ := aux _ _ (by omega) (by omega) (by omega) b
  have h₂ := aux _ _ (by omega) (by omega) (by omega) c
  have h₃ := aux _ _ (by omega) (by omega) (by omega) d
  omega

/-- The remaining four S05 line sums run along X. -/
def across (w j : Nat) : Nat :=
  (w / 2^j % 2) + (w / 2^(4+j) % 2) + (w / 2^(8+j) % 2) + (w / 2^(12+j) % 2)

def s05 (w : Nat) : (Four × Four × Four × Four) × Four :=
  (transverse w, across w 3, across w 2, across w 1, across w 0)

def paired (w : Nat) := (Observation.s00 w, s05 w)

theorem sameState (u v : Nat) (hu : u < 65536) (hv : v < 65536)
    (h : paired u = paired v) : u = v :=
  word u v hu hv (congrArg Prod.fst h) (congrArg (fun z => z.2.1) h)

/-- The three exclusions need not be distinct. Unused exclusions may be
    placed arbitrarily. In particular the result also covers clean data. -/
theorem spare : ∀ gap a b : Fin 4,
    ∃ i : Fin 4, i ≠ gap ∧ i ≠ a ∧ i ≠ b := by
  intro gap a b
  have t : ∀ g u v : Fin 4, (0 ≠ g ∧ 0 ≠ u ∧ 0 ≠ v) ∨ (1 ≠ g ∧ 1 ≠ u ∧ 1 ≠ v) ∨
      (2 ≠ g ∧ 2 ≠ u ∧ 2 ≠ v) ∨ (3 ≠ g ∧ 3 ≠ u ∧ 3 ≠ v) := by decide
  rcases t gap a b with h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

def Fits {α β : Type} (read : Fin 4 → α → β) (received : Fin 4 → β)
    (gap : Fin 4) (x : α) : Prop :=
  ∃ bad : Fin 4, ∀ i : Fin 4, i ≠ gap → i ≠ bad → read i x = received i

theorem unique {α β : Type} (read : Fin 4 → α → β)
    (injective : ∀ i x y, read i x = read i y → x = y)
    (received : Fin 4 → β) (gap : Fin 4) (x y : α)
    (hx : Fits read received gap x) (hy : Fits read received gap y) : x = y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨i,hg,h₁,h₂⟩ := spare gap a b
  exact injective i x y ((ha i hg h₁).trans (hb i hg h₂).symm)

/-- Only the phase-to-state map remains a hypothesis. This is checked
    separately on every starting word for the six archived M48 phases. -/
theorem fourPairs (phase : Fin 4 → Fin 65536 → Fin 65536)
    (inj : ∀ i x y, phase i x = phase i y → x = y)
    (received : Fin 4 → Nat × ((Four × Four × Four × Four) × Four))
    (gap : Fin 4) (x y : Fin 65536)
    (hx : Fits (fun i z => paired (phase i z).val) received gap x)
    (hy : Fits (fun i z => paired (phase i z).val) received gap y) : x = y := by
  refine unique (fun i z => paired (phase i z).val) ?_ received gap x y hx hy
  intro i u v he
  apply inj i
  exact Fin.ext (sameState _ _ (phase i u).isLt (phase i v).isLt he)

/-- Count differing individual values, with one reader at one addressed
    phase as the unit. This lower bound concerns this catalogue only. -/
inductive Reader where
  | s00
  | m09
  | s05

abbrev Slot := Reader × Fin 6

def delta (q : Slot) (a b : Nat) : Nat :=
  let u := Observation.state a q.2
  let v := Observation.state b q.2
  match q.1 with
  | .s00 => if Observation.s00 u = Observation.s00 v then 0 else 1
  | .m09 => if Observation.m09 u = Observation.m09 v then 0 else 1
  | .s05 => if s05 u = s05 v then 0 else 1

def distance (a b : Nat) : List Slot → Nat
  | [] => 0
  | q :: qs => delta q a b + distance a b qs

/-- Only S05 separates the first pair. Only S00 or M09 separates the second. -/
theorem witnesses : ∀ i : Fin 6,
    delta (.s00,i) 0x03A3 0x05A5 = 0 ∧ delta (.m09,i) 0x03A3 0x05A5 = 0 ∧
    delta (.s05,i) 0x03A3 0x05A5 = 1 ∧ delta (.s00,i) 0x6009 0x9006 = 1 ∧
    delta (.m09,i) 0x6009 0x9006 = 1 ∧ delta (.s05,i) 0x6009 0x9006 = 0 := by
  decide

theorem splitCount (qs : List Slot) :
    distance 0x03A3 0x05A5 qs + distance 0x6009 0x9006 qs = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨r,i⟩ := q
    obtain ⟨a,b,c,d,e,f⟩ := witnesses i
    simp only [distance,List.length_cons]
    cases r <;> omega

theorem atLeastEight (qs : List Slot)
    (h : ∀ a b, a < 65536 → b < 65536 → a ≠ b → 4 ≤ distance a b qs) :
    8 ≤ qs.length := by
  have ha := h 0x03A3 0x05A5 (by decide) (by decide) (by decide)
  have hb := h 0x6009 0x9006 (by decide) (by decide) (by decide)
  rw [← splitCount qs]
  exact Nat.add_le_add ha hb

end Pair

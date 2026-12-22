import Std

/- Six synchronous readings on the open 4 × 2 × 2 block.
   A word is an unsigned 16-bit mask with bit 15 - (4*x + 2*y + z)
   at (x,y,z). The recovered word is the start of the observation run. -/
namespace Observation

/-- S00 uses the least nibble with the same archived slice symbol. -/
def digit (i : Nat) : Nat :=
  [0,1,2,3,2,3,6,7,2,9,3,11,3,13,14,15].getD i 0

def s00 (w : Nat) : Nat :=
  4096 * digit (w / 4096) + 256 * digit (w / 256 % 16)
  + 16 * digit (w / 16 % 16) + digit (w % 16)

/-- Downward closure is determined by the maximal occupied sites.
    Mark all strictly dominated sites, axis by axis, then remove them. -/
def m09 (w : Nat) : Nat :=
  let x := ((w <<< 4) ||| (w <<< 8) ||| (w <<< 12)) &&& 0xFFFF
  let y := ((w ||| x) &&& 0x3333) <<< 2
  let z := ((w ||| x ||| y) &&& 0x5555) <<< 1
  w &&& (0xFFFF ^^^ (x ||| y ||| z))

/-- The mask before each shift suppresses wraparound. -/
def step (w : Nat) : Nat :=
  (w >>> 4) ^^^ ((w &&& 0x0FFF) <<< 4)
  ^^^ ((w &&& 0xCCCC) >>> 2) ^^^ ((w &&& 0x3333) <<< 2)
  ^^^ ((w &&& 0xAAAA) >>> 1) ^^^ ((w &&& 0x5555) <<< 1)

def state (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => step (state x t)

def states (x : Nat) : List Nat := (List.range 6).map (state x)
def profile (x : Nat) := ((states x).map s00, (states x).map m09)

theorem orbit : states 0x033F = [0x033F,0x3C33,0x3F0C,0x033F,0x3C33,0x3F0C] := by
  decide

theorem readings : profile 0x033F =
    ([0x033F,0x3333,0x3F03,0x033F,0x3333,0x3F03],
     [0x0001,0x0001,0x0104,0x0001,0x0001,0x0104]) := by
  unfold profile
  rw [orbit]
  decide

def middle : List Nat := [3,5,10,12]
def pool : List Nat :=
  middle.bind fun u => middle.map fun v => 256*u + 16*v + 15

theorem sliceFacts (i : Nat) (h : i < 16) :
    digit i < 16 ∧ (digit i = 0 → i = 0) ∧ (digit i = 3 → i ∈ middle)
    ∧ (digit i = 15 → i = 15) := by
  have cert : (List.range 16).all (fun n => decide
      (digit n < 16 ∧ (digit n = 0 → n = 0) ∧ (digit n = 3 → n ∈ middle)
      ∧ (digit n = 15 → n = 15))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp cert i (List.mem_range.mpr h))

/-- Crucially this implication starts with any 16-bit input. -/
theorem covers (w : Nat) (hw : w < 65536) (hs : s00 w = 0x033F) : w ∈ pool := by
  obtain ⟨_,a0,_,_⟩ := sliceFacts (w/4096) (by omega)
  obtain ⟨b,_,b3,_⟩ := sliceFacts (w/256%16) (by omega)
  obtain ⟨c,_,c3,_⟩ := sliceFacts (w/16%16) (by omega)
  obtain ⟨d,_,_,df⟩ := sliceFacts (w%16) (by omega)
  unfold s00 at hs
  have ha := a0 (by omega)
  have hd := df (by omega)
  exact List.mem_bind.mpr ⟨_, b3 (by omega), List.mem_map.mpr ⟨_, c3 (by omega), by omega⟩⟩

theorem firstClass (w : Nat) (hw : w < 65536) : s00 w = 0x033F ↔ w ∈ pool := by
  have verify : pool.all (fun x => s00 x == 0x033F) = true := by decide
  exact ⟨covers w hw, fun h => (beq_iff_eq _ _).mp (List.all_eq_true.mp verify w h)⟩

def candidates (m2 m5 : Nat) : List Nat :=
  pool.filter fun x => (m09 (state x 2) == m2) && (m09 (state x 5) == m5)

/-- This decoder handles the initial S00 class 033F only. -/
def recover (s0 m2 m5 : Nat) : Option Nat :=
  if s0 = 0x033F then
    match candidates m2 m5 with
    | [x] => some x
    | _ => none
  else none

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem singleton : candidates 0x0104 0x0104 = [0x033F] := by decide

theorem return033F : recover 0x033F 0x0104 0x0104 = some 0x033F := by
  unfold recover
  rw [singleton]
  rfl

theorem unique (x : Nat) (hx : x < 65536) (hs : s00 x = 0x033F)
    (hm2 : m09 (state x 2) = 0x0104) (hm5 : m09 (state x 5) = 0x0104) :
    x = 0x033F := by
  have H : x ∈ candidates 0x0104 0x0104 :=
    List.mem_filter.mpr ⟨covers x hx hs, by simp only [hm2, hm5]; decide⟩
  rw [singleton] at H
  exact List.mem_singleton.mp H


/-- Slots 0 through 5 mean S00 at phases 0 through 5.
    Slots 6 through 11 mean M09 at the corresponding phases. -/
def slot (w i : Nat) : Nat :=
  if i < 6 then s00 (state w i) else m09 (state w (i-6))

def clashes (x : Nat) : List Nat :=
  (List.range 12).filter fun i => slot x i != slot 0x033F i

/-- Every distinct rival must be distinguished in at least one selected slot. -/
def pins (js : List Nat) : Prop :=
  ∀ x, x < 65536 → x ≠ 0x033F → ∃ j ∈ js, j ∈ clashes x

theorem rivals :
    clashes 0x0337 = [0,1,2,3,4,5] ∧
    clashes 0x053F = [8] ∧ clashes 0x035F = [11] := by decide

theorem essential {js : List Nat} (h : pins js) :
    (∃ i ∈ js, i < 6) ∧ 8 ∈ js ∧ 11 ∈ js := by
  obtain ⟨i,hi,wi⟩ := h 0x0337 (by decide) (by decide)
  obtain ⟨j,hj,wj⟩ := h 0x053F (by decide) (by decide)
  obtain ⟨k,hk,wk⟩ := h 0x035F (by decide) (by decide)
  rw [rivals.1] at wi
  rw [rivals.2.1, List.mem_singleton] at wj
  rw [rivals.2.2, List.mem_singleton] at wk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at wi
  exact ⟨⟨i,hi,by omega⟩, wj ▸ hj, wk ▸ hk⟩

theorem atLeastThree {js : List Nat} (h : pins js) : 3 ≤ js.length := by
  obtain ⟨⟨i,hi,lt⟩,a,b⟩ := essential h
  match js with
  | [] => contradiction
  | [_] | [_,_] =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi a b
    omega
  | _::_::_::_ => simp

theorem threeSuffice : pins [0,8,11] := by
  intro x hx ne
  by_cases a : s00 x = 0x033F
  · by_cases b : m09 (state x 2) = 0x0104
    · by_cases c : m09 (state x 5) = 0x0104
      · exact (ne (unique x hx a b c)).elim
      · exact ⟨11, by decide, List.mem_filter.mpr ⟨by decide,
          show (m09 (state x 5) != 0x0104) = true from (bne_iff_ne _ _).mpr c⟩⟩
    · exact ⟨8, by decide, List.mem_filter.mpr ⟨by decide,
        show (m09 (state x 2) != 0x0104) = true from (bne_iff_ne _ _).mpr b⟩⟩
  · exact ⟨0, by decide, List.mem_filter.mpr ⟨by decide,
      show (s00 x != 0x033F) = true from (bne_iff_ne _ _).mpr a⟩⟩

/-- Once S00 at phase 0 is known, check both rows at every phase below n. -/
def prefixes (n : Nat) : List Nat :=
  pool.filter fun x => (List.range n).all fun i =>
    (slot x i == slot 0x033F i) && (slot x (i+6) == slot 0x033F (i+6))

theorem prefixSizes : [1,2,3,4,5,6].map (fun n => (prefixes n).length) =
    [16,8,2,2,2,1] := by decide

theorem finalPair : prefixes 5 = [0x033F,0x035F] ∧ prefixes 6 = [0x033F] := by
  decide

end Observation

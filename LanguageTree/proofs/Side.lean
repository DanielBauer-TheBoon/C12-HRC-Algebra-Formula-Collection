import Std

/- Two-bit side fields in HRC-Q 015–017. Boolean false denotes the digit 0.
   A known erasure retains its slot and is represented by none. -/
namespace Side

abbrev Message := List (Option Bool)

/-- Positions 1 through 6 have labels 1, 2, 3, 4, 5, 0.
    Place data bits a and b at labels 3 and 5, most significant first.
    The parity checks at labels 1, 2, 4 therefore read a XOR b, a, b.
    Label 0 adds even overall parity, so its value is also a XOR b. -/
def encode (rank : Fin 4) : List Bool :=
  let a := rank.val.testBit 1
  let b := rank.val.testBit 0
  [Bool.xor a b, a, a, b, b, Bool.xor a b]

def ranks : List (Fin 4) := [0,1,2,3]

theorem codebook : ranks.map encode =
    [[false,false,false,false,false,false],
     [true, false,false,true, true, true ],
     [true, true, true, false,false,true ],
     [false,true, true, true, true, false]] := by decide

/-- XOR of active labels, followed by overall parity. -/
def syndrome : List (Nat × Bool) → Nat × Bool
  | [] => (0,false)
  | (_,false) :: rest => syndrome rest
  | (i,true) :: rest => (i ^^^ (syndrome rest).1, !(syndrome rest).2)

theorem checkBits : ∀ i : Fin 4,
    syndrome ([1,2,3,4,5,0].zip (encode i)) = (0,false) := by decide

def delta (a b : Bool) : Nat := if a = b then 0 else 1

/-- Hamming distance. Use on words of equal length. -/
def distance : List Bool → List Bool → Nat
  | a :: xs, b :: ys => delta a b + distance xs ys
  | _, _ => 0

theorem distanceFour : ∀ i j : Fin 4,
    i ≠ j → distance (encode i) (encode j) = 4 := by decide

def gaps : Message → Nat
  | [] => 0
  | none :: rest => 1 + gaps rest
  | some _ :: rest => gaps rest

/-- Count disagreements at visible positions. Check lengths separately. -/
def errors : List Bool → Message → Nat
  | _ :: xs, none :: rest => errors xs rest
  | a :: xs, some b :: rest => delta a b + errors xs rest
  | _, _ => 0

def fits (i : Fin 4) (m : Message) : Bool :=
  decide (m.length = 6 ∧ gaps m ≤ 1 ∧ errors (encode i) m ≤ 1)

def candidates (m : Message) : List (Fin 4) :=
  ranks.filter fun i => fits i m

/-- Return a rank only if exactly one candidate fits the declared budget. -/
def decode (m : Message) : Option Nat :=
  match candidates m with
  | [i] => some i.val
  | _ => none

/-- Each different position is either erased or disagrees with a visible bit
    of at least one of the two proposed words. -/
theorem budget (x y : List Bool) (m : Message)
    (hx : x.length = m.length) (hy : y.length = m.length) :
    distance x y ≤ errors x m + errors y m + gaps m := by
  induction x generalizing y m with
  | nil => cases y <;> simp [distance]
  | cons a xs ih =>
    cases m with
    | nil => simp at hx
    | cons h ms =>
      cases y with
      | nil => simp at hy
      | cons b ys =>
        have prev := ih ys ms (Nat.succ.inj hx) (Nat.succ.inj hy)
        cases h with
        | none =>
          have one : delta a b ≤ 1 := by unfold delta; split <;> decide
          simp only [distance, errors, gaps]
          omega
        | some c =>
          have tri : delta a b ≤ delta a c + delta b c := by
            cases a <;> cases b <;> cases c <;> decide
          simp only [distance, errors, gaps]
          omega

theorem unique {i j : Fin 4} {m : Message} (hi : fits i m = true)
    (hj : fits j m = true) : i = j := by
  by_cases equal : i = j
  · exact equal
  · unfold fits at hi hj
    obtain ⟨len, holes, left⟩ := of_decide_eq_true hi
    have right := (of_decide_eq_true hj).2.2
    have gap := budget (encode i) (encode j) m len.symm len.symm
    rw [distanceFour i j equal] at gap
    omega

/-- Covers all four ranks and all possible placements of zero or one erasure
    together with zero or one visible substitution. -/
theorem recover (i : Fin 4) (m : Message) (len : m.length = 6)
    (holes : gaps m ≤ 1) (bad : errors (encode i) m ≤ 1) :
    decode m = some i.val := by
  have fit : fits i m = true := decide_eq_true ⟨len,holes,bad⟩
  have eq : candidates m = ranks.filter (fun j => decide (j = i)) := by
    apply List.filter_congr
    intro j _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact ⟨fun h => unique h fit, fun h => h.symm ▸ fit⟩
  have single : ∀ r : Fin 4, ranks.filter (fun j => decide (j = r)) = [r] := by decide
  unfold decode
  rw [eq, single i]

/-- This decoder keeps a budget of one possible visible error.
    If no visible error is allowed, a different decoder can fill more gaps. -/
theorem twoGaps (m : Message) (h : 2 ≤ gaps m) : decode m = none := by
  have empty : candidates m = ranks.filter (fun _ => false) := by
    apply List.filter_congr
    intro i _
    have more : ¬ gaps m ≤ 1 := by omega
    simp [fits, more]
  unfold decode
  rw [empty]
  rfl

/-- Number the slots from 1. A zero index means no event. -/
def disturb (r : Fin 4) (erase flip : Nat) : Message :=
  (encode r).zipWith (fun b n =>
    if n = erase then none else some (if n = flip then !b else b)) [1,2,3,4,5,6]

/-- Each rank has 43 placements. They include the intact word,
    6 pure erasures, 6 pure flips and 30 mixed placements. -/
def placements : List (Nat × Nat) :=
  (List.range 7).bind fun g => ((List.range 7).filter fun f =>
    g == 0 || g != f).map (fun f => (g,f))

theorem placementCount : placements.length = 43 := by decide

set_option maxHeartbeats 1000000 in
theorem allPlacements : ∀ i : Fin 4,
    placements.all (fun p => decode (disturb i p.1 p.2) == some i.val) = true := by
  decide

/-- The selected rank is 01. Erase position 1 and toggle position 6. -/
def received : Message :=
  [none,some false,some false,some true,some true,some false]

theorem bookEncoding : encode 1 = [true,false,false,true,true,true] := by decide

theorem bookDamage : disturb 1 1 6 = received := by decide

theorem bookDistances : ranks.map (fun r => errors (encode r) received)
    = [2,1,5,2] := by decide

theorem bookReturn : decode received = some 1 :=
  recover 1 received (by decide) (by decide) (by decide)

/-- With an intact frame, two flips are outside the correction budget.
    For the displayed pattern, no rank lies within one error. -/
theorem doubleFlip :
    decode [some true,some false,some false,some true,some false,some false] =
      none := by decide

/-- Starting from rank 00, flip positions 1, 4 and 5.
    The received word is then only one bit away from rank 01. -/
theorem tripleFlip :
    decode [some true,some false,some false,some true,some true,some false] =
      some 1 := by decide

end Side

import Std

/- The original of interest is an ordered list of terms, with term names
   and parentheses forgotten. The printed order of the four rows is part
   of this particular codec. A numeric side value occupies two bits. -/
namespace Trace

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def target : Nat := 0x033F

/-- The nonzero keys of the 015 NAMES table, in ascending order. -/
def vocabulary : List Nat := [
  0x000F, 0x0033, 0x0055, 0x0069, 0x0096, 0x00AA, 0x00CC, 0x00F0,
  0x00FF, 0x0330, 0x0550, 0x0690, 0x0960, 0x0AA0, 0x0CC0, 0x0F00,
  0x0F0F, 0x0FF0, 0x0FFF, 0x1111, 0x1717, 0x17E8, 0x1B1B, 0x1BE4,
  0x1D1D, 0x1DE2, 0x1E1E, 0x1EE1, 0x2222, 0x2727, 0x27D8, 0x2B2B,
  0x2BD4, 0x2D2D, 0x2DD2, 0x2E2E, 0x2ED1, 0x3300, 0x3333, 0x33CC,
  0x3535, 0x35CA, 0x3636, 0x36C9, 0x3939, 0x39C6, 0x3A3A, 0x3AC5,
  0x3C3C, 0x3CC3, 0x4444, 0x4747, 0x47B8, 0x4B4B, 0x4BB4, 0x4D4D,
  0x4DB2, 0x4E4E, 0x4EB1, 0x5353, 0x53AC, 0x5500, 0x5555, 0x55AA,
  0x5656, 0x56A9, 0x5959, 0x59A6, 0x5A5A, 0x5AA5, 0x5C5C, 0x5CA3,
  0x6363, 0x639C, 0x6565, 0x659A, 0x6666, 0x6669, 0x6696, 0x6699,
  0x6900, 0x6966, 0x6969, 0x6996, 0x6999, 0x6A6A, 0x6A95, 0x6C6C,
  0x6C93, 0x7171, 0x718E, 0x7272, 0x728D, 0x7474, 0x748B, 0x7777,
  0x7878, 0x7887, 0x8778, 0x8787, 0x8888, 0x8B74, 0x8B8B, 0x8D72,
  0x8D8D, 0x8E71, 0x8E8E, 0x936C, 0x9393, 0x956A, 0x9595, 0x9600,
  0x9666, 0x9669, 0x9696, 0x9699, 0x9966, 0x9969, 0x9996, 0x9999,
  0x9A65, 0x9A9A, 0x9C63, 0x9C9C, 0xA35C, 0xA3A3, 0xA55A, 0xA5A5,
  0xA659, 0xA6A6, 0xA956, 0xA9A9, 0xAA00, 0xAA55, 0xAAAA, 0xAC53,
  0xACAC, 0xB14E, 0xB1B1, 0xB24D, 0xB2B2, 0xB44B, 0xB4B4, 0xB847,
  0xB8B8, 0xBBBB, 0xC33C, 0xC3C3, 0xC53A, 0xC5C5, 0xC639, 0xC6C6,
  0xC936, 0xC9C9, 0xCA35, 0xCACA, 0xCC00, 0xCC33, 0xCCCC, 0xD12E,
  0xD1D1, 0xD22D, 0xD2D2, 0xD42B, 0xD4D4, 0xD827, 0xD8D8, 0xDDDD,
  0xE11E, 0xE1E1, 0xE21D, 0xE2E2, 0xE41B, 0xE4E4, 0xE817, 0xE8E8,
  0xEEEE, 0xF000, 0xF00F, 0xF0F0, 0xF0FF, 0xFF00, 0xFF0F, 0xFFF0,
  0xFFFF]

theorem size : vocabulary.length = 185 := by decide

theorem distinct : vocabulary.Nodup := by decide

theorem words : vocabulary.all (fun a => decide (0 < a ∧ a < 65536)) = true := by decide

theorem singleImpossible : target ∉ vocabulary := by decide

/-- For a given first term a there is exactly one possible second term. -/
theorem cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

def Valid (p : Nat × Nat) : Prop :=
  p.1 ∈ vocabulary ∧ p.2 ∈ vocabulary ∧ p.1 ^^^ p.2 = target

def candidates : List (Nat × Nat) :=
  (vocabulary.filter fun a => vocabulary.any (fun b => b == (a ^^^ target))).map
    (fun a => (a, a ^^^ target))

theorem exhaustive (p : Nat × Nat) : p ∈ candidates ↔ Valid p := by
  obtain ⟨x,y⟩ := p
  unfold candidates Valid
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,eq⟩
    rw [List.mem_filter,List.any_eq_true] at ha
    obtain ⟨ha,b,hb,h⟩ := ha
    have e : b = a ^^^ target := (beq_iff_eq _ _).mp h
    rw [← eq]
    exact ⟨ha,e ▸ hb,cancel _ _⟩
  · rintro ⟨hx,hy,h⟩
    have e : x ^^^ target = y := by
      change x ^^^ y = target at h
      rw [← h,cancel]
    refine ⟨x,?_,by rw [e]⟩
    rw [List.mem_filter,List.any_eq_true]
    exact ⟨hx,y,hy,(beq_iff_eq _ _).mpr e.symm⟩

/-- Each row's index, starting at zero, is its two-bit rank. -/
def rows : List (Nat × Nat) :=
  [(0x000F,0x0330), (0x0330,0x000F), (0x0CC0,0x0FFF), (0x0FFF,0x0CC0)]

theorem exactFour : candidates = rows := by decide

theorem rowIff (p : Nat × Nat) : p ∈ rows ↔ Valid p := by
  rw [← exactFour,exhaustive]

def undo (side : Nat) : Option (Nat × Nat) :=
  rows.get? side

def rank (p : Nat × Nat) : Option Nat :=
  if p = (0x000F,0x0330) then some 0
  else if p = (0x0330,0x000F) then some 1
  else if p = (0x0CC0,0x0FFF) then some 2
  else if p = (0x0FFF,0x0CC0) then some 3
  else none

theorem example033F :
    0x0330 ^^^ 0x000F = target ∧
    rank (0x0330,0x000F) = some 1 ∧
    undo 1 = some (0x0330,0x000F) := by decide

/-- The value of an empty history is zero. -/
def value : List Nat → Nat
  | [] => 0
  | x :: xs => x ^^^ value xs

theorem single (x : Nat) : value [x] = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [value,Nat.testBit_xor,Nat.zero_testBit]
  cases x.testBit i <;> rfl

theorem shortest (xs : List Nat) (legal : ∀ x ∈ xs, x ∈ vocabulary)
    (out : value xs = target) : 2 ≤ xs.length := by
  match xs with
  | [] => exact False.elim ((by decide : value [] ≠ target) out)
  | [x] =>
    rw [single] at out
    exact False.elim (singleImpossible (out ▸ legal x (by simp)))
  | _::_::xs => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem attained :
    (∀ x ∈ [0x0330,0x000F], x ∈ vocabulary) ∧
    value [0x0330,0x000F] = target := by
  have h := (rowIff (0x0330,0x000F)).mp (by decide)
  refine ⟨?_,by decide⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact h.1
  · exact h.2.1

theorem twoTerm (a b : Nat) :
    (a,b) ∈ rows ↔ (∀ x ∈ [a,b], x ∈ vocabulary) ∧ value [a,b] = target := by
  rw [rowIff,value,single]
  simp [Valid,and_assoc]

theorem roundTrip (p : Nat × Nat) (h : Valid p) :
    (rank p).bind undo = some p := by
  have m := (rowIff p).mpr h
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> decide

theorem rejection (p : Nat × Nat) : rank p = none ↔ ¬ Valid p := by
  constructor
  · intro r legal
    have h := roundTrip p legal
    rw [r] at h
    contradiction
  · intro bad
    have h : p ∉ rows := fun e => bad ((rowIff p).mp e)
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
    unfold rank
    split
    · exact False.elim (h (.inl (by assumption)))
    split
    · exact False.elim (h (.inr (.inl (by assumption))))
    split
    · exact False.elim (h (.inr (.inr (.inl (by assumption)))))
    split
    · exact False.elim (h (.inr (.inr (.inr (by assumption)))))
    rfl

theorem validSide (n : Nat) : undo n = none ↔ 4 ≤ n := by
  exact List.get?_eq_none

theorem readBack (n : Nat) (p : Nat × Nat) (h : undo n = some p) :
    Valid p ∧ rank p = some n := by
  have hp := (rowIff p).mp (List.mem_iff_get?.mpr ⟨n,h⟩)
  have hn : n < 4 := Nat.lt_of_not_ge (fun e => by
    have q := (validSide n).mpr e
    rw [h] at q
    contradiction)
  have u : ∀ i : Fin 4, (undo i.val).bind rank = some i.val := by decide
  have r : (undo n).bind rank = some n := u ⟨n,hn⟩
  rw [h] at r
  exact ⟨hp,r⟩

theorem unique (p q : Nat × Nat) (hp : Valid p) (hq : Valid q)
    (h : rank p = rank q) : p = q := by
  have a := roundTrip p hp
  rw [h,roundTrip q hq] at a
  exact (Option.some.inj a).symm

theorem twoBits (p : Nat × Nat) (hp : Valid p) :
    ∃ n, n < 2 ^ 2 ∧ rank p = some n ∧ undo n = some p := by
  have h := roundTrip p hp
  cases e : rank p with
  | none => rw [e] at h; contradiction
  | some n =>
    rw [e] at h
    have h' : undo n = some p := h
    have hn : n < 4 := Nat.lt_of_not_ge (fun e => by
      have q := (validSide n).mpr e
      rw [h'] at q
      contradiction)
    exact ⟨n,hn,rfl,h'⟩

/-- Even three of the four histories rule out a one-bit field. -/
theorem minimumBits (b : Nat) (send : Nat × Nat → Nat)
    (receive : Nat → Option (Nat × Nat))
    (fits : ∀ p, Valid p → send p < 2 ^ b)
    (correct : ∀ p, Valid p → receive (send p) = some p) : 2 ≤ b := by
  have inj (p q : Nat × Nat) (up : p ∈ rows) (uq : q ∈ rows)
      (ne : p ≠ q) : send p ≠ send q := by
    intro eq
    have a := correct p ((rowIff p).mp up)
    rw [eq,correct q ((rowIff q).mp uq)] at a
    exact ne (Option.some.inj a).symm
  have ab := inj (0x000F,0x0330) (0x0330,0x000F) (by decide) (by decide) (by decide)
  have ac := inj (0x000F,0x0330) (0x0CC0,0x0FFF) (by decide) (by decide) (by decide)
  have bc := inj (0x0330,0x000F) (0x0CC0,0x0FFF) (by decide) (by decide) (by decide)
  have a := fits (0x000F,0x0330) ((rowIff _).mp (by decide))
  have b' := fits (0x0330,0x000F) ((rowIff _).mp (by decide))
  have c := fits (0x0CC0,0x0FFF) ((rowIff _).mp (by decide))
  by_cases small : b ≤ 1
  · have u : 2 ^ b ≤ 2 := Nat.pow_le_pow_right (by decide) small
    omega
  · omega

end Trace

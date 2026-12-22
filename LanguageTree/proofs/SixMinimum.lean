import PhaseCheck

/- Fixed slots may be selected in any order, with repeats allowed.
   Slots 0..5 denote S00, slots 6..11 M09. The bound also applies to
   any projection of the readings in the selected slots. -/
namespace SixMinimum
open Observation
set_option maxHeartbeats 3000000

def Works (js : List Nat) (b : Nat) : Prop :=
  ∃ tag : Nat → Fin (2^b), ∃ read : List Nat → Fin (2^b) → Option Nat,
    ∀ w < 65536, read (js.map (slot w)) (tag w) = some w

abbrev cert (miss : List Nat) (x : Nat) (xs : List Nat) : Prop :=
  4 < xs.length ∧ xs.Nodup ∧ xs.all (fun w => decide (w < 65536) &&
    (List.range 12).all (fun i => decide (i ∈ miss) || slot w i == slot x i)) = true

theorem hit (js : List Nat) (b : Nat) (valid : ∀ i ∈ js, i < 12)
    (ok : Works js b) (hb : b ≤ 2) (miss : List Nat) (x : Nat) (xs : List Nat)
    (pass : cert miss x xs) : ∃ i ∈ js, i ∈ miss := by
  refine Decidable.byContradiction ?_
  intro none
  obtain ⟨tag,read,law⟩ := ok
  have cap : xs.length ≤ 2^b := by
    apply Rang.noetig pass.2.1 tag (read (js.map (slot x)))
    intro w hw
    have result := List.all_eq_true.mp pass.2.2 w hw
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
      beq_iff_eq] at result
    have eq : js.map (slot w) = js.map (slot x) := by
      apply List.map_congr_left
      intro i hi
      have q := result.2 i (List.mem_range.mpr (valid i hi))
      exact q.resolve_left (fun hm => none ⟨i,hi,hm⟩)
    rw [← eq]
    exact law w result.1
  exact Nat.not_lt_of_ge (Nat.le_trans cap (Nat.pow_le_pow_right (by decide : 0 < 2) hb)) pass.1

theorem select (x y z : Nat) (js : List Nat)
    (xy : ∃ i ∈ js, i ∈ [x,y]) (xz : ∃ i ∈ js, i ∈ [x,z])
    (yz : ∃ i ∈ js, i ∈ [y,z]) :
    ∃ i ∈ js, ∃ j ∈ js, (i=x ∧ j=y) ∨ (i=x ∧ j=z) ∨ (i=y ∧ j=z) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at xy xz yz
  by_cases hx : x ∈ js
  · rcases yz with ⟨j,hj,h|h⟩
    · exact ⟨x,hx,j,hj,.inl ⟨rfl,h⟩⟩
    · exact ⟨x,hx,j,hj,.inr (.inl ⟨rfl,h⟩)⟩
  · obtain ⟨i,hi,u⟩ := xy
    obtain ⟨j,hj,v⟩ := xz
    exact ⟨i,hi,j,hj,.inr (.inr ⟨u.resolve_left (fun h => hx (h ▸ hi)),
      v.resolve_left (fun h => hx (h ▸ hj))⟩)⟩

theorem fits (xs js : List Nat) (nd : xs.Nodup) (sub : ∀ i ∈ xs, i ∈ js) :
    xs.length ≤ js.length := by
  have hm (i : Fin xs.length) := sub (xs.get i) (List.get_mem xs i.val i.isLt)
  let f : Fin xs.length → Fin js.length := fun i =>
    ⟨Rang.stelle (xs.get i) js,Rang.bereich (hm i)⟩
  apply Bit.kapazitaet f
  intro i j h
  have he : Rang.stelle (xs.get i) js = Rang.stelle (xs.get j) js := congrArg Fin.val h
  have eq : xs.get i = xs.get j := by
    have r := Rang.eintragen (hm i)
    rw [he,Rang.eintragen (hm j)] at r
    exact Option.some.inj r.symm
  have pos (k : Fin xs.length) : Rang.stelle (xs.get k) xs = k.val :=
    Rang.auslesen nd (List.get?_eq_get k.isLt)
  exact Fin.ext ((pos i).symm.trans ((congrArg (fun w => Rang.stelle w xs) eq).trans (pos j)))

theorem minimum (js : List Nat) (b : Nat) (valid : ∀ i ∈ js, i < 12)
    (ok : Works js b) (hb : b ≤ 2) : 6 ≤ js.length := by
  have need := hit js b valid ok hb
  obtain ⟨s,hs,es⟩ := need [0,2,4] 0x3767 [0x3767,0x3B9B,0x3D9D,0x5767,0x5B9B] (by decide)
  obtain ⟨t,ht,et⟩ := need [1,3,5] 0x0325 [0x0325,0x0345,0x0385,0x0523,0x0543] (by decide)
  obtain ⟨a,ha,c,hc,ac⟩ := select 6 8 10 js
    (need _ 0x90A3 [0x90A3,0x90A5,0x90AA,0x90AC,0x90C3] (by decide))
    (need _ 0x3393 [0x3393,0x3595,0x3A9A,0x3C9C,0x5393] (by decide))
    (need _ 0xA350 [0xA350,0xA550,0xAA50,0xAC50,0xC330] (by decide))
  obtain ⟨d,hd,e,he,de⟩ := select 7 9 11 js
    (need _ 0x30A3 [0x30A3,0x30A5,0x50C3,0x50C5,0xA033] (by decide))
    (need _ 0x0335 [0x0335,0x0355,0x03A5,0x03C5,0x0533] (by decide))
    (need _ 0x3300 [0x3300,0x3500,0x5300,0x5500,0xA300] (by decide))
  apply fits [s,t,a,c,d,e] js
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at es et
    rcases es with rfl | rfl | rfl <;> rcases et with rfl | rfl | rfl <;>
      rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases de with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
end SixMinimum

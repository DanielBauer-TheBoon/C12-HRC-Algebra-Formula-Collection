import Std

/- Spaltensyndrom des verkürzten erweiterten Hammingcodes.
   Stellen sind nullbasiert. Die letzte Stelle trägt das Label 0.
   Jeder Fehlervektor wird durch die Liste seiner betroffenen Labels
   beschrieben. Die zweite Komponente ist die Gesamtparität. -/
namespace Pruefbit

variable {n : Nat}
def label (i : Fin n) : Nat := if i.val + 1 < n then i.val + 1 else 0
def stelle (n j : Nat) : Nat := if j = 0 then n - 1 else j - 1

theorem position (i : Fin n) : stelle n (label i) = i.val := by
  unfold stelle label
  by_cases h : i.val + 1 < n
  · rw [if_pos h,if_neg (Nat.succ_ne_zero _)]
    rfl
  · have eq := Nat.le_antisymm (Nat.succ_le_of_lt i.isLt) (Nat.le_of_not_gt h)
    rw [if_neg h,if_pos rfl]
    exact congrArg (fun z => z - 1) eq.symm

theorem verschieden (i j : Fin n) (h : label i = label j) : i = j :=
  Fin.ext ((position i).symm.trans ((congrArg (stelle n) h).trans (position j)))

def syndrom : List Nat → Nat × Bool
  | [] => (0,false)
  | j :: l => (j ^^^ (syndrom l).1, !(syndrom l).2)

theorem einzeln (j : Nat) : syndrom [j] = (j,true) := by
  refine Prod.ext ?_ rfl
  change j ^^^ 0 = j
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.zero_testBit]
  cases j.testBit i <;> rfl

theorem fehlerstelle (i : Fin n) :
    stelle n (syndrom [label i]).1 = i.val := by
  rw [einzeln]
  exact position i

theorem paar (x y : Nat) (ne : x ≠ y) : syndrom [x,y] ≠ (0,false) := by
  intro h
  rw [syndrom,einzeln] at h
  have e : x ^^^ y = 0 := congrArg Prod.fst h
  apply ne
  apply Nat.eq_of_testBit_eq
  intro i
  have t := congrArg (fun z : Nat => z.testBit i) e
  change (x ^^^ y).testBit i = Nat.testBit 0 i at t
  rw [Nat.testBit_xor,Nat.zero_testBit] at t
  cases a : x.testBit i <;> cases b : y.testBit i <;> first | rfl | rw [a,b] at t; cases t

theorem bisDrei (l : List (Fin n)) (versch : l.Nodup)
    (lo : 1 ≤ l.length) (hi : l.length ≤ 3) : syndrom (l.map label) ≠ (0,false) := by
  match l with
  | [] => exact (Nat.not_succ_le_self 0 lo).elim
  | [_] => intro h; have bad : true = false := congrArg Prod.snd h; cases bad
  | [i,j] =>
    apply paar
    intro e
    have ij := verschieden i j e
    exact (List.nodup_cons.mp versch).1 (ij.symm ▸ List.Mem.head [])
  | [_,_,_] => intro h; have bad : true = false := congrArg Prod.snd h; cases bad
  | _::_::_::_::_ =>
    exact (Nat.not_succ_le_self 3
      (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))) hi)).elim

theorem vier : syndrom [0,1,2,3] = (0,false) ∧ syndrom [1,2,3,0] = (0,false) :=
  ⟨rfl,rfl⟩

theorem grenze (h : 4 ≤ n) :
    ∃ l : List (Fin n), l.Nodup ∧ l.length = 4 ∧
      l.map label = [1,2,3,0] ∧ syndrom (l.map label) = (0,false) := by
  have a : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 4) h
  have b : 1 < n := Nat.lt_of_lt_of_le (by decide : 1 < 4) h
  have c : 2 < n := Nat.lt_of_lt_of_le (by decide : 2 < 4) h
  have d : 3 < n := h
  let l : List (Fin n) := [⟨0,a⟩,⟨1,b⟩,⟨2,c⟩,⟨n-1,Nat.sub_lt a (by decide)⟩]
  have z : ¬ n - 1 + 1 < n := by
    rw [Nat.sub_add_cancel a]
    exact Nat.lt_irrefl n
  have eq : l.map label = [1,2,3,0] := by
    change [if 1 < n then 1 else 0,if 2 < n then 2 else 0,
            if 3 < n then 3 else 0,if n-1+1 < n then n-1+1 else 0] = _
    rw [if_pos b,if_pos c,if_pos d,if_neg z]
  have u : (l.map label).Nodup := by rw [eq]; decide
  refine ⟨l,List.Pairwise.of_map label (fun _ _ ne e => ne (congrArg label e)) u,rfl,eq,?_⟩
  rw [eq]
  exact vier.2

/-- Ein Dreifachfehler kann wie ein Einzelfehler aussehen. -/
theorem verwechslung : syndrom [1,2,3] = syndrom [0] := rfl

end Pruefbit

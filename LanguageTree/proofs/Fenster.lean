import Std
namespace Fenster
abbrev Zeile := Nat × Nat × Nat
abbrev Plan := Zeile × Zeile × Zeile
def A (x : Int) : Nat → Int
| 0 => x
| n+1 => 3 - 2*A x n
def B (x : Int) : Nat → Int
| 0 => x
| n+1 => 3*B x n - 1
def K (p : Plan) (i : Nat) : Int :=
  let x : Int := ↑(i / 2)
  let y : Int := ↑(i % 2)
  let z := 12-x-y
  let ((_,r,s),(_,_,t),(_,u,v)) := p
  3*(B y s - 2 * B z t + 4 * A z u - 2 * B x v) - 2 * A x r
def breite (p : Plan) : Nat :=
  let ((a,b,c),(d,e,f),(g,h,i)) := p
  max (a+f+h) (max (b+d+i) (c+e+g))
def varianten : List Zeile := [(1,2,4),(1,4,2),(2,1,4),(2,4,1),(4,1,2),(4,2,1)]
def dreier (s : List α) : List (α × α × α) :=
  s.bind fun i => s.bind fun j => s.map fun k => (i,j,k)
def fest (m : Nat) : List Plan := (dreier (List.range m)).map fun r => (r,r,r)
def misch : List Plan := dreier varianten
def klein : List Plan := (fest 8 ++ misch).filter (fun p => breite p ≤ 7)
def p0 : Plan := ((0,0,1),(0,0,1),(0,0,1))
def p1 : Plan := ((4,1,2),(4,1,2),(4,2,1))
theorem grenze : breite p0 = 1 ∧ breite p1 = 8 ∧ K p0 0 = -63 ∧ K p1 1 = -63 := by decide
theorem keinLeser (f : Int → Nat) : ¬ (f (K p0 0) = 0 ∧ f (K p1 1) = 1) := by
  obtain ⟨_,_,a,b⟩ := grenze
  rw [a,b]
  omega
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem umfang : klein.length = 132 := by decide
-- Only for values produced by klein. Outside the table use exact membership validation.
def lesen (x : Int) : Nat := (if x < -1146 then (if x < -4949 then (if x < -14454 then (if x < -42533 then (if x < -49442 then (if x < -127826 then (if x < -147483 then 2 else 0) else (if x < -127812 then 3 else (if x < -49470 then 1 else 0))) else (if x < -49068 then (if x < -49082 then 2 else 2) else (if x < -42885 then 0 else (if x < -42857 then 1 else 3)))) else (if x < -16277 then (if x < -17214 then (if x < -42519 then 3 else 1) else (if x < -16665 then 0 else (if x < -16637 then 0 else 2))) else (if x < -15861 then (if x < -16263 then 2 else (if x < -15917 then 0 else 2)) else (if x < -15669 then 0 else (if x < -15422 then 1 else 2))))) else (if x < -5730 then (if x < -13778 then (if x < -14102 then (if x < -14426 then 1 else 3) else (if x < -14088 then 3 else (if x < -13877 then 1 else 3))) else (if x < -6534 then (if x < -13722 then 3 else 1) else (if x < -6422 then 0 else (if x < -5793 then 2 else 0)))) else (if x < -5342 then (if x < -5702 then (if x < -5709 then 0 else 1) else (if x < -5597 then 2 else (if x < -5369 then 3 else 2))) else (if x < -5028 then (if x < -5328 then 2 else (if x < -5274 then 0 else 1)) else (if x < -4982 then 0 else (if x < -4977 then 2 else 1)))))) else (if x < -3509 then (if x < -4425 then (if x < -4625 then (if x < -4890 then (if x < -4926 then 3 else 0) else (if x < -4850 then 0 else (if x < -4640 then 3 else 2))) else (if x < -4563 then (if x < -4611 then 3 else 1) else (if x < -4485 then 1 else (if x < -4442 then 0 else 2)))) else (if x < -4074 then (if x < -4301 then (if x < -4350 then 1 else 0) else (if x < -4245 then 3 else (if x < -4175 then 1 else 3))) else (if x < -3957 then (if x < -4037 then 1 else (if x < -3977 then 2 else 3)) else (if x < -3902 then 1 else (if x < -3626 then 2 else 3))))) else (if x < -1683 then (if x < -2085 then (if x < -2777 then (if x < -2889 then 3 else 0) else (if x < -2550 then 2 else (if x < -2438 then 1 else 3))) else (if x < -1818 then (if x < -2057 then 0 else 2) else (if x < -1790 then 1 else (if x < -1697 then 3 else 2)))) else (if x < -1452 then (if x < -1562 then (if x < -1674 then 0 else 0) else (if x < -1497 then 2 else (if x < -1466 then 1 else 3))) else (if x < -1281 then (if x < -1385 then 1 else (if x < -1337 then 3 else 2)) else (if x < -1269 then 0 else (if x < -1157 then 0 else 2))))))) else (if x < 103 then (if x < -413 then (if x < -870 then (if x < -1034 then (if x < -1134 then (if x < -1142 then 1 else 3) else (if x < -1086 then 0 else (if x < -1049 then 1 else 2))) else (if x < -1022 then (if x < -1029 then 3 else 1) else (if x < -962 then 2 else (if x < -917 then 3 else 3)))) else (if x < -546 then (if x < -765 then (if x < -842 then 0 else 2) else (if x < -737 then 1 else (if x < -633 then 3 else 0))) else (if x < -465 then (if x < -482 then 1 else (if x < -468 then 2 else 0)) else (if x < -437 then 0 else (if x < -414 then 2 else 1))))) else (if x < -66 then (if x < -297 then (if x < -386 then (if x < -399 then 3 else 1) else (if x < -330 then 3 else (if x < -302 then 0 else 2))) else (if x < -122 then (if x < -269 then 1 else 3) else (if x < -89 then 2 else (if x < -77 then 3 else 2)))) else (if x < 37 then (if x < -62 then (if x < -63 then 0 else 0) else (if x < -48 then 3 else (if x < -33 then 1 else 1))) else (if x < 58 then (if x < 40 then 3 else (if x < 55 then 2 else 3)) else (if x < 69 then 2 else (if x < 72 then 1 else 0)))))) else (if x < 1542 then (if x < 435 then (if x < 327 then (if x < 262 then (if x < 154 then 2 else 3) else (if x < 283 then 3 else (if x < 318 then 2 else 1))) else (if x < 378 then (if x < 339 then 0 else 0) else (if x < 379 then 1 else (if x < 418 then 3 else 2)))) else (if x < 1228 then (if x < 549 then (if x < 474 then 1 else 0) else (if x < 552 then 1 else (if x < 1207 then 0 else 3))) else (if x < 1392 then (if x < 1318 then 2 else (if x < 1333 then 2 else 3)) else (if x < 1431 then 0 else (if x < 1497 then 1 else 1))))) else (if x < 1899 then (if x < 1723 then (if x < 1588 then (if x < 1558 then 0 else 3) else (if x < 1657 then 2 else (if x < 1675 then 3 else 3))) else (if x < 1812 then (if x < 1782 then 2 else 1) else (if x < 1858 then 0 else (if x < 1881 then 2 else 1)))) else (if x < 7483 then (if x < 2082 then (if x < 1947 then 1 else 0) else (if x < 6742 then 0 else (if x < 6859 then 3 else 3))) else (if x < 7755 then (if x < 7618 then 2 else (if x < 7638 then 2 else 1)) else (if x < 8379 then 1 else (if x < 8514 then 0 else 0))))))))
def passt (p : Plan) : Bool := [0,1,2,3].all fun i => lesen (K p i) == i
theorem alle : klein.all passt = true := by decide
theorem rueck (p : Plan) (hp : p ∈ klein) (i : Nat) (hi : i < 4) :
    lesen (K p i) = i := by
  have h := List.all_eq_true.mp alle p hp
  have hh : i ∈ [0,1,2,3] := by simp; omega
  unfold passt at h
  exact (beq_iff_eq _ _).mp (List.all_eq_true.mp h i hh)
theorem getrennt {p q : Plan} (hp : p ∈ klein) (hq : q ∈ klein)
    (i j : Nat) (hi : i < 4) (hj : j < 4) (h : K p i = K q j) : i = j := by
  calc
    i = lesen (K p i) := (rueck p hp i hi).symm
    _ = lesen (K q j) := by rw [h]
    _ = j := rueck q hq j hj
end Fenster

import Formelwerk.Basis
namespace Werk
def quad (a b : Q) := (mul (q 2) (add a b), mul a b)
theorem G01_01 : dif (quad (q 3 2) (q 2)).1 (q 7)=0 ∧ dif (quad (q 3 2) (q 2)).2 (q 3)=0 ∧ dif (quad (q 2) (q 2)).2 (q 4)=0 := by decide
theorem G01_02 : dif (add (sq (q 3)) (sq (q 4))) (q 25)=0 ∧ dif (half (mul (q 3) (q 4))) (q 6)=0 ∧ dif (add (sq (q 1)) (sq (q 1))) (q 2)=0 := by decide
theorem G01_03 : dif (half (q (cross (4,0) (1,3)))) (q 6)=0 ∧ 3*(2:Nat)^4=16*3 := by decide
theorem G01_04 : cross (4,0) (1,3)=12 ∧ dif (half (mul (add (q 4) (q 2)) (q 3))) (q 9)=0 := by decide
theorem G01_05 : (List.range 12).map edge2=[10,8,10,10,8,10,10,8,10,10,8,10] ∧ dif (sub disc (q 3)) (q (-1) 9)=0 := by decide
theorem G01_06 : (List.range 12).map detK=[18,16,18,18,16,18,18,16,18,18,16,18] ∧ dif disc (q 26 9)=0 := by decide
def affineDet (a b:Int) (p s:P) := cross (a*p.1,b*p.2) (a*s.1,b*s.2)
theorem G01_07 (a b:Int) (p s:P) : affineDet a b p s=a*b*cross p s := by
  simp only [affineDet,cross,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
theorem G02_01 : dif (mul (q 2) (sq (q 2))) (q 8)=0 ∧ dif (mul (q 6) (sq (q 2))) (q 24)=0 ∧ dif (mul (q 3) (sq (q 2))) (q 12)=0 := by decide
theorem G02_02 : dif (mul (mul (q 2) (q 3)) (q 4)) (q 24)=0 ∧ 2*(2*3+3*4+2*4:Nat)=52 ∧ (2:Nat)^2+3^2+4^2=29 := by decide
theorem G02_03 : dif (mul disc (q 3)) (q 26 3)=0 ∧ dif (mul (sub disc (q 3)) (q 3)) (q (-1) 3)=0 := by decide
theorem G02_04 : dif (mul disc (q 2)) (q 52 9)=0 ∧ dif (mul (q 2) disc) (q 52 9)=0 := by decide
theorem G02_05 : dif (third (mul (sq (q 2)) (q 3))) (q 4)=0 ∧ dif (third (mul disc (q 3))) disc=0 := by decide
def frustum (r s h:Q) := third (mul (mul disc h) (add (add (sq r) (mul r s)) (sq s)))
theorem G02_06 : dif (frustum (q 2) (q 1) (q 3)) (q 182 9)=0 ∧ dif (frustum (q 1) (q 0) (q 3)) disc=0 := by decide
def ball (r:Q) := third (mul (mul (q 4) disc) (mul (sq r) r))
theorem G02_07 : dif (ball (q 1)) (q 104 27)=0 ∧ dif (sub (ball (q 2)) (ball (q 1))) (q 728 27)=0 ∧ dif (mul (q 4) disc) (q 104 9)=0 := by decide
def det3 (a b c : Int × Int × Int) :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1)-a.2.1*(b.1*c.2.2-b.2.2*c.1)+a.2.2*(b.1*c.2.1-b.2.1*c.1)
theorem G02_08 : (det3 (1,1,0) (1,0,1) (0,1,1)).natAbs=2 ∧ dif (mul (q 8) (q (det3 (1,0,0) (0,1,0) (0,0,1)) 6)) (q 4 3)=0 := by decide
theorem G02_09 : dif (mul (q 2) (sq disc)) (q 1352 81)=0 ∧ dif (mul (q 4) (sq disc)) (q 2704 81)=0 ∧ 12*12=144 := by decide
end Werk

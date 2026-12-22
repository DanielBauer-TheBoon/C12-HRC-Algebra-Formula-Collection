import Formelwerk.Geometrie
namespace Werk
def H (n : Nat) := addList ((List.range n).map fun i => q 1 (i+1) (by omega))
def linearY (x y : Q) := (add x y,add x (mul (q 1000001 1000000) y))
def invH : List (List Int) := [[16,-120,240,-140],[-120,1200,-2700,1680],[240,-2700,6480,-4200],[-140,1680,-4200,2800]]
def hil (i j : Nat) : Q := q 1 (i+j+1) (by omega)
def productCell (i j : Nat) := addList ((List.range 4).map fun k => mul (hil i k) (q ((invH.get! k).get! j)))
def identityResidual := (List.range 4).map fun i => (List.range 4).map fun j => dif (productCell i j) (q (if i=j then 1 else 0))
def horner (cs : List Q) (x : Q) := cs.foldl (fun u c => add (mul u x) c) (q 0)
def modTab (a m : Nat) := (List.range m).map fun x => (a*x)%m
theorem R01_01 : dif (sub (add (q 1 10) (q 2 10)) (q 3 10)) (q 0)=0 := by decide
theorem R01_02 : dif (q 142857 999999) (q 1 7)=0 ∧ 999999=7*142857 := by decide
theorem R01_03 : dif (H 10) (q 7381 2520)=0 ∧ dif (addList (((List.range 10).map fun i => q 1 (i+1) (by omega)).reverse)) (H 10)=0 := by decide
def legs13 := ((List.range 14).bind fun a => (List.range 14).map (fun b => (a,b))).filter (fun (a,b) => a>0 && b>0 && a*a+b*b==169)
theorem R02_01 : legs13=[(5,12),(12,5)] ∧ dif (add (sq (q 3 5)) (sq (q 4 5))) (q 1)=0 ∧ dif (add (sq (q 5 13)) (sq (q 12 13))) (q 1)=0 := by decide
theorem R02_02 : dif (mul (sq (add (q 1) (q 2))) (q 2)) (q 18)=0 ∧ 2*2^2=8 := by decide
theorem R02_03 : dif (q (1^2+1^2+1^2) (1^2+1^2)) (q 3 2)=0 := by decide
theorem R03_01 : dif (linearY (q 1) (q 1)).1 (q 2)=0 ∧ dif (linearY (q 1) (q 1)).2 (q 2000001 1000000)=0 ∧ dif (sub (q 1000001 1000000) (q 1)) (q 1 1000000)=0 := by decide
theorem R03_02 : identityResidual=List.replicate 4 (List.replicate 4 0) := by decide
theorem R03_03 : dif (mul (sub (q 2 3) (q 1 3)) (sub (q 1) (q 2 5))) (mul (sub (q 4 5) (q 2 5)) (sub (q 5 6) (q 1 3)))=0 := by decide
theorem R04_01 : dif (sub (sq (q (-2) 3)) (mul (q 4) (q 1 9))) (q 0)=0 ∧ dif (horner [q 1,q (-2) 3,q 1 9] (q 1 3)) (q 0)=0 := by decide
theorem R04_02 (x:Int) : (2*x-3)*(3*x+1)=6*(x*x)-7*x-3 := by
  rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_one,Int.mul_one]
  have h : (2*x)*(3*x) = 6*(x*x) := by
    calc (2*x)*(3*x) = (2*3)*(x*x) := by ac_rfl
         _ = _ := by rfl
  omega
theorem R04_03 : dif (horner [q 1,q (-4),q 6,q (-4),q 1] (q 100001 100000)) (q 1 (10^20))=0 := by decide
theorem R05_01 : dif (sub disc (q 3)) (q (-1) 9)=0 ∧ dif disc (q 26 9)=0 := by decide
def ell : List P := [(0,0),(3,0),(3,1),(1,1),(1,3),(0,3)]
def ellEdge (k:Nat) := (ell.get! k,ell.get! ((k+1)%6))
def ellR (p s:P) := Nat.gcd ((p.1-s.1).natAbs) ((p.2-s.2).natAbs)
theorem R05_02 : ((List.range 6).map (fun k => let (p,s):=ellEdge k; cross p s)).foldl (·+·) 0=10 ∧ ((List.range 6).map (fun k => let (p,s):=ellEdge k; ellR p s)).foldl (·+·) 0=12 := by decide
theorem R05_03 : dif (add (q 9 8) (q 16 8)) (q 25 8)=0 ∧ dif (half (mul (q 3) (q 4))) (q 6)=0 := by decide
theorem R06_01 : dif (mul (q 3) (third (mul (sq (q 2)) (q 2)))) (q 8)=0 ∧ det3 (1,0,0) (1,1,0) (1,1,1)=1 := by decide
theorem R06_02 : dif (mul (q 6) (mul (q 8) (q 1 6))) (q 8)=0 := by decide
theorem R06_03 (r z:Int) : (r*r-z*z)+z*z=r*r := by omega
theorem R07_01 : ((List.range 12).map fun i => (point i).1).foldl (·+·) 0=0 ∧ ((List.range 12).map fun i => (point i).2).foldl (·+·) 0=0 := by decide
theorem R07_02 : Nat.lcm 12 16=48 ∧ ((List.range 49).filter (fun k => k%12==0 && k%16==0))=[0,48] := by decide
theorem R07_03 : dif (add (mul (q 3 5) (q 5 13)) (mul (q 4 5) (q 12 13))) (q 63 65)=0 ∧ dif (add (sq (q 3 5)) (sq (q 4 5))) (q 1)=0 ∧ dif (add (sq (q 5 13)) (sq (q 12 13))) (q 1)=0 := by decide
def sumN : Nat → Nat | 0 => 0 | n+1 => sumN n + n+1
def sumSq : Nat → Nat | 0 => 0 | n+1 => sumSq n + (n+1)*(n+1)
theorem R08_01 (n:Nat) : 2*sumN n=n*(n+1) ∧ 6*sumSq n=n*(n+1)*(2*n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨h,j⟩
    have two (x:Nat) : 2*x=x+x := by omega
    have six (x:Nat) : 6*x=x+x+x+x+x+x := by omega
    simp only [sumN,sumSq,Nat.succ_eq_add_one,two,six,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
    constructor <;> omega
def leftSquare (d : Nat) (h:0<d) :=
  mul (q 1 d h) (addList ((List.range d).map (fun k => sq (q (Int.ofNat k) d h))))
def trapSquare (d:Nat) (h:0<d) := add (leftSquare d h) (half (q 1 d h))
theorem R08_02 : dif (sub (leftSquare 4 (by decide)) (q 1 3)) (q (-11) 96)=0 ∧ dif (sub (trapSquare 4 (by decide)) (q 1 3)) (q 1 96)=0 ∧ dif (sub (leftSquare 2 (by decide)) (q 1 3)) (q (-5) 24)=0 ∧ dif (sub (trapSquare 2 (by decide)) (q 1 3)) (q 1 24)=0 := by decide
def simMoment (j:Nat) := q ((0:Int)^j*2^j + 4*(1:Int)^j + (2:Int)^j) (6*2^j) (by have := Nat.two_pow_pos j; omega)
theorem R08_03 : (List.range 4).map (fun j => dif (simMoment j) (q 1 (j+1) (by omega)))=[0,0,0,0] := by decide
theorem R09_01 : dif (sub (q 2 3) (addList [q 1,q (-1) 2,q 1 4])) (q (-1) 12)=0 := by decide
theorem R09_02 (n:Nat) : (10<n ↔ 11≤n) ∧ ¬10<10 := by exact ⟨Iff.rfl,by decide⟩
theorem R09_03 (m j:Nat) (hm:0<m) (hj:j≤m) : m+j ≤ 2*m ∧ 0<m+j ∧ 2*m*(m+1)=2*m*m+2*m := by
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.mul_add,Nat.mul_one]
theorem R10_01 : Nat.gcd 84 30=6 ∧ Nat.gcd 30 24=6 ∧ Nat.gcd 24 6=6 ∧ (-1:Int)*84+3*30=6 := by decide
theorem R10_02 : ((List.range 7).filter fun x => (3*x)%7==4)=[6] ∧ (3*5)%7=1 := by decide
theorem R10_03 : ((List.range 15).filter fun x => x%3==2 && x%5==3)=[8] := by decide
theorem R11_01 (edges:Nat) : 7*3 ≠ 2*edges := by omega
theorem R11_02 : (8:Int)-12+6=2 ∧ (6:Int)-12+8=2 := by decide
theorem R11_03 : modTab 5 12=[0,5,10,3,8,1,6,11,4,9,2,7] ∧ (modTab 5 12).map (fun a => (5*a)%12)=List.range 12 := by decide
theorem R12_01 : ([(q 0),(q 1 2),(q 1)].filter (fun x => dif x (q 1 4)==0)).length=0 := by decide
private theorem evenSquare (n:Nat) (h:n*n%2=0) : n=2*(n/2) := by
  rw [Nat.mul_mod] at h
  have hr:=Nat.mod_lt n (by decide : 0<2)
  have he:n%2=0 ∨ n%2=1 := by omega
  rcases he with e|e <;> simp [e] at h <;> omega
theorem noRoot (d:Nat) : ∀ p:Nat, 0<d → p*p ≠ 2*(d*d) := by
  induction d using Nat.strongInductionOn with
  | ind d ih =>
    intro p hd eq
    have pe:p*p%2=0 := by rw [eq]; omega
    have hp:=evenSquare p pe
    have four (a:Nat) : (2*a)*(2*a)=4*(a*a) := by
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    have h2:4*((p/2)*(p/2))=2*(d*d) := by
      calc 4*((p/2)*(p/2)) = (2*(p/2))*(2*(p/2)) := (four _).symm
           _ = p*p := by rw [←hp]
           _ = 2*(d*d) := eq
    have de:d*d%2=0 := by omega
    have hq:=evenSquare d de
    have h4:d*d=4*((d/2)*(d/2)) := by simpa only [←hq] using four (d/2)
    exact ih (d/2) (by omega) (p/2) (by omega) (by omega)
theorem R12_02 (x:Q) : x.numerator.natAbs*x.numerator.natAbs ≠ 2*(x.denominator.val*x.denominator.val) := noRoot _ _ x.denominator.property
theorem R12_03 (r:B6b.PortBridge.Run) : (B6b.PortBridge.project r).accepted=true ↔ ∀ i,B6b.PortBridge.IntegralAt r i := B6b.PortBridge.accepts_iff r
end Werk

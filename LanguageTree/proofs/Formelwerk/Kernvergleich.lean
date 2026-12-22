import Formelwerk.Rechnung
namespace Werk
theorem B01 (a b : Q) : dif a b = 0 ↔
  (raw a).numerator * (raw b).denominator.val = (raw b).numerator * (raw a).denominator.val :=
  B6b.DIC.difference_zero_iff _ _
theorem B02 (k:Nat) : point (k+12)=point k := by
  simp [point,Nat.add_mod]
theorem B03 : [sumrow sectors.row0,sumrow sectors.row1,sumrow sectors.row2,sumrow sectors.row3]=[52,52,52,52] ∧ dif disc (q 26 9)=0 := by decide
theorem B04 (r:B6b.PortBridge.Run) : ((B6b.PortBridge.project r).accepted=true ↔ ∀ i,B6b.PortBridge.IntegralAt r i) ∧ (∀ p q, B6b.PortBridge.directedEdge r.selector p = B6b.PortBridge.directedEdge r.selector q → p=q) := by
  exact ⟨B6b.PortBridge.accepts_iff r, B6b.PortBridge.directed_injective r.selector⟩
theorem K01 : dif (add (q 1 10) (q 2 10)) (q 3 10)=0 ∧ dif (q 6 8) (q 3 4)=0 := by decide
theorem K02 : [1^2+1^2,1^2+1^2+1^2,1^2+2^2]=[2,3,5] := by decide
theorem K03 : identityResidual=List.replicate 4 (List.replicate 4 0) := R03_02
def sturmSample (p:Q) := [sub (sq p) (q 2),mul (q 2) p,q 2]
theorem K04 : (sturmSample (q 1)).map (fun v => Int.sign v.numerator)=[-1,1,1] ∧ (sturmSample (q 3 2)).map (fun v => Int.sign v.numerator)=[1,1,1] ∧ dif (horner [q 1,q 0,q (-2)] (q 3 2)) (q 1 4)=0 := by decide
theorem K05 : dif disc (q 26 9)=0 ∧ dif (sub disc (q 3)) (q (-1) 9)=0 := by decide
theorem K06 : dif (mul (q 8) (q 1 6)) (q 4 3)=0 ∧ dif (mul disc (q 2)) (q 52 9)=0 ∧ dif (mul (sq (q 2)) (q 2)) (q 8)=0 := by decide
theorem K07 : (List.range 12).map (fun k => point (k+6)) = (List.range 12).map (fun k => (-(point k).1,-(point k).2)) := by decide
theorem K08 : dif (sub (leftSquare 4 (by decide)) (q 1 3)) (q (-11) 96)=0 ∧ dif (sub (trapSquare 4 (by decide)) (q 1 3)) (q 1 96)=0 := by decide
theorem K09 : dif (sub (q 2 3) (q 3 4)) (q (-1) 12)=0 ∧ ¬10<10 ∧ 10<11 := by decide
theorem K10 (a b:Nat) : (3*a)%7=(3*b)%7 ↔ a%7=b%7 := by
  have inv (x:Nat) : 5*((3*x)%7)%7=x%7 := by
    calc 5*((3*x)%7)%7 = (5*(3*x))%7 := by
           simpa only [show 5%7=5 by decide] using (Nat.mul_mod 5 (3*x) 7).symm
         _ = (15*x)%7 := by rw [← Nat.mul_assoc]
         _ = x%7 := by rw [Nat.mul_mod];simp
  constructor
  · intro h
    calc a%7 = 5*((3*a)%7)%7 := (inv a).symm
         _ = 5*((3*b)%7)%7 := by rw [h]
         _ = b%7 := inv b
  · intro h
    rw [Nat.mul_mod, h, ← Nat.mul_mod]
theorem K11 (e:Nat) : 21≠2*e ∧ (modTab 5 12).map (fun k=>(5*k)%12)=List.range 12 :=
  ⟨R11_01 e,R11_03.2⟩
theorem K12 : ([(q 0),(q 1 2),(q 1)].filter (fun x => dif x (q 1 4)==0)).length=0 := R12_01
end Werk

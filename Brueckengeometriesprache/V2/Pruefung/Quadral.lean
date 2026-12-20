import GEO_Quadraltrix16Map
open GeometryGrammarV01
namespace Direktvergleich

def q : QuadraltrixRow4 := ⟨18,16,18,0⟩
def a : Quadraltrix16 := ⟨q,q,q,q,⟨72,by decide⟩⟩
def b : Quadraltrix16 := ⟨⟨17,17,18,0⟩,q,q,⟨19,15,18,0⟩,⟨72,by decide⟩⟩
def reihen (m : Quadraltrix16) :=
  (quadraltrixRowTotal m.row0 0,quadraltrixRowTotal m.row1 0,
   quadraltrixRowTotal m.row2 0,quadraltrixRowTotal m.row3 0)
def ecke (m : Quadraltrix16) : Quadraltrix16 :=
  let z : QuadraltrixRow4 := ⟨0,0,0,0⟩
  ⟨⟨m.row0.a,0,0,0⟩,z,z,z,m.denominator⟩
def P (m : Quadraltrix16) := quadraltrix16Contrasts m 0
theorem zeilen : reihen a = (52,52,52,52) ∧ reihen b = reihen a := by decide
theorem gleichesBild : a ≠ b ∧ P a = (-64,0,-32) ∧ P b = P a := by decide
theorem zentrum (z : Int) :
    quadraltrix16Contrasts a z = P a ∧ quadraltrix16Contrasts b z = P b := ⟨rfl,rfl⟩
theorem lesart : P (ecke a) = (-18,18,18) ∧ P (ecke b) = (-17,17,17) := by decide
theorem keineAbkuerzung :
    ¬ ∃ f : Int × Int × Int → Int × Int × Int,
       ∀ m : Quadraltrix16, f (P m) = P (ecke m) := by
  rintro ⟨f,h⟩
  have g : P (ecke b) = P (ecke a) := (h b).symm.trans ((congrArg f gleichesBild.2.2).trans (h a))
  have ne : P (ecke b) ≠ P (ecke a) := by decide
  exact ne g
#print axioms zeilen
#print axioms gleichesBild
#print axioms zentrum
#print axioms lesart
#print axioms keineAbkuerzung
end Direktvergleich

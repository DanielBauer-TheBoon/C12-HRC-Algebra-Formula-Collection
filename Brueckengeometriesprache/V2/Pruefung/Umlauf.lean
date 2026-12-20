import Std

/-! Aktive Vierteldrehungen im festen W16-Rahmen. Die Drehachse verläuft
    parallel zur z-Achse durch (15/2,15/2,15/2). Die Messwerte verwenden
    doppelte Koordinaten, der Zähler zwölf Schritte pro Vollumdrehung. -/
namespace Umlauf

abbrev Punkt := Int × Int × Int
def q : Punkt → Punkt | (x,y,z) => (15-y,x,z)
def gegen : Punkt → Punkt | (x,y,z) => (y,15-x,z)
def innen : Punkt → Prop
  | (x,y,z) => 0 ≤ x ∧ x ≤ 15 ∧ 0 ≤ y ∧ y ≤ 15 ∧ 0 ≤ z ∧ z ≤ 15
def radius4 : Punkt → Int
  | (x,y,_) => (2*x-15)*(2*x-15) + (2*y-15)*(2*y-15)
def achse (p : Punkt) := 2*p.2.2 - 15

theorem gitter (p : Punkt) : innen (q p) ↔ innen p := by
  rcases p with ⟨x,y,z⟩
  simp only [q, innen]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨c,d,by omega,by omega,e,f⟩
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨by omega,by omega,a,b,e,f⟩

theorem invers (p : Punkt) : gegen (q p) = p ∧ q (gegen p) = p := by
  rcases p with ⟨x,y,z⟩
  have hx : 15 - (15 - x) = x := by omega
  have hy : 15 - (15 - y) = y := by omega
  simp only [q, gegen, hx, hy, and_self]

theorem vier (p : Punkt) :
    q (q (q (q p))) = p ∧ gegen (gegen (gegen (gegen p))) = p := by
  rcases p with ⟨x,y,z⟩
  have hx : 15 - (15 - x) = x := by omega
  have hy : 15 - (15 - y) = y := by omega
  simp only [q, gegen, hx, hy, and_self]

theorem halbOhneFixpunkt (p : Punkt) : q (q p) ≠ p := by
  rcases p with ⟨x,y,z⟩
  intro h
  have h' : (15 - x : Int) = x := congrArg Prod.fst h
  omega

theorem messung (p : Punkt) :
    radius4 (q p) = radius4 p ∧ achse (q p) = achse p := by
  rcases p with ⟨x,y,z⟩
  have h : 2*(15-y)-15 = -(2*y-15) := by omega
  exact ⟨by simp only [radius4, q, h, Int.neg_mul_neg]; rw [Int.add_comm], rfl⟩

theorem formen (ps : List Punkt) :
    (((ps.map q).map q).map q).map q = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, (vier p).1, ih]

theorem spur :
    q (9,8,7) = (7,9,7) ∧ q (7,9,7) = (6,7,7) ∧
    q (6,7,7) = (8,6,7) ∧ q (8,6,7) = (9,8,7) ∧
    radius4 (9,8,7) = 10 ∧ achse (9,8,7) = -1 := by decide

/-- true entspricht +3, false entspricht −3 auf dem Zwölferring. -/
def lage (p : Punkt) (xs : List Bool) :=
  xs.foldl (fun r b => if b then q r else gegen r) p
def takt (xs : List Bool) : Int :=
  xs.foldl (fun t b => t + if b then 3 else -3) 0
def vor := [true,true,true,true]
def rueck := [false,false,false,false]

theorem gleichesEnde (p : Punkt) :
    lage p [] = p ∧ lage p vor = p ∧ lage p rueck = p ∧ lage p (vor ++ vor) = p := by
  have h : lage p (vor ++ vor) = lage (lage p vor) vor := by
    unfold lage
    rw [List.foldl_append]
  have hv : lage p vor = p := (vier p).1
  exact ⟨rfl, hv, (vier p).2, by rw [h, hv, hv]⟩

theorem zaehlung :
    [[],vor,rueck,vor ++ vor].map takt = [0,12,-12,24] ∧
    [[],vor,rueck,vor ++ vor].map (fun xs => takt xs % 12) = [0,0,0,0] ∧
    [[],vor,rueck,vor ++ vor].map (fun xs => takt xs / 12) = [0,1,-1,2] := by decide

theorem windungNichtAusEndlage (p : Punkt) :
    ¬ ∃ f : Punkt → Int, ∀ xs : List Bool, takt xs % 12 = 0 →
      f (lage p xs) = takt xs / 12 := by
  rintro ⟨f,h⟩
  have a : f p = 0 := h [] (by decide)
  have b : f (lage p vor) = 1 := h vor (by decide)
  rw [(gleichesEnde p).2.1, a] at b
  exact (by decide : (0 : Int) ≠ 1) b

#print axioms gitter
#print axioms invers
#print axioms vier
#print axioms halbOhneFixpunkt
#print axioms messung
#print axioms formen
#print axioms spur
#print axioms gleichesEnde
#print axioms zaehlung
#print axioms windungNichtAusEndlage
end Umlauf

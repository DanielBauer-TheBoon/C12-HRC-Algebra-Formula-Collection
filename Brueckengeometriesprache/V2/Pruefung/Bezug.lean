import Std

/-! Die neuen Achsen sind +Y, −X, +Z im alten Rahmen. Der Nullpunkt
    wechselt von (7,7,7) nach (8,7,7). Die Weltpunkte bleiben fest.
    Der ganzzahlige Takt bezeichnet die signierte Summe der Schritte. -/
namespace Bezug

abbrev Punkt := Int × Int × Int
def hin : Punkt → Punkt
  | (x,y,z) => (y,1-x,z)
def zurueck : Punkt → Punkt
  | (u,v,w) => (1-v,u,w)
def weltAlt : Punkt → Punkt
  | (x,y,z) => (7+x,7+y,7+z)
def weltNeu : Punkt → Punkt
  | (u,v,w) => (8-v,7+u,7+w)

theorem rueckweg (p : Punkt) : zurueck (hin p) = p ∧ hin (zurueck p) = p := by
  rcases p with ⟨x,y,z⟩
  have hx : 1 - (1 - x) = x := by omega
  have hy : 1 - (1 - y) = y := by omega
  simp only [hin, zurueck, hx, hy, and_self]

theorem welt (p : Punkt) : weltNeu (hin p) = weltAlt p ∧
    weltAlt (zurueck p) = weltNeu p := by
  rcases p with ⟨x,y,z⟩
  have hx : 8 - (1 - x) = 7 + x := by omega
  have hy : 7 + (1 - y) = 8 - y := by omega
  simp only [hin, zurueck, weltNeu, weltAlt, hx, hy, and_self]

theorem listen (ps : List Punkt) :
    (ps.map hin).map zurueck = ps ∧ (ps.map zurueck).map hin = ps ∧
    (ps.map hin).map weltNeu = ps.map weltAlt ∧
    (ps.map zurueck).map weltAlt = ps.map weltNeu := by
  induction ps with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.map_cons, (rueckweg p).1, (rueckweg p).2, (welt p).1, (welt p).2,
               ih.1, ih.2.1, ih.2.2.1, ih.2.2.2, and_self]

theorem punkt :
    hin (2,1,0) = (1,-1,0) ∧ zurueck (1,-1,0) = (2,1,0) ∧
    weltAlt (2,1,0) = (9,8,7) ∧ weltNeu (1,-1,0) = (9,8,7) := by decide

theorem kante :
    let a : List Punkt := [(2,1,0),(2,1,1)]
    let b : List Punkt := [(1,-1,0),(1,-1,1)]
    let w : List Punkt := [(9,8,7),(9,8,8)]
    a.map hin = b ∧ b.map zurueck = a ∧ a.map weltAlt = w ∧ b.map weltNeu = w := by decide

def lauf (t : Int) (xs : List Int) : Int := xs.foldl (· + ·) t
def umkehr (xs : List Int) : List Int := xs.reverse.map (fun x => -x)

theorem taktRueckweg (t : Int) (xs : List Int) : lauf (lauf t xs) (umkehr xs) = t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    have h : umkehr (x :: xs) = umkehr xs ++ [-x] := by
      simp only [umkehr, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [h]
    change lauf (lauf (t+x) xs) (umkehr xs ++ [-x]) = t
    unfold lauf at *
    rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    omega

theorem taktBeispiel :
    let xs := [4,4,4]
    lauf 0 xs = 12 ∧ lauf 0 xs % 12 = 0 ∧ umkehr xs = [-4,-4,-4] ∧
    lauf (lauf 0 xs) (umkehr xs) = 0 ∧ lauf 0 xs ≠ lauf 0 [] := by decide

#print axioms rueckweg
#print axioms welt
#print axioms listen
#print axioms punkt
#print axioms kante
#print axioms taktRueckweg
#print axioms taktBeispiel
end Bezug

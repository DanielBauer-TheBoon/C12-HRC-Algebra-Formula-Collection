import Std

/- HRC-Q · Modulationskompensator und Taktabgleich.
   Faktor, lokaler Versatz und Taktverschiebung sind bekannte,
   vorzeichenbehaftete ganzzahlige Parameter. -/
namespace Bruecke

def moduliere (g b x : Int) := g*x+b
def kompensiere (g b y : Int) := (y-b)/g

theorem rueckweg (g b x : Int) (hg : g ≠ 0) :
    kompensiere g b (moduliere g b x) = x := by
  unfold kompensiere moduliere
  rw [Int.add_sub_cancel,Int.mul_comm g x,Int.mul_ediv_cancel x hg]

-- Ein unbekannter Zähler y darf erst nach exakter Gegenrechnung gelten.
theorem gegenrechnung (g b y : Int) (hg : g ≠ 0) :
    moduliere g b (kompensiere g b y) = y ↔ ∃ x, moduliere g b x = y := by
  constructor
  · intro h
    exact ⟨_,h⟩
  · intro ⟨x,h⟩
    rw [← h,rueckweg g b x hg]

theorem nullfaktor (b x z : Int) :
    moduliere 0 b x = moduliere 0 b z ∧ moduliere 0 b x = b := by
  simp only [moduliere,Int.zero_mul,Int.zero_add,and_self]

def zaehler (r k : Nat) := 12*r+k
def lokal (r k : Nat) (delta : Int) := Int.ofNat (zaehler r k) + delta
def synchron (t delta : Int) := t-delta
def teile (n : Nat) := (n/12,n%12)

theorem taktrueckweg (r k : Nat) (delta : Int) :
    synchron (lokal r k delta) delta = Int.ofNat (zaehler r k) :=
  Int.add_sub_cancel _ _

theorem rundePlatz (r k : Nat) (hk : k < 12) : teile (zaehler r k) = (r,k) := by
  unfold teile zaehler
  rw [Nat.add_comm (12*r) k,Nat.add_mul_div_left k r (by decide : 12 > 0),
      Nat.div_eq_of_lt hk,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]

-- Erst die signierten Zähler vergleichen. Verschiedene lokale
-- Taktverschiebungen sind erlaubt, wenn beide bekannt sind.
theorem vollerVergleich (r k s j : Nat) (d e : Int) (hk : k < 12) (hj : j < 12) :
    synchron (lokal r k d) d = synchron (lokal s j e) e ↔ r=s ∧ k=j := by
  rw [taktrueckweg,taktrueckweg]
  constructor
  · intro h
    have t := congrArg teile (Int.ofNat.inj h)
    rw [rundePlatz r k hk,rundePlatz s j hj] at t
    exact Prod.mk.inj t
  · intro ⟨a,b⟩
    rw [a,b]

theorem phaseAllein :
    zaehler 0 0 % 12 = zaehler 1 0 % 12 ∧ zaehler 0 0 ≠ zaehler 1 0 := by decide

abbrev V := Int × Int × Int
def gegen (d : V) : V := (-d.1,-d.2.1,-d.2.2)
def schritt (o d : V) : V := (o.1+d.1,o.2.1+d.2.1,o.2.2+d.2.2)

theorem doppelteUmkehr (d : V) : gegen (gegen d) = d := by
  simp only [gegen,Int.neg_neg]

theorem ortsrueckweg (o d : V) : schritt (schritt o d) (gegen d) = o := by
  simp only [schritt,gegen,Int.add_assoc,Int.add_right_neg,Int.add_zero]

end Bruecke

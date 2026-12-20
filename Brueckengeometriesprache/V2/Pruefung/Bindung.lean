import Std

/-! Ein natürlicher Verbund über die gemeinsame Adresse x.
    Jedes Objekt trägt eine Relation. Mehrere Werte pro Adresse sind erlaubt.
    Die Projektion vergisst die jeweils andere Spalte durch Existenzquantifikation.
    Die Aussagen betreffen Mengen von Tupeln ohne Vielfachheiten. -/
namespace Bindung
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

def stuetze (A : X → Y → Prop) (x : X) := ∃ y, A x y
def deckt (A : X → Y → Prop) (B : X → Z → Prop) :=
  ∀ x, stuetze B x → stuetze A x

def verbund (A : X → Y → Prop) (B : X → Z → Prop) (x : X) (y : Y) (z : Z) :=
  A x y ∧ B x z
def rechts (J : X → Y → Z → Prop) (x : X) (z : Z) := ∃ y, J x y z
def links (J : X → Y → Z → Prop) (x : X) (y : Y) := ∃ z, J x y z

variable (A : X → Y → Prop) (B : X → Z → Prop)

theorem projektionRechts (x : X) (z : Z) :
    rechts (verbund A B) x z ↔ B x z ∧ stuetze A x := by
  constructor
  · rintro ⟨y, ha, hb⟩
    exact ⟨hb, y, ha⟩
  · rintro ⟨hb, y, ha⟩
    exact ⟨y, ha, hb⟩

theorem projektionLinks (x : X) (y : Y) :
    links (verbund A B) x y ↔ A x y ∧ stuetze B x := by
  constructor
  · rintro ⟨z, ha, hb⟩
    exact ⟨ha, z, hb⟩
  · rintro ⟨ha, z, hb⟩
    exact ⟨z, ha, hb⟩

theorem rueckwegRechts :
    rechts (verbund A B) = B ↔ deckt A B := by
  constructor
  · intro h x
    rintro ⟨z,hb⟩
    have e : rechts (verbund A B) x z := by rw [h]; exact hb
    exact ((projektionRechts A B x z).mp e).2
  · intro h
    funext x z
    apply propext
    exact (projektionRechts A B x z).trans
      ⟨And.left,fun hb => ⟨hb, h x ⟨z,hb⟩⟩⟩

theorem rueckwegLinks :
    links (verbund A B) = A ↔ deckt B A := by
  constructor
  · intro h x
    rintro ⟨y,ha⟩
    have e : links (verbund A B) x y := by rw [h]; exact ha
    exact ((projektionLinks A B x y).mp e).2
  · intro h
    funext x y
    apply propext
    exact (projektionLinks A B x y).trans
      ⟨And.left,fun ha => ⟨ha, h x ⟨y,ha⟩⟩⟩

theorem beideRichtungen :
    (links (verbund A B) = A ∧ rechts (verbund A B) = B) ↔
      stuetze A = stuetze B := by
  rw [rueckwegLinks, rueckwegRechts]
  constructor
  · intro h
    exact funext fun x => propext ⟨h.1 x,h.2 x⟩
  · intro h
    exact ⟨fun x hx => h ▸ hx, fun x hx => h.symm ▸ hx⟩

/-- Fehlt die Adresse x in A, hat ein zusätzliches Tupel (x,z)
    bei rechts leerer Ausgangsrelation keine Wirkung auf den Verbund. -/
theorem fehlendeAdresse (x : X) (z : Z) (fehlt : ¬ stuetze A x) :
    ∃ B₀ B₁ : X → Z → Prop, B₀ ≠ B₁ ∧ verbund A B₀ = verbund A B₁ := by
  let B₀ : X → Z → Prop := fun _ _ => False
  let B₁ : X → Z → Prop := fun a b => a = x ∧ b = z
  refine ⟨B₀, B₁, ?_, ?_⟩
  · intro h
    have t : B₀ x z := by rw [h]; exact ⟨rfl,rfl⟩
    exact t
  · funext a y b
    apply propext
    constructor
    · exact fun h => False.elim h.2
    · rintro ⟨ha, rfl, _⟩
      exact False.elim (fehlt ⟨y,ha⟩)

/-- Getrennter arithmetischer Spezialfall für exakt proportionale Werte. -/
theorem zaehler (a b c d k : Int) (hc : c = a*k) (hd : d = b*k) :
    a*c + b*d = (a*a+b*b)*k := by
  rw [hc, hd, Int.add_mul, Int.mul_assoc, Int.mul_assoc]

end Bindung

#print axioms Bindung.projektionRechts
#print axioms Bindung.projektionLinks
#print axioms Bindung.rueckwegRechts
#print axioms Bindung.rueckwegLinks
#print axioms Bindung.beideRichtungen
#print axioms Bindung.fehlendeAdresse
#print axioms Bindung.zaehler

import Bindung

/-! Verbund und zwei Restrelationen, für Mengen ohne Vielfachheiten.
    Die vollständige Rücklese braucht nur auf tatsächlich vorkommenden
    Adressen eine Fallunterscheidung zur Existenz eines Gegenübers.
    Die erneute Bindung eines gültigen Ausdrucks ist davon unabhängig. -/
namespace Verbund
open Bindung
universe u v w t
variable {X : Type u} {Y : Type v} {Z : Type w}

structure Ausdruck (X : Type u) (Y : Type v) (Z : Type w) where
  treffer : X → Y → Z → Prop
  nurLinks : X → Y → Prop
  nurRechts : X → Z → Prop

def binden (A : X → Y → Prop) (B : X → Z → Prop) : Ausdruck X Y Z :=
  ⟨verbund A B, fun x y => A x y ∧ ¬ stuetze B x,
                fun x z => B x z ∧ ¬ stuetze A x⟩

def liesLinks (D : Ausdruck X Y Z) (x : X) (y : Y) :=
  links D.treffer x y ∨ D.nurLinks x y

def liesRechts (D : Ausdruck X Y Z) (x : X) (z : Z) :=
  rechts D.treffer x z ∨ D.nurRechts x z

/-- Pro belegter Adresse ist die Gegenstütze feststellbar. -/
def trennbar (A : X → Y → Prop) (B : X → Z → Prop) :=
  ∀ x, stuetze A x → stuetze B x ∨ ¬ stuetze B x

variable (A : X → Y → Prop) (B : X → Z → Prop)

theorem ausEntscheid (test : ∀ x, Decidable (stuetze B x)) : trennbar A B := by
  intro x _
  cases test x with
  | isTrue h => exact Or.inl h
  | isFalse h => exact Or.inr h

theorem linksEnthalten {x y} : liesLinks (binden A B) x y → A x y
  | .inl ⟨_,h,_⟩ => h
  | .inr ⟨h,_⟩ => h

theorem rechtsEnthalten {x z} : liesRechts (binden A B) x z → B x z
  | .inl ⟨_,_,h⟩ => h
  | .inr ⟨h,_⟩ => h

theorem linksGenau : liesLinks (binden A B) = A ↔ trennbar A B := by
  constructor
  · rintro e x ⟨y,h⟩
    have g : liesLinks (binden A B) x y := by rw [e]; exact h
    rcases g with ⟨z,_,hz⟩ | ⟨_,hn⟩
    · exact Or.inl ⟨z,hz⟩
    · exact Or.inr hn
  · intro test
    funext x y
    apply propext
    refine ⟨linksEnthalten A B, fun h => ?_⟩
    rcases test x ⟨y,h⟩ with ⟨z,hz⟩ | hn
    · exact Or.inl ⟨z,h,hz⟩
    · exact Or.inr ⟨h,hn⟩

theorem rechtsGenau : liesRechts (binden A B) = B ↔ trennbar B A := by
  constructor
  · rintro e x ⟨z,h⟩
    have g : liesRechts (binden A B) x z := by rw [e]; exact h
    rcases g with ⟨y,hy,_⟩ | ⟨_,hn⟩
    · exact Or.inl ⟨y,hy⟩
    · exact Or.inr hn
  · intro test
    funext x z
    apply propext
    refine ⟨rechtsEnthalten A B, fun h => ?_⟩
    rcases test x ⟨z,h⟩ with ⟨y,hy⟩ | hn
    · exact Or.inl ⟨y,hy,h⟩
    · exact Or.inr ⟨h,hn⟩

theorem ruecklesen (ab : trennbar A B) (ba : trennbar B A) :
    (liesLinks (binden A B), liesRechts (binden A B)) = (A,B) :=
  Prod.ext ((linksGenau A B).mpr ab) ((rechtsGenau A B).mpr ba)

/-- Treffer enthalten je Adresse alle Kombinationen der beiden Projektionen.
    Jede Restzeile hat auf der anderen Seite überhaupt keinen Partner. -/
def gueltig (D : Ausdruck X Y Z) :=
  (∀ x y z, links D.treffer x y → rechts D.treffer x z → D.treffer x y z) ∧
  (∀ x y, D.nurLinks x y → ¬ stuetze (liesRechts D) x) ∧
  (∀ x z, D.nurRechts x z → ¬ stuetze (liesLinks D) x)

theorem stetsGueltig : gueltig (binden A B) := by
  refine ⟨?_,?_,?_⟩
  · rintro x y z ⟨_,ha,_⟩ ⟨_,_,hb⟩
    exact ⟨ha,hb⟩
  · rintro x y ⟨_,hn⟩ ⟨z,h⟩
    exact hn ⟨z,rechtsEnthalten A B h⟩
  · rintro x z ⟨_,hn⟩ ⟨y,h⟩
    exact hn ⟨y,linksEnthalten A B h⟩

theorem erneut (D : Ausdruck X Y Z) :
    binden (liesLinks D) (liesRechts D) = D ↔ gueltig D := by
  constructor
  · intro e
    exact e ▸ stetsGueltig (liesLinks D) (liesRechts D)
  · rintro ⟨voll,hl,hr⟩
    have k : verbund (liesLinks D) (liesRechts D) = D.treffer := by
      funext x y z
      apply propext
      constructor
      · rintro ⟨a,b⟩
        rcases a with h | h
        · rcases b with g | g
          · exact voll x y z h g
          · exact False.elim (hr x z g ⟨y,Or.inl h⟩)
        · exact False.elim (hl x y h ⟨z,b⟩)
      · exact fun h => ⟨Or.inl ⟨z,h⟩,Or.inl ⟨y,h⟩⟩
    have l : (fun x y => liesLinks D x y ∧ ¬ stuetze (liesRechts D) x) = D.nurLinks := by
      funext x y
      apply propext
      refine ⟨?_,fun h => ⟨Or.inr h,hl x y h⟩⟩
      rintro ⟨⟨z,h⟩ | h, hn⟩
      · exact False.elim (hn ⟨z,Or.inl ⟨y,h⟩⟩)
      · exact h
    have r : (fun x z => liesRechts D x z ∧ ¬ stuetze (liesLinks D) x) = D.nurRechts := by
      funext x z
      apply propext
      refine ⟨?_,fun h => ⟨Or.inr h,hr x z h⟩⟩
      rintro ⟨⟨y,h⟩ | h, hn⟩
      · exact False.elim (hn ⟨y,Or.inl ⟨z,h⟩⟩)
      · exact h
    unfold binden
    rw [k,l,r]

/-- Die gemeinsame Adresse y wird nach der Bindung herausprojiziert. -/
def weiter (C : Y → Z → Prop) (x : X) (z : Z) :=
  ∃ y, A x y ∧ C y z

/-- Verkettung über zwei Bezugsadressen y und z. Die Gleichheit betrifft
    die erreichbaren Endpaare, nicht die Gruppierung der Restrelationen. -/
theorem kette {T : Type t} (C : Y → Z → Prop) (D : Z → T → Prop) :
    weiter (weiter A C) D = weiter A (weiter C D) := by
  funext x t₀
  apply propext
  constructor
  · rintro ⟨z,⟨y,ha,hc⟩,hd⟩
    exact ⟨y,ha,z,hc,hd⟩
  · rintro ⟨y,ha,z,hc,hd⟩
    exact ⟨z,⟨y,ha,hc⟩,hd⟩

end Verbund

#print axioms Verbund.ausEntscheid
#print axioms Verbund.linksEnthalten
#print axioms Verbund.rechtsEnthalten
#print axioms Verbund.linksGenau
#print axioms Verbund.rechtsGenau
#print axioms Verbund.ruecklesen
#print axioms Verbund.stetsGueltig
#print axioms Verbund.erneut
#print axioms Verbund.kette

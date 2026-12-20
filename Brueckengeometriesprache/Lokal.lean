import Std

/- R a b bedeutet, dass a eine unmittelbare Randzelle von b ist.
   Belegte Zellen haben Wert true. Die Dimension ist kein Parameter
   der Regel. Das Verfahren braucht nur einen korrekten lokalen Entscheid. -/
namespace Lokal
universe u
variable {Z : Type u}

abbrev Form (Z : Type u) := Z → Bool
def Gueltig (R : Z → Z → Prop) (F : Form Z) : Prop :=
  ∀ a b, R a b → F b = true → F a = true

def Frei (R : Z → Z → Prop) (F : Form Z) (x : Z) : Prop :=
  (∀ a, R a x → F a = true) ∧ (∀ b, R x b → F b = false)

variable [DecidableEq Z] (R : Z → Z → Prop)
def wechsel (F : Form Z) (x y : Z) : Bool :=
  if y = x then !(F y) else F y

theorem kriterien (irr : ∀ a, ¬ R a a) (F : Form Z) (x : Z)
    (ok : Gueltig R F) : Frei R F x ↔ Gueltig R (wechsel F x) := by
  constructor
  · intro h a b hab hb
    by_cases ha : a = x
    · subst a
      have hn : b ≠ x := fun he => irr x (he ▸ hab)
      simp [wechsel, hn, h.2 b hab] at hb
    · simp only [wechsel, if_neg ha]
      by_cases he : b = x
      · subst b
        exact h.1 a hab
      · exact ok a b hab (by simpa [wechsel, he] using hb)
  · intro g
    constructor
    · intro a ha
      have hn : a ≠ x := fun he => irr x (he ▸ ha)
      cases hx : F x with
      | true => exact ok a x ha hx
      | false =>
        have t := g a x ha (by simp [wechsel,hx])
        simpa [wechsel,hn] using t
    · intro b hb
      have hn : b ≠ x := fun he => irr x (he ▸ hb)
      cases he : F b with
      | false => rfl
      | true =>
        have hx := ok x b hb he
        have h := g x b hb (by simp [wechsel,hn,he])
        simp [wechsel,hx] at h

theorem freigabe_bleibt (irr : ∀ a, ¬ R a a) (F : Form Z) (x : Z)
    (h : Frei R F x) : Frei R (wechsel F x) x := by
  constructor
  · intro a ha
    have hn : a ≠ x := fun he => irr x (he ▸ ha)
    simp [wechsel, hn, h.1 a ha]
  · intro b hb
    have hn : b ≠ x := fun he => irr x (he ▸ hb)
    simp [wechsel, hn, h.2 b hb]

theorem zweimal (F : Form Z) (x : Z) : wechsel (wechsel F x) x = F := by
  funext y
  by_cases h : y = x <;> simp [wechsel, h]

variable (test : ∀ F x, Decidable (Frei R F x))

def schritt (F : Form Z) (x : Z) : Form Z :=
  @ite (Form Z) (Frei R F x) (test F x) (wechsel F x) F

theorem gesperrt (F : Form Z) (x : Z) (h : ¬ Frei R F x) :
    schritt R test F x = F := by
  unfold schritt
  exact if_neg h

theorem erlaubt (F : Form Z) (x : Z) (h : Frei R F x) :
    schritt R test F x = wechsel F x := by
  unfold schritt
  exact if_pos h

theorem erhaltung (irr : ∀ a, ¬ R a a) (F : Form Z) (x : Z) (ok : Gueltig R F) :
    Gueltig R (schritt R test F x) := by
  cases test F x with
  | isTrue h =>
    rw [erlaubt R test F x h]
    exact (kriterien R irr F x ok).mp h
  | isFalse h => rw [gesperrt R test F x h]; exact ok

theorem rueckweg (irr : ∀ a, ¬ R a a) (F : Form Z) (x : Z) :
    schritt R test (schritt R test F x) x = F := by
  cases test F x with
  | isTrue h =>
    rw [erlaubt R test F x h, erlaubt R test _ x (freigabe_bleibt R irr F x h)]
    exact zweimal F x
  | isFalse h => rw [gesperrt R test F x h, gesperrt R test F x h]

def folge (F : Form Z) (xs : List Z) : Form Z :=
  xs.foldl (schritt R test) F

theorem umkehrfolge (irr : ∀ a, ¬ R a a) (F : Form Z) (xs : List Z) :
    folge R test (folge R test F xs) xs.reverse = F := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    unfold folge at *
    rw [List.foldl_cons, List.reverse_cons, List.foldl_append, ih]
    exact rueckweg R test irr F x

end Lokal

#print axioms Lokal.kriterien
#print axioms Lokal.freigabe_bleibt
#print axioms Lokal.zweimal
#print axioms Lokal.gesperrt
#print axioms Lokal.erlaubt
#print axioms Lokal.erhaltung
#print axioms Lokal.rueckweg
#print axioms Lokal.umkehrfolge

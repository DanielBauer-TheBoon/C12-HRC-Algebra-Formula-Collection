import Lokal

/-! Die Gruppe besteht aus Wirkungen auf gültigen Formen. Wortverkettung
selbst ist nicht die Gruppenoperation auf eindeutigen Schreibweisen.
Eine gesperrte lokale Änderung lässt die Form an diesem Schritt unverändert. -/
namespace Dynamik
open Lokal
universe u
variable {Z : Type u} [DecidableEq Z] (R : Z → Z → Prop)
  (test : ∀ F x, Decidable (Frei R F x)) (irr : ∀ a, ¬ R a a)

abbrev Zustand := { F : Form Z // Gueltig R F }

include irr in
theorem wortErhaelt (w : List Z) (F : Form Z) (h : Gueltig R F) :
    Gueltig R (folge R test F w) := by
  induction w generalizing F with
  | nil => exact h
  | cons x _ ih => exact ih _ (erhaltung R test irr F x h)

def anwenden (w : List Z) (X : Zustand R) : Zustand R :=
  ⟨folge R test X.val w, wortErhaelt R test irr w X.val X.property⟩

theorem verketten (a b : List Z) (X : Zustand R) :
    anwenden R test irr (a ++ b) X =
    anwenden R test irr b (anwenden R test irr a X) := by
  apply Subtype.ext
  exact List.foldl_append (schritt R test) X.val a b

theorem rueckwaerts (a : List Z) (X : Zustand R) :
    anwenden R test irr a.reverse (anwenden R test irr a X) = X := by
  apply Subtype.ext
  exact umkehrfolge R test irr X.val a

/-- Der Wortzeuge steht nur im Beweis. Das Element selbst ist das
Paar aus Vorwärts- und Rückwärtsabbildung auf dem gesamten Zustandsraum. -/
structure Wirkung where
  hin : Zustand R → Zustand R
  zurueck : Zustand R → Zustand R
  erzeugt : ∃ w : List Z,
    hin = anwenden R test irr w ∧ zurueck = anwenden R test irr w.reverse

def ausWort (w : List Z) : Wirkung R test irr :=
  ⟨anwenden R test irr w, anwenden R test irr w.reverse, w, rfl, rfl⟩

def eins : Wirkung R test irr := ausWort R test irr []

variable {R test irr}
def invers (a : Wirkung R test irr) : Wirkung R test irr :=
  ⟨a.zurueck, a.hin, by
    obtain ⟨w, h, k⟩ := a.erzeugt
    exact ⟨w.reverse, k, by rw [List.reverse_reverse]; exact h⟩⟩

/-- Erst a, dann b. Diese Reihenfolge definiert eine Rechtswirkung. -/
def dann (a b : Wirkung R test irr) : Wirkung R test irr :=
  ⟨b.hin ∘ a.hin, a.zurueck ∘ b.zurueck, by
    obtain ⟨w, h, k⟩ := a.erzeugt
    obtain ⟨v, l, m⟩ := b.erzeugt
    refine ⟨w ++ v, ?_, ?_⟩
    · rw [h,l]
      exact funext fun X => (verketten R test irr w v X).symm
    · rw [k,m,List.reverse_append]
      exact funext fun X => (verketten R test irr v.reverse w.reverse X).symm⟩

theorem inverseLinks (a : Wirkung R test irr) (X : Zustand R) :
    a.zurueck (a.hin X) = X := by
  obtain ⟨w,h,k⟩ := a.erzeugt
  rw [h,k]
  exact rueckwaerts R test irr w X

theorem inverseRechts (a : Wirkung R test irr) (X : Zustand R) :
    a.hin (a.zurueck X) = X := inverseLinks (invers a) X

theorem gleichheit (a b : Wirkung R test irr) (h : ∀ X, a.hin X = b.hin X) :
    a = b := by
  have g : a.zurueck = b.zurueck := by
    funext X
    calc
      a.zurueck X = b.zurueck (b.hin (a.zurueck X)) := (inverseLinks b _).symm
      _ = b.zurueck X := by rw [← h, inverseRechts]
  have k := funext h
  cases a; cases b
  simp only at g k
  cases g; cases k; rfl

theorem gruppengesetze (a b c : Wirkung R test irr) :
    dann (dann a b) c = dann a (dann b c) ∧
    dann (eins R test irr) a = a ∧ dann a (eins R test irr) = a ∧
    dann a (invers a) = eins R test irr ∧ dann (invers a) a = eins R test irr :=
  ⟨rfl, rfl, rfl, gleichheit _ _ (inverseLinks a), gleichheit _ _ (inverseRechts a)⟩

theorem rechtswirkung (a b : Wirkung R test irr) (X : Zustand R) :
    (eins R test irr).hin X = X ∧ (dann a b).hin X = b.hin (a.hin X) :=
  ⟨rfl, rfl⟩


/-- Eine Umbenennung ist bijektiv und erhält und reflektiert die Randrelation. -/
structure Rahmen (R : Z → Z → Prop) where
  hin : Z → Z
  zurueck : Z → Z
  links : ∀ x, zurueck (hin x) = x
  rechts : ∀ x, hin (zurueck x) = x
  rand : ∀ x y, R (hin x) (hin y) ↔ R x y

variable (s : Rahmen R)
def umbenennen (F : Form Z) : Form Z := F ∘ s.zurueck

section
omit [DecidableEq Z]

theorem randZurueck (x y : Z) :
    R (s.zurueck x) (s.zurueck y) ↔ R x y := by
  rw [← s.rand (s.zurueck x) (s.zurueck y), s.rechts, s.rechts]

theorem rahmenErhaelt (F : Form Z) (h : Gueltig R F) : Gueltig R (umbenennen s F) :=
  fun a b hab => h _ _ ((randZurueck s a b).mpr hab)

theorem freigabe (F : Form Z) (x : Z) :
    Frei R (umbenennen s F) (s.hin x) ↔ Frei R F x := by
  constructor
  · intro h
    constructor
    · intro a ha
      simpa only [umbenennen, Function.comp_apply, s.links] using
        h.1 (s.hin a) ((s.rand a x).mpr ha)
    · intro b hb
      simpa only [umbenennen, Function.comp_apply, s.links] using
        h.2 (s.hin b) ((s.rand x b).mpr hb)
  · intro h
    constructor
    · intro a ha
      have g := (randZurueck s a (s.hin x)).mpr ha
      rw [s.links] at g
      exact h.1 _ g
    · intro b hb
      have g := (randZurueck s (s.hin x) b).mpr hb
      rw [s.links] at g
      exact h.2 _ g

end

variable (test)
theorem transportSchritt (F : Form Z) (x : Z) :
    umbenennen s (schritt R test F x) = schritt R test (umbenennen s F) (s.hin x) := by
  cases test F x with
  | isTrue h =>
    rw [erlaubt R test F x h, erlaubt R test _ _ ((freigabe s F x).mpr h)]
    funext y
    have e : s.zurueck y = x ↔ y = s.hin x :=
      ⟨fun hy => by rw [← hy, s.rechts], fun hy => by rw [hy,s.links]⟩
    simp [umbenennen, wechsel, e]
  | isFalse h =>
    rw [gesperrt R test F x h, gesperrt R test _ _ (fun g => h ((freigabe s F x).mp g))]

theorem transportWort (F : Form Z) (w : List Z) :
    umbenennen s (folge R test F w) =
    folge R test (umbenennen s F) (w.map s.hin) := by
  induction w generalizing F with
  | nil => rfl
  | cons x w ih =>
    change umbenennen s (folge R test (schritt R test F x) w) =
      folge R test (schritt R test (umbenennen s F) (s.hin x)) (w.map s.hin)
    rw [ih, transportSchritt]

end Dynamik
#print axioms Dynamik.wortErhaelt
#print axioms Dynamik.verketten
#print axioms Dynamik.rueckwaerts
#print axioms Dynamik.inverseLinks
#print axioms Dynamik.inverseRechts
#print axioms Dynamik.gleichheit
#print axioms Dynamik.gruppengesetze
#print axioms Dynamik.rechtswirkung
#print axioms Dynamik.randZurueck
#print axioms Dynamik.rahmenErhaelt
#print axioms Dynamik.freigabe
#print axioms Dynamik.transportSchritt
#print axioms Dynamik.transportWort

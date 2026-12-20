import Std

/-! Eine abgeleitete Darstellung zweier Belegungen auf demselben Träger.
    Dieses Modul erweitert weder Schriftzeichen noch Befehle der Alpha.
    Die Reihenfolge der beiden Quellen ist Teil der Information. -/
namespace Zwischenform
universe u
variable {Z : Type u}
abbrev Form (Z : Type u) := Z → Bool
abbrev Paar (Z : Type u) := Form Z × Form Z

def zusammen (F G : Form Z) : Paar Z := (F, G)
def traeger (P : Paar Z) : Form Z := fun z => P.1 z || P.2 z

inductive Herkunft where
  | abwesend | nurLinks | nurRechts | beide
  deriving DecidableEq, Repr

def quelle : Bool → Bool → Herkunft
  | false, false => .abwesend
  | true, false => .nurLinks
  | false, true => .nurRechts
  | true, true => .beide

def lesen : Herkunft → Bool × Bool
  | .abwesend => (false,false)
  | .nurLinks => (true,false)
  | .nurRechts => (false,true)
  | .beide => (true,true)

def herkunft (P : Paar Z) : Z → Herkunft := fun z => quelle (P.1 z) (P.2 z)
def sichtbar (H : Z → Herkunft) : Form Z := fun z =>
  match H z with
  | .abwesend => false
  | _ => true

def zurueck (H : Z → Herkunft) : Paar Z :=
  (fun z => (lesen (H z)).1, fun z => (lesen (H z)).2)

theorem projektionen (F G : Form Z) :
    (zusammen F G).1 = F ∧ (zusammen F G).2 = G := ⟨rfl,rfl⟩

theorem vereinigung (F G : Form Z) :
    traeger (zusammen F G) = (fun z => F z || G z) := rfl

theorem sichtbareForm (P : Paar Z) :
    sichtbar (herkunft P) = traeger P := by
  funext z
  unfold sichtbar herkunft traeger
  cases P.1 z <;> cases P.2 z <;> rfl

theorem rekonstruktion (P : Paar Z) : zurueck (herkunft P) = P := by
  apply Prod.ext <;> funext z <;>
    simp only [zurueck, herkunft] <;> cases P.1 z <;> cases P.2 z <;> rfl

theorem vollstaendig (H : Z → Herkunft) : herkunft (zurueck H) = H := by
  funext z
  simp only [herkunft,zurueck]
  cases H z <;> rfl

/-- Auf einer einzigen Stelle können drei verschiedene Quellpaare
    dieselbe sichtbare Belegung erzeugen. -/
def einzeln (h : Herkunft) : Paar Unit := zurueck (fun _ => h)

theorem dreiUrbilder :
    let l := einzeln .nurLinks
    let r := einzeln .nurRechts
    let b := einzeln .beide
    traeger l = traeger r ∧ traeger r = traeger b ∧
    traeger l () = true ∧ l ≠ r ∧ l ≠ b ∧ r ≠ b :=
  ⟨rfl, rfl, rfl,
    fun h => Bool.noConfusion (show true = false from congrArg (fun p : Paar Unit => p.1 ()) h),
    fun h => Bool.noConfusion (show false = true from congrArg (fun p : Paar Unit => p.2 ()) h),
    fun h => Bool.noConfusion (show false = true from congrArg (fun p : Paar Unit => p.1 ()) h)⟩

theorem keinRueckweg [Nonempty Z] :
    ¬ ∃ d : Form Z → Paar Z, ∀ P : Paar Z, d (traeger P) = P := by
  rintro ⟨d,h⟩
  obtain ⟨z⟩ := ‹Nonempty Z›
  let l : Paar Z := (fun _ => true, fun _ => false)
  let r : Paar Z := (fun _ => false, fun _ => true)
  have he : traeger l = traeger r := rfl
  have g : l = r := (h l).symm.trans ((congrArg d he).trans (h r))
  exact Bool.noConfusion (show true = false from congrArg (fun p : Paar Z => p.1 z) g)

end Zwischenform

#print axioms Zwischenform.projektionen
#print axioms Zwischenform.vereinigung
#print axioms Zwischenform.sichtbareForm
#print axioms Zwischenform.rekonstruktion
#print axioms Zwischenform.vollstaendig
#print axioms Zwischenform.dreiUrbilder
#print axioms Zwischenform.keinRueckweg

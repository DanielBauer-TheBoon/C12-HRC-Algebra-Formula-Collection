import Lokal

/-! Eine Rand-vor-Inhalt-Liste der gesamten endlichen Zelle genügt,
um jede gültige Belegung durch Auswahl ihrer Einträge herzuleiten. -/
namespace Aufbau
open Lokal
universe u
variable {Z : Type u} (R : Z → Z → Prop)

/-- Ein Plan führt jede Zelle höchstens einmal, nach allen ihren Rändern. -/
inductive Plan : List Z → Prop where
  | start : Plan []
  | weiter (w : List Z) (x : Z) (vor : Plan w) (neu : x ∉ w)
      (rand : ∀ a, R a x → a ∈ w) : Plan (w ++ [x])

theorem auswahl {w : List Z} (p : Plan R w) (F : Form Z) (ok : Gueltig R F) :
    Plan R (w.filter F) := by
  induction p with
  | start => exact .start
  | weiter w x _ neu rand ih =>
    rw [List.filter_append]
    cases h : F x with
    | false => simpa [h] using ih
    | true =>
      simp only [List.filter_cons, h, ↓reduceIte, List.filter_nil]
      exact .weiter _ _ ih (fun hx => neu (List.mem_filter.mp hx).1)
        (fun a ha => List.mem_filter.mpr ⟨rand a ha, ok a x ha h⟩)

def leer : Form Z := fun _ => false

variable [DecidableEq Z] (test : ∀ F x, Decidable (Frei R F x))
  (irr : ∀ a, ¬ R a a)

include irr in
theorem planWirkt {w : List Z} (p : Plan R w) :
    Gueltig R (folge R test leer w) ∧
    ∀ z, folge R test leer w z = true ↔ z ∈ w := by
  induction p with
  | start =>
    constructor
    · intro a b _ hb
      contradiction
    · intro z
      simp [folge, leer]
  | weiter w x _ neu rand ih =>
    let F := folge R test leer w
    have hx : F x = false := by
      cases h : F x with
      | false => rfl
      | true => exact False.elim (neu ((ih.2 x).mp h))
    have frei : Frei R F x := by
      constructor
      · exact fun a ha => (ih.2 a).mpr (rand a ha)
      · intro b hb
        cases h : F b with
        | false => rfl
        | true =>
          have k : F x = true := ih.1 x b hb h
          rw [hx] at k
          contradiction
    have step : folge R test leer (w ++ [x]) = schritt R test F x := by
      unfold folge
      rw [List.foldl_append]
      rfl
    rw [step]
    refine ⟨erhaltung R test irr F x ih.1, ?_⟩
    rw [erlaubt R test F x frei]
    intro z
    by_cases h : z = x
    · subst z
      simp [wechsel,hx]
    · have hF : F z = true ↔ z ∈ w := ih.2 z
      simpa [wechsel,h] using hF

variable (w : List Z) (plan : Plan R w) (voll : ∀ z, z ∈ w)
include irr plan voll

theorem gemeinsameHerleitung (F : Form Z) (ok : Gueltig R F) :
    folge R test leer (w.filter F) = F := by
  have p := planWirkt R test irr (auswahl R plan F ok)
  funext z
  have h := p.2 z
  simp only [List.mem_filter, voll z, true_and] at h
  exact Bool.eq_iff_iff.mpr h

theorem transitiv (F G : Form Z) (hf : Gueltig R F) (hg : Gueltig R G) :
    folge R test F ((w.filter F).reverse ++ w.filter G) = G := by
  have back : folge R test F (w.filter F).reverse = leer := by
    have k := umkehrfolge R test irr leer (w.filter F)
    rw [gemeinsameHerleitung R test irr w plan voll F hf] at k
    exact k
  change List.foldl (schritt R test) F _ = G
  rw [List.foldl_append]
  change folge R test (folge R test F _) _ = G
  rw [back]
  exact gemeinsameHerleitung R test irr w plan voll G hg

end Aufbau
#print axioms Aufbau.auswahl
#print axioms Aufbau.planWirkt
#print axioms Aufbau.gemeinsameHerleitung
#print axioms Aufbau.transitiv

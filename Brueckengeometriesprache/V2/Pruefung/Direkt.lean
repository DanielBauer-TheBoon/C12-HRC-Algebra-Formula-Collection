import Aufbau

namespace Direkt
open Aufbau Lokal
universe u
variable {Z : Type u} (R : Z → Z → Prop) [DecidableEq Z]
  (test : ∀ F x, Decidable (Frei R F x)) (irr : ∀ a, ¬ R a a)

def zusatz (w : List Z) (F : Form Z) := w.filter (fun z => !F z)

include irr in
theorem ergaenzen (F : Form Z) (ok : Gueltig R F) {w : List Z} (p : Plan R w) :
    Gueltig R (folge R test F (zusatz w F)) ∧
    ∀ z, folge R test F (zusatz w F) z = true ↔ F z = true ∨ z ∈ w := by
  induction p with
  | start =>
    refine ⟨ok, ?_⟩
    intro z
    simp [zusatz, folge]
  | weiter w x _ neu rand ih =>
    let H := folge R test F (zusatz w F)
    cases e : F x with
    | true =>
      have skip : zusatz (w ++ [x]) F = zusatz w F := by
        simp [zusatz,List.filter_append,e]
      rw [skip]
      refine ⟨ih.1, ?_⟩
      intro z
      rw [ih.2 z]
      by_cases h : z = x
      · subst z; simp [e]
      · simp [h]
    | false =>
      have hx : H x = false := by
        cases h : H x with
        | false => rfl
        | true =>
          have k := (ih.2 x).mp h
          simp [e,neu] at k
      have frei : Frei R H x := by
        constructor
        · exact fun a ha => (ih.2 a).mpr (.inr (rand a ha))
        · intro b hb
          cases h : H b with
          | false => rfl
          | true =>
            have k : H x = true := ih.1 x b hb h
            rw [hx] at k
            contradiction
      have step : folge R test F (zusatz (w ++ [x]) F) = schritt R test H x := by
        simp [zusatz,folge,List.filter_append,e,List.foldl_append,H]
      rw [step]
      refine ⟨erhaltung R test irr H x ih.1, ?_⟩
      rw [erlaubt R test H x frei]
      intro z
      by_cases h : z = x
      · subst z; simp [wechsel,hx]
      · have hH : H z = true ↔ F z = true ∨ z ∈ w := ih.2 z
        simpa [wechsel,h] using hH

def fehlend (w : List Z) (F G : Form Z) := zusatz (w.filter G) F
def weg (w : List Z) (F G : Form Z) :=
  fehlend w F G ++ (fehlend w G F).reverse

variable (w : List Z) (plan : Plan R w) (voll : ∀ z, z ∈ w)
include irr plan voll

theorem vereinigung (F G : Form Z) (hf : Gueltig R F) (hg : Gueltig R G) :
    folge R test F (fehlend w F G) = fun z => F z || G z := by
  have p := ergaenzen R test irr F hf (auswahl R plan G hg)
  funext z
  apply Bool.eq_iff_iff.mpr
  simpa [fehlend,List.mem_filter,voll z] using p.2 z

theorem direkt (F G : Form Z) (hf : Gueltig R F) (hg : Gueltig R G) :
    folge R test F (weg w F G) = G := by
  have gleich : folge R test F (fehlend w F G) = folge R test G (fehlend w G F) := by
    rw [vereinigung R test irr w plan voll F G hf hg,
        vereinigung R test irr w plan voll G F hg hf]
    funext z
    exact Bool.or_comm _ _
  unfold weg folge
  rw [List.foldl_append]
  change folge R test (folge R test F (fehlend w F G)) (fehlend w G F).reverse = G
  rw [gleich]
  exact umkehrfolge R test irr G (fehlend w G F)

end Direkt

#print axioms Direkt.ergaenzen
#print axioms Direkt.vereinigung
#print axioms Direkt.direkt

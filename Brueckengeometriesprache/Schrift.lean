import Algebra

/-! Die skalare Teilsprache der Formsprache.
Die Eingabeplätze werden vorab typisiert. Beim Einzelwert steht Platz 0 für die
Identität. Beim Paar stehen 0 und 1 für den ersten und zweiten Teil.
Das Rechenmuster ist links, rechts, Gabel, Rechenzeichen, Folge. -/
namespace Formsprache
open Grundalgebra

inductive Zeichen where
  | zahl (q : Q)
  | platz (n : Nat)
  | gabel
  | funktion (op : Op)
  | folge
  deriving Repr, DecidableEq

def schreibe : Term → List Zeichen
 | .konst q => [.zahl q]
 | .var n => [.platz n]
 | .bin op a b =>
    schreibe a ++ (schreibe b ++ [.gabel, .funktion op, .folge])

def lese : List Zeichen → List Term → Option (List Term)
 | [], s => some s
 | .zahl q :: w, s => lese w (.konst q :: s)
 | .platz n :: w, s => lese w (.var n :: s)
 | .gabel :: .funktion op :: .folge :: w, b :: a :: s =>
      lese w (.bin op a b :: s)
 | _, _ => none

def term (w : List Zeichen) : Option Term :=
 match lese w [] with
 | some [t] => some t
 | _ => none

theorem leseschritt (t : Term) (w : List Zeichen) (s : List Term) :
  lese (schreibe t ++ w) s = lese w (t :: s) := by
  induction t generalizing w s with
  | konst => rfl
  | var => rfl
  | bin op a b ha hb =>
    rw [schreibe, List.append_assoc, List.append_assoc, ha, hb]
    rfl

theorem ruecklesen (t : Term) : term (schreibe t) = some t := by
  have h := leseschritt t [] []
  rw [List.append_nil] at h
  unfold term
  rw [h]
  rfl

theorem eindeutig {u v : Term} (h : schreibe u = schreibe v) : u = v := by
  have t := congrArg term h
  rw [ruecklesen, ruecklesen] at t
  exact Option.some.inj t

def ausfuehren (env : Belegung) (w : List Zeichen) : Option Q :=
  (term w).bind fun t => Grundalgebra.postfix env (kompiliere t)

theorem werttreu (env : Belegung) (t : Term) :
    ausfuehren env (schreibe t) = direkt env t := by
  unfold ausfuehren
  rw [ruecklesen]
  exact korrekt env t

end Formsprache
#print axioms Formsprache.leseschritt
#print axioms Formsprache.ruecklesen
#print axioms Formsprache.eindeutig
#print axioms Formsprache.werttreu

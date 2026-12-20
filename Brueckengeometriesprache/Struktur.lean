import Algebra

/-! Laufzeitvergleich für die fünf kombinativen Zeichen. Im Unterschied zum
skalaren Wort kann eine Gabel hier auch ein Paar als Endergebnis haben. -/
namespace Struktur
open Grundalgebra

inductive Wert where
  | skalar (q : Q)
  | paar (a b : Wert)
  deriving Repr

abbrev Weg := Wert → Option Wert

def funktion (op : Op) : Weg
  | .paar (.skalar a) (.skalar b) => (rechne op a b).map Wert.skalar
  | _ => none

def atom (s : String) : Option Weg :=
  match s with
  | "=" => some some
  | "<1" => some fun v => match v with | .paar a _ => some a | _ => none
  | "<2" => some fun v => match v with | .paar _ b => some b | _ => none
  | "+" => some (funktion .plus)
  | "−" => some (funktion .minus)
  | "×" => some (funktion .mal)
  | "÷" => some (funktion .geteilt)
  | z => z.toInt?.map fun k => fun _ => some (.skalar (ganz k))

def bauen : List String → List Weg → Option Weg
  | [], [w] => some w
  | [], _ => none
  | "&" :: r, b :: a :: s => bauen r ((fun x => do
      let l ← a x
      let v ← b x
      return .paar l v) :: s)
  | ">" :: r, b :: a :: s => bauen r ((fun x => (a x).bind b) :: s)
  | t :: r, s => (atom t).bind fun f => bauen r (f :: s)

def ausgabe (w : String) (x : Wert) : Option Wert :=
  (bauen (w.splitOn " ") []).bind fun f => f x

def test : Bool := Id.run do
  let x : Wert := .skalar ⟨3, 2, by decide⟩
  let ziel := fun w n d =>
    match ausgabe w x, bruch n d with
    | some (.skalar a), some b => gleich a b
    | _, _ => false
  let zweig := match ausgabe "= 2 &" x with
    | some (.paar (.skalar a) (.skalar b)) => gleich a ⟨3,2,by decide⟩ && gleich b (ganz 2)
    | _ => false
  return ziel "=" 3 2 && zweig && ziel "= = & × >" 9 4 &&
    ziel "= 2 & <1 >" 3 2 && ziel "= 2 & <2 >" 2 1 &&
    ziel "= 2 & + >" 7 2 && ziel "= 2 & − >" (-1) 2 &&
    ziel "= 2 & × >" 3 1 && ziel "= 2 & ÷ >" 3 4 &&
    (ausgabe "<1" x).isNone && (ausgabe "= 0 & ÷ >" x).isNone
end Struktur

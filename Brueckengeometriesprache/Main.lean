import Gesamt
import Struktur

open Grundalgebra Formsprache Sprachtabelle
namespace Anwendung

def rational (s : String) : Option Q := do
  match s.splitOn "/" with
  | [z] => return ganz (← z.toInt?)
  | [z,n] => bruch (← z.toInt?) (← n.toNat?)
  | _ => none

def eingaben (s : String) : Option (List Q) :=
  if s == "_" then some [] else (s.splitOn ",").mapM rational

def zeichen (n : Nat) (s : String) : Option Zeichen := do
  match s with
  | "=" => if n == 1 then some (.platz 0) else none
  | "<1" => if n == 2 then some (.platz 0) else none
  | "<2" => if n == 2 then some (.platz 1) else none
  | ">" => some .folge
  | "&" => some .gabel
  | "+" => some (.funktion .plus)
  | "−" => some (.funktion .minus)
  | "×" => some (.funktion .mal)
  | "÷" => some (.funktion .geteilt)
  | _ => return .zahl (ganz (← s.toInt?))

def bit (c : Char) : Option Bool :=
  if c == '0' then some false else if c == '1' then some true else none

def pruefe (p : Probe) (line : String) : Except String String := do
  let [i,eingabe,w,soll,bin] := line.splitOn "\t" | throw "Spaltenzahl"
  if i != p.id then throw "Kennung oder Reihenfolge"
  if eingabe != p.args then throw "Eingabe"
  let some env := eingaben eingabe | throw "Eingabetyp"
  let ρ : Belegung := fun j => env.getD j (ganz 0)
  let some wort := (w.splitOn " ").mapM (zeichen env.length) | throw "Zeichen oder Eingabetyp"
  let some t := term wort | throw "Syntax"
  if t != p.ausdruck || schreibe t != wort then throw "Term oder Rückschrift"
  let some q := rational soll | throw "Zahl oder Nenner"
  if !(gleich q p.ziel) then throw "Sollwert"
  if !(trifft (direkt ρ t) q) then throw "Grundalgebra"
  let eing : Struktur.Wert := match env with
    | [a,b] => .paar (.skalar a) (.skalar b)
    | [a] => .skalar a
    | _ => .skalar (ganz 0)
  let some (.skalar ergebnis) := Struktur.ausgabe w eing | throw "Struktur"
  if !gleich ergebnis q then throw "Wert der Strukturschrift"
  if !(trifft (ausfuehren ρ wort) q) then throw "Schrift"
  let some bits := bin.toList.mapM bit | throw "Bitzeichen"
  if bits != Binaer.encode (kompiliere t) then throw "Bitvergleich"
  if Binaer.decode bits != some (kompiliere t) then throw "Rückweg"
  if !(trifft (Binaer.auswerten ρ bits) q) then throw "Auswertung"
  if !(trifft (uebertragen ρ wort) q) then throw "Durchlauf"
  return s!"{i} | {soll} | {bits.length} Bit | OK"

def schutz : Bool := Id.run do
  let t := Term.bin .geteilt (.konst (ganz 7)) (.var 0)
  let p := Binaer.encode (kompiliere t)
  let z := Binaer.zellEncode [true,false,true]
  return (uebertragen (fun _ => ganz 0) (schreibe t)).isNone &&
    (rational "2/0").isNone && (rational "2/-3").isNone &&
    (term [.gabel]).isNone && (term [.platz 0, .platz 0]).isNone &&
    (zeichen 2 "=").isNone && (zeichen 1 "<1").isNone &&
    (Binaer.decode z).isNone && (Binaer.zellDecode p).isNone &&
    (Binaer.zellDecode z == some [true,false,true]) &&
    ((List.range p.length).all fun n => (Binaer.decode (p.take n)).isNone) &&
    (Binaer.decode (p ++ [true])).isNone

end Anwendung

def main (args : List String) : IO UInt32 := do
  let path := args.headD "Sprachtabelle.tsv"
  let text ← IO.FS.readFile path
  let rows := ((text.replace "\r\n" "\n").trimRight.splitOn "\n")
  if rows.head? != some "ID\tEingabe\tFormsprache\tSoll\tBits" || rows.length != alle.length + 1 then
    IO.eprintln "FEHLER | Kopf oder Umfang"
    return 1
  if !Gesamt.paarweise Gesamt.gelesen alle Gesamt.referenz then
    IO.eprintln "FEHLER | Gesamtvergleich"
    return 1
  IO.println "Gesamtvergleich | 39 unabhängige Referenzwerte | OK"
  if !Gesamt.gegenprobe then
    IO.eprintln "FEHLER | Gekoppelte Fehlprobe"
    return 1
  IO.println "K04.a | Falsche Rechnung mit passendem falschem Sollwert erkannt | OK"
  if !Struktur.test then
    IO.eprintln "FEHLER | Zeichen"
    return 1
  IO.println "Zeichentafel | 5 Struktur- und 4 Rechenzeichen | OK"
  if !Anwendung.schutz then
    IO.eprintln "FEHLER | Schutzprobe"
    return 1
  for (p,s) in alle.zip rows.tail! do
    match Anwendung.pruefe p s with
    | .error msg =>
      IO.eprintln s!"FEHLER | {p.id} | {msg}"
      return 1
    | .ok ok => IO.println ok
  IO.println s!"PASS | {alle.length} Rechenwege | 16 Referenzfälle | Schutzprobe"
  return 0

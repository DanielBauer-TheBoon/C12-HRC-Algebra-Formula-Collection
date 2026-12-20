import Algebra

/-! Binäre Übertragung der Grundalgebra. Der Quelltext ist UTF-8.
Die Daten sind Bitlisten. In der Textausgabe steht 0 für false und 1 für true.

Das erste Bit wählt das Format. Auf 0 folgen die Zahl der Zellen und genau
ein Belegungsbit je Zelle in vereinbarter Reihenfolge. Auf 1 folgen die Zahl
der Befehle und die vollständige Postfixfolge. Beide Leser verlangen das
exakte Ende der Nachricht. Ein Zellcode legt keine räumlichen Achsen fest.

Natürliche Zahlen sind selbstbegrenzend. Für 0 schreibt man 0, für n+1
zuerst 1, dann das niederwertigste Bit von n, dann den Code von n div 2.
Der Platzbedarf wächst logarithmisch. Alle Felder stehen in Leserichtung.
-/
namespace Binaer
open Grundalgebra

abbrev Bits := List Bool

def bittext (bits : Bits) : String :=
  String.mk (bits.map fun b => if b then '1' else '0')

def schreibeNat (n : Nat) (rest : Bits) : Bits :=
  match n with
  | 0 => false :: rest
  | k + 1 => true :: decide (k % 2 = 1) :: schreibeNat (k / 2) rest
termination_by n
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

def liesNat : Bits → Option (Nat × Bits)
  | false :: rest => some (0, rest)
  | true :: b :: rest =>
    match liesNat rest with
    | none => none
    | some (m, r) => some (2 * m + (if b then 1 else 0) + 1, r)
  | _ => none

theorem zahl_zurueck (n : Nat) (rest : Bits) :
    liesNat (schreibeNat n rest) = some (n, rest) := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    cases n with
    | zero => rw [schreibeNat, liesNat]
    | succ k =>
      rw [schreibeNat, liesNat, ih (k / 2) (by omega)]
      by_cases h : k % 2 = 1 <;> simp [h] <;> omega

def zellEncode (z : Bits) : Bits := false :: schreibeNat z.length z

def zellDecode : Bits → Option Bits
  | false :: r =>
    match liesNat r with
    | some (n, z) => if z.length = n then some z else none
    | none => none
  | _ => none

theorem zellen_zurueck (z : Bits) : zellDecode (zellEncode z) = some z := by
  simp [zellEncode, zellDecode, zahl_zurueck]

/-- Vorzeichen 0 mit k für den Zähler k, Vorzeichen 1 mit k für −(k+1).
Beim Nenner speichert man d−1. So gibt es weder negative Null noch Nenner 0. -/
def schreibeQ (q : Q) (rest : Bits) : Bits :=
  match q.num with
  | .ofNat k => false :: schreibeNat k (schreibeNat (q.den - 1) rest)
  | .negSucc k => true :: schreibeNat k (schreibeNat (q.den - 1) rest)

def liesQ : Bits → Option (Q × Bits)
  | [] => none
  | s :: w =>
    match liesNat w with
    | none => none
    | some (k, r) =>
      match liesNat r with
      | none => none
      | some (m, t) =>
        some (⟨if s then Int.negSucc k else Int.ofNat k, m+1, Nat.succ_pos m⟩, t)

theorem bruch_zurueck (q : Q) (rest : Bits) :
    liesQ (schreibeQ q rest) = some (q, rest) := by
  rcases q with ⟨z, d, h⟩
  cases d with
  | zero => omega
  | succ d => cases z <;> simp [schreibeQ, liesQ, zahl_zurueck]

/-- 00 für einen Bruch, 01 für eine Variablennummer.
100, 101, 110, 111 für Addition, Subtraktion, Multiplikation, Division. -/
def schreibeBefehl (b : Befehl) (r : Bits) : Bits :=
  match b with
  | .wert q => false :: false :: schreibeQ q r
  | .lade i => false :: true :: schreibeNat i r
  | .rechne .plus => true :: false :: false :: r
  | .rechne .minus => true :: false :: true :: r
  | .rechne .mal => true :: true :: false :: r
  | .rechne .geteilt => true :: true :: true :: r

def liesBefehl : Bits → Option (Befehl × Bits)
  | false :: false :: w =>
    match liesQ w with
    | some (q, r) => some (.wert q, r)
    | none => none
  | false :: true :: w =>
    match liesNat w with
    | some (i, r) => some (.lade i, r)
    | none => none
  | true :: false :: false :: r => some (.rechne .plus, r)
  | true :: false :: true :: r => some (.rechne .minus, r)
  | true :: true :: false :: r => some (.rechne .mal, r)
  | true :: true :: true :: r => some (.rechne .geteilt, r)
  | _ => none

theorem befehl_zurueck (b : Befehl) (r : Bits) :
    liesBefehl (schreibeBefehl b r) = some (b, r) := by
  cases b with
  | wert => simp [schreibeBefehl, liesBefehl, bruch_zurueck]
  | lade => simp [schreibeBefehl, liesBefehl, zahl_zurueck]
  | rechne op => cases op <;> rfl

def liesFolge : Nat → Bits → Option (List Befehl × Bits)
  | 0, w => some ([], w)
  | n+1, w =>
    match liesBefehl w with
    | none => none
    | some (b, r) =>
      match liesFolge n r with
      | none => none
      | some (p, t) => some (b :: p, t)

theorem folge_zurueck (p : List Befehl) (r : Bits) :
    liesFolge p.length (p.foldr schreibeBefehl r) = some (p, r) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [liesFolge, befehl_zurueck, ih]

def encode (p : List Befehl) : Bits :=
  true :: schreibeNat p.length (p.foldr schreibeBefehl [])

def decode : Bits → Option (List Befehl)
  | true :: w =>
    match liesNat w with
    | none => none
    | some (n, r) =>
      match liesFolge n r with
      | some (p, []) => some p
      | _ => none
  | _ => none

theorem getrennt (p : List Befehl) (z : Bits) :
    decode (zellEncode z) = none ∧ zellDecode (encode p) = none := by
  exact ⟨rfl, rfl⟩

theorem programm_zurueck (p : List Befehl) : decode (encode p) = some p := by
  simp [decode, encode, zahl_zurueck, folge_zurueck]

theorem term_zurueck (t : Term) :
    decode (encode (kompiliere t)) = some (kompiliere t) :=
  programm_zurueck _

def auswerten (ρ : Belegung) (bits : Bits) : Option Q :=
  (decode bits).bind (Grundalgebra.postfix ρ)

/-- Auch die Nullsperre eines beliebig tiefen Teilterms bleibt erhalten. -/
theorem auswertung_korrekt (ρ : Belegung) (t : Term) :
    auswerten ρ (encode (kompiliere t)) = direkt ρ t := by
  unfold auswerten
  rw [term_zurueck]
  exact Grundalgebra.korrekt ρ t

end Binaer

#print axioms Binaer.zahl_zurueck
#print axioms Binaer.zellen_zurueck
#print axioms Binaer.bruch_zurueck
#print axioms Binaer.befehl_zurueck
#print axioms Binaer.folge_zurueck
#print axioms Binaer.getrennt
#print axioms Binaer.programm_zurueck
#print axioms Binaer.term_zurueck
#print axioms Binaer.auswertung_korrekt

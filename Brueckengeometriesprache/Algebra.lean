import Std

/-! Grundalgebra. Der Übersetzungssatz gilt für beliebige Terme und Belegungen.
Die Stapelmaschine arbeitet mit exakten Brüchen, ohne vorherige Kürzung. -/
namespace Grundalgebra

structure Q where
  num : Int
  den : Nat
  pos : 0 < den
  deriving Repr, DecidableEq

def ganz (z : Int) : Q := ⟨z, 1, by decide⟩

def bruch (z : Int) (n : Nat) : Option Q :=
  if h : 0 < n then some ⟨z, n, h⟩ else none

/-- Wertgleichheit zweier möglicherweise verschieden geschriebener Brüche. -/
def gleich (a b : Q) : Bool :=
  decide (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den)

inductive Op where
  | plus | minus | mal | geteilt
  deriving Repr, DecidableEq

/-- Bei Division bleibt der Nenner positiv. Eine Null im Divisor sperrt die Rechnung. -/
def rechne (op : Op) (a b : Q) : Option Q :=
  match op with
  | .plus => some ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den,
                    a.den * b.den, Nat.mul_pos a.pos b.pos⟩
  | .minus => some ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den,
                     a.den * b.den, Nat.mul_pos a.pos b.pos⟩
  | .mal => some ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.pos b.pos⟩
  | .geteilt =>
    if h : b.num = 0 then none
    else some ⟨if b.num < 0 then -(a.num * Int.ofNat b.den) else a.num * Int.ofNat b.den,
               a.den * b.num.natAbs, Nat.mul_pos a.pos (by omega)⟩

theorem nullsperre (a b : Q) : rechne .geteilt a b = none ↔ b.num = 0 := by
  by_cases h : b.num = 0 <;> simp [rechne, h]

inductive Term where
  | konst (q : Q)
  | var (i : Nat)
  | bin (op : Op) (l r : Term)
  deriving Repr, DecidableEq

abbrev Belegung := Nat → Q

def direkt (ρ : Belegung) : Term → Option Q
  | .konst q => some q
  | .var i => some (ρ i)
  | .bin op l r =>
    match direkt ρ l with
    | none => none
    | some a =>
      match direkt ρ r with
      | none => none
      | some b => rechne op a b

inductive Befehl where
  | wert (q : Q)
  | lade (i : Nat)
  | rechne (op : Op)
  deriving Repr, DecidableEq

def kompiliere : Term → List Befehl
  | .konst q => [.wert q]
  | .var i => [.lade i]
  | .bin op l r => kompiliere l ++ (kompiliere r ++ [.rechne op])

/-- Der rechte Operand liegt oben. Fehlende Operanden sperren die Ausführung. -/
def lauf (ρ : Belegung) : List Befehl → List Q → Option (List Q)
  | [], s => some s
  | .wert q :: p, s => lauf ρ p (q :: s)
  | .lade i :: p, s => lauf ρ p (ρ i :: s)
  | .rechne op :: p, b :: a :: s =>
    match rechne op a b with
    | none => none
    | some q => lauf ρ p (q :: s)
  | .rechne _ :: _, _ => none

/-- Eine vollständige Rechnung endet mit genau einem Ergebnis. -/
def «postfix» (ρ : Belegung) (p : List Befehl) : Option Q :=
  match lauf ρ p [] with
  | some [q] => some q
  | _ => none

/-- Jeder Teilterm bewahrt den bisherigen Stapel und legt seinen Wert obenauf.
Bei einer Sperre wird auch die Fortsetzung nicht mehr ausgeführt. -/
theorem fortsetzung (ρ : Belegung) (t : Term) (p : List Befehl) (s : List Q) :
    lauf ρ (kompiliere t ++ p) s =
      match direkt ρ t with
      | none => none
      | some q => lauf ρ p (q :: s) := by
  induction t generalizing p s with
  | konst => rfl
  | var => rfl
  | bin op l r hl hr =>
    rw [kompiliere, List.append_assoc, List.append_assoc, hl, direkt]
    cases direkt ρ l with
    | none => rfl
    | some a =>
      simp only [hr]
      cases direkt ρ r with
      | none => rfl
      | some b =>
        simp only [List.cons_append, List.nil_append, lauf]
        cases rechne op a b <;> rfl

/-- Gleichheit der Ergebnisse einschließlich aller gesperrten Rechnungen. -/
theorem korrekt (ρ : Belegung) (t : Term) :
    «postfix» ρ (kompiliere t) = direkt ρ t := by
  have h := fortsetzung ρ t [] []
  rw [List.append_nil] at h
  unfold «postfix»
  rw [h]
  cases direkt ρ t <;> rfl

theorem division_durch_null (ρ : Belegung) (l r : Term) (q : Q)
    (hr : direkt ρ r = some q) (hq : q.num = 0) :
    «postfix» ρ (kompiliere (.bin .geteilt l r)) = none := by
  rw [korrekt, direkt, hr]
  cases direkt ρ l <;> simp [rechne, hq]

end Grundalgebra

#print axioms Grundalgebra.nullsperre
#print axioms Grundalgebra.fortsetzung
#print axioms Grundalgebra.korrekt
#print axioms Grundalgebra.division_durch_null

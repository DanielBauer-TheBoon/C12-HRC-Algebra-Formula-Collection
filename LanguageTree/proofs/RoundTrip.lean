import Trace
import Observation
import Side

/- A small formal edition of the worked example. All numeric labels are
   data. Text input is restricted to eight exact, versioned sentences. -/
namespace RoundTrip
abbrev Pair := Nat × Nat
abbrev Slots := Nat × Nat × Nat

def takeSlots (w : Nat) : Slots :=
  (Observation.s00 w, Observation.m09 (Observation.state w 2),
    Observation.m09 (Observation.state w 5))

def transmitted (p : Pair) : Slots := takeSlots (p.1 ^^^ p.2)

def restore (slots : Slots) (m : Side.Message) : Option Pair := do
  let w ← Observation.recover slots.1 slots.2.1 slots.2.2
  if w ≠ Trace.target then return ← none
  let i ← Side.decode m
  Trace.undo i

theorem selected : takeSlots Trace.target = (0x033F,0x0104,0x0104) := by
  decide

theorem wordReturn : Observation.recover (takeSlots Trace.target).1
    (takeSlots Trace.target).2.1 (takeSlots Trace.target).2.2 =
    some Trace.target := by
  rw [selected]
  exact Observation.return033F

/-- All valid ordered pairs with this target, and all words in budget.
    Only the three observation identifiers must be delivered intact. -/
theorem wholeRoute (p : Pair) (hp : Trace.Valid p)
    (i : Fin 4) (hi : Trace.rank p = some i.val)
    (m : Side.Message) (len : m.length = 6)
    (holes : Side.gaps m ≤ 1) (bad : Side.errors (Side.encode i) m ≤ 1) :
    restore (transmitted p) m = some p := by
  have inv := Trace.roundTrip p hp
  rw [hi] at inv
  have hd := Side.recover i m len holes bad
  unfold restore transmitted
  rw [hp.2.2, wordReturn, hd]
  exact inv

theorem recovered :
    restore (0x033F,0x0104,0x0104) Side.received = some (0x0330,0x000F) := by
  unfold restore
  rw [Side.bookReturn]
  change ((Observation.recover 0x033F 0x0104 0x0104).bind _) = _
  rw [Observation.return033F]
  rfl

inductive Language where
  | en
  | de
  deriving DecidableEq

def bits (r : Fin 4) : String := ["00","01","10","11"].getD r.val ""
def term (n : Nat) : String :=
  if n = 0x000F then "000F" else if n = 0x0330 then "0330"
  else if n = 0x0CC0 then "0CC0" else if n = 0x0FFF then "0FFF" else "?"

def render (l : Language) (r : Fin 4) : String :=
  let p := (Trace.undo r.val).getD (0,0)
  let e := term p.1 ++ " ⊕ " ++ term p.2
  match l with
  | .en => "HRCQ-015.1 · core.en@1 · Sequence = " ++ e ++
      " · Result = 033F · Side bits = " ++ bits r
  | .de => "HRCQ-015.1 · core.de@1 · Folge = " ++ e ++
      " · Ergebnis = 033F · Seitenbits = " ++ bits r

def parse (l : Language) (s : String) : Option (Fin 4) :=
  Side.ranks.find? (fun r => render l r == s)

def translate (a b : Language) (s : String) : Option String :=
  (parse a s).map (render b)

theorem parseEnglish : ∀ i : Fin 4, parse .en (render .en i) = some i := by decide
theorem parseGerman : ∀ i : Fin 4, parse .de (render .de i) = some i := by decide

theorem backTranslation (i : Fin 4) :
    (translate .en .de (render .en i)).bind (translate .de .en) =
    some (render .en i) := by
  unfold translate
  rw [parseEnglish]
  change (parse .de (render .de i)).map (render .en) = _
  rw [parseGerman]
  rfl

def readSentence (l : Language) (s : String) : Option Pair := do
  let r ← parse l s
  Trace.undo r.val

def english : String :=
  "HRCQ-015.1 · core.en@1 · Sequence = 0330 ⊕ 000F · Result = 033F · Side bits = 01"
def german : String :=
  "HRCQ-015.1 · core.de@1 · Folge = 0330 ⊕ 000F · Ergebnis = 033F · Seitenbits = 01"

theorem printed : translate .en .de english = some german ∧
    translate .de .en german = some english ∧
    readSentence .en english = some (0x0330,0x000F) := by decide

def writeEnglish (p : Pair) : Option String := do
  let n ← Trace.rank p
  if h : n < 4 then some (render .en ⟨n,h⟩) else none

def back (s : String) : Option String := do
  let de ← translate .en .de s
  translate .de .en de

/-- The receiving end uses only the three labelled observations and
    the damaged side field. The controlled sentences are outputs. -/
theorem finalLine :
    ((restore (0x033F,0x0104,0x0104) Side.received).bind writeEnglish).bind back =
    some english := by
  rw [recovered]
  change back english = _
  unfold back
  rw [printed.1]
  exact printed.2.1

theorem noSilentRelabel :
    parse .en "HRCQ-015.1 · core.en@1 · Sequence = 0330 ⊕ 000F · Result = 033F · Side bits = 00" =
    none := by decide
/-- For every admissible ordered source there is a two-bit index whose
    entire admissible reception set returns the source and its text. -/
theorem complete (p : Pair) (hp : Trace.Valid p) :
    ∃ i : Fin 4, Trace.rank p = some i.val ∧
      ∀ m : Side.Message, m.length = 6 → Side.gaps m ≤ 1 →
        Side.errors (Side.encode i) m ≤ 1 →
        let out := ((restore (transmitted p) m).bind writeEnglish).bind back
        out = some (render .en i) ∧ out.bind (readSentence .en) = some p := by
  obtain ⟨n,hn,hi,hu⟩ := Trace.twoBits p hp
  let i : Fin 4 := ⟨n,hn⟩
  refine ⟨i,hi,?_⟩
  intro m len holes bad
  have hw : writeEnglish p = some (render .en i) := by
    unfold writeEnglish
    rw [hi]
    change (if h : n < 4 then some (render .en ⟨n,h⟩) else none) = _
    rw [dif_pos hn]
  have hb : back (render .en i) = some (render .en i) :=
    backTranslation i
  have ho : ((restore (transmitted p) m).bind writeEnglish).bind back =
      some (render .en i) := by
    rw [wholeRoute p hp i hi m len holes bad]
    change (writeEnglish p).bind back = _
    rw [hw]
    exact hb
  refine ⟨ho,?_⟩
  rw [ho]
  change readSentence .en (render .en i) = _
  unfold readSentence
  rw [parseEnglish]
  exact hu
end RoundTrip

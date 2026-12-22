import Lean

/-! Block 6b.0. Executable number-free JSON byte codec. Strings retain escape
spelling and objects retain key order. All admitted wire bytes are ASCII as in
the pinned Python writer. The proof covers arbitrary finite nesting. -/
namespace B6b.DIC

abbrev Bytes := List UInt8

inductive Piece where
  | plain (b : UInt8)
  | esc (b : UInt8)
  deriving Repr, DecidableEq, BEq

abbrev Spelling := List Piece

def renderPiece : Piece → Bytes
  | .plain b => [b]
  | .esc b => [92,b]

def printable (b : UInt8) : Bool := 32 ≤ b && b < 127 && b != 34 && b != 92
def hex (b : UInt8) : Bool := (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102) || (65 ≤ b && b ≤ 70)

def legalString : Spelling → Bool
  | [] => true
  | .plain b :: xs => printable b && legalString xs
  | .esc 117 :: .plain a :: .plain b :: .plain c :: .plain d :: xs =>
    hex a && hex b && hex c && hex d && legalString xs
  | .esc b :: xs => [34,47,92,98,102,110,114,116].contains b && legalString xs

/- Syntactic representation of a complete JSON text, with no floating-point or numeric tokens. -/
mutual
  inductive Value where
    | str (s : Spelling) | yes | no | null | arr0 | obj0
    | arr (head : Value) (tail : Elements)
    | obj (key : Spelling) (head : Value) (tail : Members)
    deriving Repr, BEq
  inductive Elements where
    | nil | cons (v : Value) (tail : Elements)
    deriving Repr, BEq
  inductive Members where
    | nil | cons (key : Spelling) (v : Value) (tail : Members)
    deriving Repr, BEq
end

inductive Token where
  | str (s : Spelling) | yes | no | null | ls | rs | lc | rc | comma | colon
  deriving Repr, DecidableEq

mutual
  def emit : Value → List Token → List Token
    | .str s, r => .str s :: r
    | .null, r => .null :: r
    | .yes, r => .yes :: r
    | .no, r => .no :: r
    | .arr0, r => .ls :: .rs :: r
    | .obj0, r => .lc :: .rc :: r
    | .arr h t, r => .ls :: emit h (emitElements t r)
    | .obj k h t, r => .lc :: .str k :: .colon :: emit h (emitMembers t r)
  def emitElements : Elements → List Token → List Token
    | .nil, r => .rs :: r
    | .cons h t, r => .comma :: emit h (emitElements t r)
  def emitMembers : Members → List Token → List Token
    | .nil, r => .rc :: r
    | .cons k h t, r => .comma :: .str k :: .colon :: emit h (emitMembers t r)
end

inductive Cell where
  | value (v : Value) | elements (s : Elements) | members (s : Members)
  | memberValue (v : Value) (s : Members)
abbrev Stack := List Cell
def reduce : Token → Stack → Option Stack
  | .str s, t => some (.value (.str s) :: t)
  | .yes, t => some (.value .yes :: t)
  | .no, t => some (.value .no :: t)
  | .null, t => some (.value .null :: t)
  | .rs, t => some (.elements .nil :: t)
  | .rc, t => some (.members .nil :: t)
  | .colon, .value v :: .members s :: t => some (.memberValue v s :: t)
  | .comma, .value v :: .elements s :: t => some (.elements (.cons v s) :: t)
  | .comma, .value (.str k) :: .memberValue v s :: t => some (.members (.cons k v s) :: t)
  | .ls, .elements .nil :: t => some (.value .arr0 :: t)
  | .ls, .value v :: .elements s :: t => some (.value (.arr v s) :: t)
  | .lc, .members .nil :: t => some (.value .obj0 :: t)
  | .lc, .value (.str k) :: .memberValue v s :: t => some (.value (.obj k v s) :: t)
  | _, _ => none

def parseTokens : List Token → Option Stack
  | [] => some []
  | h :: t => (parseTokens t).bind (reduce h)

mutual
  theorem parse_emit (v : Value) (r : List Token) (s : Stack) (h : parseTokens r = some s) :
      parseTokens (emit v r) = some (.value v :: s) := by
    cases v with
    | arr a b => simp only [emit, parseTokens, parse_emit a _ _ (parse_elements b _ _ h), Option.bind, reduce]
    | obj k a b => simp only [emit, parseTokens, parse_emit a _ _ (parse_members b _ _ h), Option.bind, reduce]
    | _ => simp [emit, parseTokens, h, reduce, Option.bind]
  theorem parse_elements (v : Elements) (r : List Token) (s : Stack) (h : parseTokens r = some s) :
      parseTokens (emitElements v r) = some (.elements v :: s) := by
    cases v with
    | nil => simp [emitElements, parseTokens, h, reduce, Option.bind]
    | cons a b => simp only [emitElements, parseTokens, parse_emit a _ _ (parse_elements b _ _ h), Option.bind, reduce]
  theorem parse_members (v : Members) (r : List Token) (s : Stack) (h : parseTokens r = some s) :
      parseTokens (emitMembers v r) = some (.members v :: s) := by
    cases v with
    | nil => simp [emitMembers, parseTokens, h, reduce, Option.bind]
    | cons k a b => simp only [emitMembers, parseTokens, parse_emit a _ _ (parse_members b _ _ h), Option.bind, reduce]
end

inductive Mode where
  | idle (rev : List Token)
  | quoted (pieces : Spelling) (rev : List Token)
  | escaped (pieces : Spelling) (rev : List Token)
  | word (next : Bytes) (tok : Token) (rev : List Token)
  | bad

def step : Mode → UInt8 → Mode
  | .bad, _ => .bad
  | .idle ts, b =>
    match b with
    | 9 | 10 | 13 | 32 => .idle ts
    | 34 => .quoted [] ts
    | 91 => .idle (.ls :: ts)
    | 93 => .idle (.rs :: ts)
    | 123 => .idle (.lc :: ts)
    | 125 => .idle (.rc :: ts)
    | 44 => .idle (.comma :: ts)
    | 58 => .idle (.colon :: ts)
    | 110 => .word [117,108,108] .null ts
    | 116 => .word [114,117,101] .yes ts
    | 102 => .word [97,108,115,101] .no ts
    | _ => .bad
  | .quoted ps ts, b =>
    if b = 34 then if legalString ps.reverse then .idle (.str ps.reverse :: ts) else .bad
    else if b = 92 then .escaped ps ts else .quoted (.plain b :: ps) ts
  | .escaped ps ts, b => .quoted (.esc b :: ps) ts
  | .word [] _ _, _ => .bad
  | .word (x :: xs) t ts, b => if x = b then
      if xs.isEmpty then .idle (t :: ts) else .word xs t ts else .bad

def render : Token → Bytes
  | .str s => [34] ++ s.bind renderPiece ++ [34]
  | .ls => [91] | .rs => [93] | .lc => [123] | .rc => [125]
  | .comma => [44] | .colon => [58]
  | .yes => [116,114,117,101] | .no => [102,97,108,115,101] | .null => [110,117,108,108]

def pieceSafe : Piece → Prop
  | .plain b => b ≠ 34 ∧ b ≠ 92
  | .esc _ => True

theorem scan_pieces (s p : Spelling) (ts : List Token) (h : ∀ a ∈ s, pieceSafe a) :
    (s.bind renderPiece).foldl step (.quoted p ts) = .quoted (s.reverse ++ p) ts := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih =>
    have head := h a (by simp)
    have tail : ∀ b ∈ s, pieceSafe b := fun b hb => h b (by simp [hb])
    cases a with
    | plain b =>
      obtain ⟨hb,hc⟩ := head
      simpa [List.bind, renderPiece, step, hb, hc, List.reverse_cons, List.append_assoc] using ih (.plain b :: p) tail
    | esc b =>
      simpa [List.bind, renderPiece, step, List.reverse_cons, List.append_assoc] using ih (.esc b :: p) tail

def tokenOK : Token → Prop
  | .str s => (∀ a ∈ s, pieceSafe a) ∧ legalString s = true
  | _ => True

theorem scan_render (t : Token) (ts : List Token) (h : tokenOK t) :
    (render t).foldl step (.idle ts) = .idle (t :: ts) := by
  cases t with
  | str s =>
    obtain ⟨safe, legal⟩ := h
    simp [render, List.foldl_append, scan_pieces s [] ts safe, step, legal]
  | _ => rfl

inductive Blank where
  | space | tab | lf | cr
  deriving Repr

def Blank.byte : Blank → UInt8
  | .space => 32 | .tab => 9 | .lf => 10 | .cr => 13

/-- Each slot gives the layout following one token. The compact layout is empty. -/
abbrev Layout := List (List Blank)
def renderTokens (layout : Layout) : List Token → Bytes
  | [] => [10]
  | h :: t => render h ++ ((layout.headD []).map Blank.byte) ++ renderTokens (layout.drop 1) t

theorem scan_layout (g : List Blank) (ts : List Token) :
    (g.map Blank.byte).foldl step (.idle ts) = .idle ts := by
  induction g with
  | nil => rfl
  | cons a g ih => cases a <;> exact ih

theorem scan_renderTokens (g : Layout) (ts acc : List Token) (h : ∀ a ∈ ts, tokenOK a) :
    (renderTokens g ts).foldl step (.idle acc) = .idle (ts.reverse ++ acc) := by
  induction ts generalizing acc g with
  | nil => rfl
  | cons a t ih =>
    simp only [renderTokens, List.foldl_append, scan_render a acc (h a (by simp)), scan_layout]
    simpa [List.reverse_cons, List.append_assoc] using ih (g.drop 1) (a :: acc) (fun b hb => h b (by simp [hb]))

def display (v : Value) (gap : Layout := []) : Bytes := renderTokens gap (emit v [])
def parseSyntax (bytes : Bytes) : Option Value := do
  let .idle ts := bytes.foldl step (.idle []) | none
  let [.value v] ← parseTokens ts.reverse | none
  return v

def Serializable (v : Value) : Prop := ∀ tok ∈ emit v [], tokenOK tok

private theorem parse_display (v : Value) (hv : Serializable v) (gap : Layout) :
    parseSyntax (display v gap) = some v := by
  simp [parseSyntax, display, scan_renderTokens gap (emit v []) [] hv, parse_emit v [] [] rfl]

/-- For admitted JSON strings this is their sequence of UTF-16 code units.
    Literal and escaped spellings of a key therefore collide. -/
def hexValue (b : UInt8) : Nat :=
  if b ≤ 57 then b.toNat - 48 else if b ≤ 70 then b.toNat - 55 else b.toNat - 87

def keyUnits : Spelling → List Nat
  | [] => []
  | .plain b :: xs => b.toNat :: keyUnits xs
  | .esc 117 :: .plain a :: .plain b :: .plain c :: .plain d :: xs =>
    (4096 * hexValue a + 256 * hexValue b + 16 * hexValue c + hexValue d) :: keyUnits xs
  | .esc b :: xs =>
    (match b with
     | 98 => 8 | 102 => 12 | 110 => 10 | 114 => 13 | 116 => 9
     | _ => b.toNat) :: keyUnits xs

mutual
  def uniqueKeys : Value → Bool
    | .arr h t => uniqueKeys h && uniqueElements t
    | .obj k h t => uniqueKeys h && uniqueMembers [keyUnits k] t
    | _ => true
  def uniqueElements : Elements → Bool
    | .nil => true
    | .cons h t => uniqueKeys h && uniqueElements t
  def uniqueMembers (seen : List (List Nat)) : Members → Bool
    | .nil => true
    | .cons k h t => !(seen.contains (keyUnits k)) && uniqueKeys h && uniqueMembers (keyUnits k :: seen) t
end

def intake (bytes : Bytes) : Option Value := do
  let v ← parseSyntax bytes
  if uniqueKeys v then some v else none

def Admitted (v : Value) : Prop := Serializable v ∧ uniqueKeys v = true

theorem intake_display (v : Value) (hv : Admitted v) (gap : Layout) :
    intake (display v gap) = some v := by
  simp [intake, parse_display v hv.1 gap, hv.2]

theorem canonical_replay (v : Value) (hv : Admitted v) (gap : Layout) :
    (intake (display v gap)).map (fun x => display x) = some (display v) := by
  rw [intake_display v hv gap]; rfl

theorem display_injective (x y : Value) (hx : Admitted x) (hy : Admitted y)
    (h : display x = display y) : x = y := by
  have hh := congrArg intake h
  simpa only [intake_display x hx [], intake_display y hy [], Option.some.injEq] using hh

def memberList : Members → List (Spelling × Value)
  | .nil => []
  | .cons k v s => (k,v) :: memberList s

def field (v : Value) (name : String) : Option Value :=
  match v with
  | .obj k h t => (((k,h) :: memberList t).find? fun pair =>
      keyUnits pair.1 == name.toList.map Char.toNat).map Prod.snd
  | _ => none

inductive Source where
  | input (raw : Value)
  | rejectedBytes (hexSpelling : Spelling)
  deriving Repr

def source (v : Value) : Option Source :=
  match field v "input", field v "wire_hex" with
  | some raw, none => some (.input raw)
  | none, some (.str hexText) => some (.rejectedBytes hexText)
  | _, _ => none

/-- Required transport envelope. The profile recalculator checks contents, hashes
and stage-specific fields. Exactly one input variant must be present. -/
def headerOK (v : Value) : Bool := Id.run do
  let some (.str version) := field v "schema" | return false
  let some _ := field v "provenance" | return false
  let some _ := field v "outcome" | return false
  if keyUnits version != "B6b.DIC.1".toList.map Char.toNat then return false
  match source v with
  | none => return false
  | some (.input _) => return (field v "input_sha256").isSome && (field v "wire_sha256").isNone
  | some (.rejectedBytes _) => return (field v "wire_sha256").isSome && (field v "input_sha256").isNone

/-- A profile supplies deterministic recalculation (including its provenance).
The comparison covers every field of the displayed trace. -/
def verify (recalculate : Source → Option Value) (v : Value) : Option Value := do
  if !headerOK v then none else pure ()
  let s ← source v
  let rebuilt ← recalculate s
  if display v == display rebuilt then some rebuilt else none

theorem verify_recalculated (f : Source → Option Value) (s : Source) (v : Value)
    (hh : headerOK v = true) (hs : source v = some s) (hf : f s = some v) : verify f v = some v := by
  simp [verify, hh, hs, hf]

theorem verify_sound (f : Source → Option Value) (s : Source) (v rebuilt : Value)
    (hs : source v = some s) (hf : f s = some rebuilt) (hv : Admitted v)
    (hr : Admitted rebuilt) (checked : verify f v = some rebuilt) : v = rebuilt := by
  cases hh : headerOK v with
  | false => simp [verify, hh] at checked
  | true =>
    apply display_injective v rebuilt hv hr
    by_cases h : display v = display rebuilt
    · exact h
    · simp [verify, hh, hs, hf, h] at checked

theorem dic_roundtrip (f : Source → Option Value) (s : Source) (v : Value)
    (hv : Admitted v) (hh : headerOK v = true) (hs : source v = some s) (hf : f s = some v) (gap : Layout) :
    (intake (display v gap)).bind (verify f) = some v := by
  rw [intake_display v hv gap]; exact verify_recalculated f s v hh hs hf

structure Positive where
  val : Nat
  pos : 0 < val
  deriving Repr, DecidableEq

structure RawFraction where
  numerator : Int
  denominator : Positive
  deriving Repr, DecidableEq

/-- Certificates compare unreduced pairs by cross multiplication. -/
def differenceNumerator (observed expected : RawFraction) : Int :=
  observed.numerator * expected.denominator.val - expected.numerator * observed.denominator.val

theorem difference_zero_iff (a b : RawFraction) :
    differenceNumerator a b = 0 ↔
      a.numerator * b.denominator.val = b.numerator * a.denominator.val := by
  exact Int.sub_eq_zero

def scaledCoefficient (s : Positive) (q : RawFraction) : Option Int :=
  let n := (s.val : Int) * q.numerator
  let d : Int := q.denominator.val
  if n % d = 0 then some (n / d) else none

theorem scaledCoefficient_exact (s : Positive) (q : RawFraction) (k : Int)
    (h : scaledCoefficient s q = some k) :
    (q.denominator.val : Int) * k = (s.val : Int) * q.numerator := by
  simp only [scaledCoefficient] at h
  split at h
  next hz => cases h; exact Int.mul_ediv_cancel_of_emod_eq_zero hz
  next => contradiction

theorem scaledCoefficient_reject_iff (s : Positive) (q : RawFraction) :
    scaledCoefficient s q = none ↔
      ((s.val : Int) * q.numerator) % (q.denominator.val : Int) ≠ 0 := by
  by_cases hz : ((s.val : Int) * q.numerator) % (q.denominator.val : Int) = 0 <;> simp [scaledCoefficient, hz]

structure Contribution where
  edge : String
  numerator : Int
  reversed : Bool
  deriving Repr, DecidableEq

def Contribution.signed (c : Contribution) : Int :=
  if c.reversed then -c.numerator else c.numerator

structure LedgerEntry where
  raw : Contribution
  before : Int
  after : Int
  deriving Repr, DecidableEq

def ledger (balance : String → Int) : List Contribution → List LedgerEntry
  | [] => []
  | c :: cs =>
    let next := balance c.edge + c.signed
    ⟨c, balance c.edge, next⟩ :: ledger (fun k => if k = c.edge then next else balance k) cs

theorem ledger_preserves_raw (f : String → Int) (cs : List Contribution) :
    (ledger f cs).map LedgerEntry.raw = cs := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih => simp [ledger, ih]

theorem ledger_exact (f : String → Int) (cs : List Contribution) (r : LedgerEntry)
    (h : r ∈ ledger f cs) : r.after = r.before + r.raw.signed := by
  induction cs generalizing f with
  | nil => simp [ledger] at h
  | cons c cs ih =>
    simp only [ledger, List.mem_cons] at h
    rcases h with h | h
    · subst r; rfl
    · exact ih _ h

inductive UnresolvedReason where | unknownValue | outsideDomain deriving Repr, DecidableEq
inductive ResidualDisposition where
  | balanced | extensionCandidate | counterexample | unresolved (reason : UnresolvedReason)
  deriving Repr, DecidableEq

abbrev Frame := String → Option RawFraction
def extendFrame (f : Frame) (key : String) (value : RawFraction) : Frame :=
  fun k => if k = key then some value else f k

theorem extension_preserves (f : Frame) (key k : String) (v old : RawFraction)
    (fresh : f key = none) (occupied : f k = some old) :
    extendFrame f key v k = some old := by
  have h : k ≠ key := by intro e; subst k; rw [fresh] at occupied; contradiction
  simp [extendFrame, h, occupied]

inductive DissonanceResidual where
  | balanced (actual expected : RawFraction) (equal : differenceNumerator actual expected = 0)
  | extensionCandidate (frame : Frame) (key : String) (actual expected : RawFraction)
      (fresh : frame key = none) (equal : differenceNumerator actual expected = 0)
  | counterexample (actual expected : RawFraction) (different : differenceNumerator actual expected ≠ 0)
  | unresolved (reason : UnresolvedReason)

def DissonanceResidual.status : DissonanceResidual → ResidualDisposition
  | .balanced .. => .balanced
  | .extensionCandidate .. => .extensionCandidate
  | .counterexample .. => .counterexample
  | .unresolved reason => .unresolved reason

def compareObservation (frame excluded : Frame) (key : String)
    (expected : Option RawFraction) (extend : Bool) : DissonanceResidual :=
  match expected with
  | none => .unresolved .unknownValue
  | some e =>
    if h : frame key = none then
      match extend, excluded key with
      | true, some a => if he : differenceNumerator a e = 0 then .extensionCandidate frame key a e h he
                         else .counterexample a e he
      | _, _ => .unresolved .outsideDomain
    else
      let a := (frame key).getD e
      if he : differenceNumerator a e = 0 then .balanced a e he else .counterexample a e he

inductive AdapterChoice where
  | provideSupportedInput | specifyVersionedAdapter | defer
  deriving Repr, DecidableEq
inductive InterfaceField where | carrier | target deriving Repr, DecidableEq

structure TargetWontFit where
  field : InterfaceField
  offered : String
  supported : String
  choices : List AdapterChoice
  selected : Option AdapterChoice
  deriving Repr, DecidableEq

def mismatch (field : InterfaceField) (offered supported : String) : TargetWontFit :=
  ⟨field, offered, supported, [.provideSupportedInput, .specifyVersionedAdapter, .defer], none⟩

def checkInterface (carrier target : String) : Except TargetWontFit Unit :=
  if carrier ≠ "Fixture.EdgeContributions" then .error (mismatch .carrier carrier "Fixture.EdgeContributions")
  else if target ≠ "Fixture.OrientedPorts24" then .error (mismatch .target target "Fixture.OrientedPorts24")
  else .ok ()

theorem target_wont_fit (target : String) (h : target ≠ "Fixture.OrientedPorts24") :
    checkInterface "Fixture.EdgeContributions" target =
      .error (mismatch .target target "Fixture.OrientedPorts24") := by simp [checkInterface, h]
theorem interface_decision_open {c t : String} {r : TargetWontFit}
    (h : checkInterface c t = .error r) : r.selected = none := by
  unfold checkInterface at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · contradiction

theorem unknown_observation (f e : Frame) (key : String) (extend : Bool) :
    (compareObservation f e key none extend).status = .unresolved .unknownValue := rfl

theorem compare_inside_status (f e : Frame) (key : String) (a b : RawFraction)
    (extend : Bool) (atKey : f key = some a) :
    (compareObservation f e key (some b) extend).status =
      (if differenceNumerator a b = 0 then .balanced else .counterexample) := by
  by_cases hz : differenceNumerator a b = 0 <;>
    simp [compareObservation, atKey, hz, DissonanceResidual.status]

theorem outside_observation (f e : Frame) (key : String) (b : RawFraction)
    (missing : f key = none) :
    (compareObservation f e key (some b) false).status = .unresolved .outsideDomain := by
  simp [compareObservation, missing, DissonanceResidual.status]

theorem compare_extension_status (f e : Frame) (key : String) (a b : RawFraction)
    (missing : f key = none) (candidate : e key = some a) :
    (compareObservation f e key (some b) true).status =
      (if differenceNumerator a b = 0 then .extensionCandidate else .counterexample) := by
  by_cases hz : differenceNumerator a b = 0 <;>
    simp [compareObservation, missing, candidate, hz, DissonanceResidual.status]

theorem intake_preserves_source (v : Value) (hv : Admitted v) (gap : Layout) :
    (intake (display v gap)).bind source = source v := by
  rw [intake_display v hv gap]; rfl

end B6b.DIC

import ReturnCore

/- A test of the historical route at a fixed word, construction and final
   reader. The alternative histories are ordered paths. A reported path can
   have been overwritten. A separate witness is assumed truthful where present.
   The source of that witness is a premise of the model. -/
namespace RouteEvidence
open ReturnCore

inductive Reader where
  | s00 | s05 | m09
  deriving Repr, DecidableEq

inductive Prior where
  | s00 | s05
  deriving Repr, DecidableEq

def path : Prior → List Reader
  | .s00 => [.s00, .m09]
  | .s05 => [.s05, .m09]

def routeID : Prior → Nat
  | .s00 => 0
  | .s05 => 5

def built : Nat := 0x0330 * 65536 + 0x000F
def result : Nat := 0x0330 ^^^ 0x000F
def row (x : Prior) : Case := (result, built, routeID x)
def choices : List Prior := [.s00, .s05]

theorem twoOrigins :
    row .s00 = (0x033F, 0x0330000F, 0) ∧ row .s05 = (0x033F, 0x0330000F, 5) ∧
    path .s00 ≠ path .s05 := by decide

/-- An observation shared by two inputs cannot recover distinct requested
    attributes of those inputs, whatever the decoding function. -/
theorem collision {X Y Z : Type} (observe : X → Y) (target : X → Z) {x y : X}
    (h : observe x = observe y) (d : target x ≠ target y) :
    ¬ ∃ decode : Y → Z, ∀ t, decode (observe t) = target t := by
  rintro ⟨decode, ok⟩
  exact d ((ok x).symm.trans ((congrArg decode h).trans (ok y)))

def visible (x : Prior) : Nat × Nat × Reader :=
  ((row x).1, (row x).2.1, (path x).getLastD .m09)

theorem noInverse :
    ¬ ∃ decode : (Nat × Nat × Reader) → List Reader, ∀ t, decode (visible t) = path t :=
  collision visible path (x := .s00) (y := .s05) rfl twoOrigins.2.2

/-- The same unverified declaration, including a missing declaration, may
    accompany either source. Both possible transmissions must be handled. -/
theorem noInverseWithClaim (claim : Option (List Reader)) :
    ¬ ∃ decode : ((Nat × Nat × Reader) × Option (List Reader)) → List Reader,
      ∀ t, decode (visible t, claim) = path t :=
  collision (fun x => (visible x, claim)) path (x := .s00) (y := .s05) rfl twoOrigins.2.2

/-- Missing positions retain their addresses. A shorter list is a different
    frame, so it cannot silently erase or insert an intermediate reader. -/
def matchesPath : List (Option Reader) → List Reader → Bool
  | [], [] => true
  | none :: qs, _ :: rs => matchesPath qs rs
  | some q :: qs, r :: rs => decide (q = r) && matchesPath qs rs
  | _, _ => false

theorem exactFrame (qs rs : List Reader) :
    matchesPath (qs.map some) rs = true ↔ qs = rs := by
  induction qs generalizing rs with
  | nil => cases rs <;> simp [matchesPath]
  | cons q qs ih => cases rs <;> simp [matchesPath, ih]

theorem sameLength (qs : List (Option Reader)) (rs : List Reader)
    (h : matchesPath qs rs = true) : qs.length = rs.length := by
  induction qs generalizing rs with
  | nil => cases rs <;> simp_all [matchesPath]
  | cons q qs ih =>
    cases rs with
    | nil => cases q <;> simp [matchesPath] at h
    | cons r rs =>
      cases q <;> simp [matchesPath] at h
      · exact congrArg Nat.succ (ih rs h)
      · exact congrArg Nat.succ (ih rs h.2)

/-- A declaration alone can restrict the *claimed* route. This becomes a
    historical conclusion only if the declaration is known to be reliable. -/
def agrees (claim : Option (List Reader)) (x : Prior) : Bool :=
  match claim with
  | none => true
  | some r => decide (path x = r)

def joint (claim : Option (List Reader)) (witness : List (Option Reader)) : List Case :=
  ((choices.filter fun x => agrees claim x && matchesPath witness (path x))).map row

/-- A fallible declaration places no constraint on the original route. -/
def evidence (_claim : Option (List Reader)) (witness : List (Option Reader)) : List Case :=
  joint none witness

def lastOnly : List (Option Reader) := [none, some .m09]

theorem missing :
    report (joint none lastOnly) = (.unique, .unique, .ambiguous) := by decide

theorem declaredOnly (x : Prior) :
    joint (some (path x)) lastOnly = [row x] ∧
    report (joint (some (path x)) lastOnly) = (.unique, .unique, .unique) := by
  cases x <;> decide

theorem unverified (claim : Option (List Reader)) :
    report (evidence claim lastOnly) = (.unique, .unique, .ambiguous) :=
  missing

theorem witnessRecovers (claim : Option (List Reader)) (x : Prior) :
    evidence claim ((path x).map some) = [row x] ∧
    report (evidence claim ((path x).map some)) = (.unique, .unique, .unique) := by
  unfold evidence
  cases x <;> decide

theorem strictTest (x y : Prior) :
    joint (some (path x)) ((path y).map some) = (if x = y then [row x] else []) ∧
    report (joint (some (path x)) ((path y).map some)) =
      (if x = y then (.unique, .unique, .unique)
       else (.incompatible, .incompatible, .incompatible)) := by
  cases x <;> cases y <;> decide

/-- Knowing the first reader alone suffices within this two-route catalogue. -/
theorem knownFirst :
    joint none [some .s00, none] = [row .s00] ∧
    joint none [some .s05, none] = [row .s05] := by decide

theorem ordered :
    matchesPath [some .s00, some .s05, some .m09] [.s05, .s00, .m09] = false ∧
    matchesPath [none, none, some .m09] [.s05, .s00, .m09] = true ∧
    matchesPath [none, none, some .m09] [.s00, .s05, .m09] = true := by decide

end RouteEvidence

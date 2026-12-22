import ReturnCore
import Trace

/- The same two bits can name different ordered histories. The example
   fixes the end word 5005 and the reader route S00 → M09 (identifier 0).
   Rank order is a separate convention. We consider the shortest ordered
   histories without term labels. -/
namespace RankEvidence
open ReturnCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

abbrev History := Nat × Nat
def target : Nat := 0x5005

/-- Cancel the chosen first term against the target to force its partner. -/
def candidates : List History :=
  (Trace.vocabulary.filter fun a =>
    Trace.vocabulary.any (fun b => b == (a ^^^ target))).map
    (fun a => (a, a ^^^ target))

theorem exhaustive (x y : Nat) :
    (x,y) ∈ candidates ↔
      x ∈ Trace.vocabulary ∧ y ∈ Trace.vocabulary ∧ Trace.value [x,y] = target := by
  rw [candidates, List.mem_map, Trace.value, Trace.single]
  constructor
  · rintro ⟨a,ha,eq⟩
    rw [List.mem_filter,List.any_eq_true] at ha
    obtain ⟨ha,b,hb,h⟩ := ha
    have e : b = a ^^^ target := (beq_iff_eq _ _).mp h
    cases eq
    exact ⟨ha, e ▸ hb, Trace.cancel _ _⟩
  · rintro ⟨hx,hy,h⟩
    have e : x ^^^ target = y := by rw [← h,Trace.cancel]
    refine ⟨x,?_,by rw [e]⟩
    rw [List.mem_filter,List.any_eq_true]
    exact ⟨hx,y,hy,(beq_iff_eq _ _).mpr e.symm⟩

theorem shortest (xs : List Nat) (legal : ∀ a ∈ xs, a ∈ Trace.vocabulary)
    (out : Trace.value xs = target) : 2 ≤ xs.length := by
  match xs with
  | [] => exact False.elim ((by decide : Trace.value [] ≠ target) out)
  | [x] =>
    rw [Trace.single] at out
    exact False.elim ((by decide : target ∉ Trace.vocabulary) (out ▸ legal x (by simp)))
  | _::_::xs => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

def lexRows : List History :=
  [(0x0550,0x5555), (0x0AA0,0x5AA5), (0x5555,0x0550), (0x5AA5,0x0AA0)]

theorem exactFour : candidates = lexRows := by decide

/-- First terms are strictly increasing. Each determines the second. -/
theorem lexical : lexRows.Pairwise (fun p q => p.1 < q.1) := by decide

/-- The order mode in HRCQ-015.1 puts both permutations of each
    ascending unordered pair in consecutive positions. -/
def setRows : List History :=
  (lexRows.filter fun p => p.1 < p.2).bind (fun p => [p,(p.2,p.1)])

theorem bySets : setRows =
    [(0x0550,0x5555), (0x5555,0x0550), (0x0AA0,0x5AA5), (0x5AA5,0x0AA0)] := by
  decide

theorem sameHistories (p : History) : p ∈ setRows ↔ p ∈ candidates := by
  rw [bySets,exactFour,lexRows]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact ⟨fun h => h.imp_right (fun k => or_left_comm.mp k),
         fun h => h.imp_right (fun k => or_left_comm.mp k)⟩

inductive Convention where
  | setFirst
  | lex
  deriving DecidableEq

def readRank (c : Convention) (r : Fin 4) : Option History :=
  (match c with
    | .setFirst => setRows
    | .lex => lexRows).get? r.val

/-- For this word and these two tables the conversion exchanges 01 and 10. -/
def convert (r : Fin 4) : Fin 4 :=
  if r = 1 then 2 else if r = 2 then 1 else r

theorem roundTrip : ∀ r : Fin 4, convert (convert r) = r := by decide

theorem conversion :
    ∀ r t : Fin 4, readRank .setFirst r = readRank .lex t ↔ t = convert r := by
  decide

theorem collision :
    readRank .setFirst 1 = some (0x5555,0x0550) ∧
    readRank .lex 1 = some (0x0AA0,0x5AA5) ∧
    readRank .setFirst 2 = some (0x0AA0,0x5AA5) ∧
    readRank .lex 2 = some (0x5555,0x0550) := by decide

/-- An ordered construction is represented by its two words together.
    Local row numbers are not used as construction identifiers. -/
def key (p : History) : Nat := p.1 * 65536 + p.2

theorem keyInjective (p q : History) (hp : p.2 < 65536) (hq : q.2 < 65536)
    (h : key p = key q) : p = q := by
  unfold key at h
  exact Prod.ext (by omega) (by omega)

def casesFor (cs : List Convention) (r : Fin 4)
    (locked : Option History := none) : List Case :=
  (cs.filterMap (fun c => readRank c r)).filterMap fun p =>
    if locked = none ∨ locked = some p then some (target,key p,0) else none

theorem declared :
    ∀ r : Fin 4, report (casesFor [.setFirst] r) = (.unique,.unique,.unique) ∧
      report (casesFor [.lex] r) = (.unique,.unique,.unique) := by decide

theorem undisclosed :
    ∀ r : Fin 4, report (casesFor [.setFirst,.lex] r) =
      (.unique, if r = 1 ∨ r = 2 then .ambiguous else .unique, .unique) := by
  decide

theorem lockedPair :
    report (casesFor [.setFirst,.lex] 1 (some (0x5555,0x0550))) =
      (.unique,.unique,.unique) ∧
    report (casesFor [.lex] 1 (some (0x5555,0x0550))) =
      (.incompatible,.incompatible,.incompatible) := by decide

end RankEvidence

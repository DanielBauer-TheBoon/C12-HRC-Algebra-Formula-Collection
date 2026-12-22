import ReturnCore

/- A candidate row refers to a whole construction, not just its local rank.
   The route identifier denotes the ordered list of reader groups.
   The catalogue may correlate the three coordinates. -/
namespace JointReturn
open ReturnCore
open ReturnCore.Status

variable {xs : List Case}

theorem uniqueTriple :
    report xs = (unique,unique,unique) ↔ classify xs = unique := by
  simp only [report, Prod.mk.injEq, projection_unique_iff]
  rw [unique_iff]
  constructor
  · rintro ⟨⟨x,hx,u⟩,⟨_,_,v⟩,⟨_,_,w⟩⟩
    refine ⟨x,hx,fun y hy => Prod.ext (u y hy) (Prod.ext ?_ ?_)⟩
    · exact (v y hy).trans (v x hx).symm
    · exact (w y hy).trans (w x hx).symm
  · rintro ⟨x,hx,eq⟩
    exact ⟨⟨x,hx,fun y hy => congrArg Prod.fst (eq y hy)⟩,
      ⟨x,hx,fun y hy => congrArg (fun z : Case => z.2.1) (eq y hy)⟩,
      ⟨x,hx,fun y hy => congrArg (fun z : Case => z.2.2) (eq y hy)⟩⟩

/-- A positive answer is true of the historical row only when the true row
    is in the accepted set. An unchecked assertion cannot establish that. -/
theorem reliable (f : Case → Nat) (actual : Case) (included : actual ∈ xs)
    (h : classify (xs.map f) = unique) (candidate : Case) (hc : candidate ∈ xs) :
    f candidate = f actual := by
  obtain ⟨x,_,u⟩ := (projection_unique_iff f).mp h
  exact (u _ hc).trans (u _ included).symm

theorem wholeReliable {a b : Case} (ha : a ∈ xs) (hb : b ∈ xs)
    (h : report xs = (unique,unique,unique)) : a = b := by
  obtain ⟨x,_,u⟩ := unique_iff.mp (uniqueTriple.mp h)
  exact (u a ha).trans (u b hb).symm

def allowed : List Report :=
  [(incompatible,incompatible,incompatible),
   (unique,unique,unique), (unique,unique,ambiguous),
   (unique,ambiguous,unique), (unique,ambiguous,ambiguous),
   (ambiguous,ambiguous,unique), (ambiguous,ambiguous,ambiguous)]

theorem seven : allowed.Nodup ∧ allowed.length = 7 := by decide

theorem onlySeven (func : ConstructionFunctional xs) : report xs ∈ allowed := by
  have i := @any_incompatible_iff xs
  have z := @all_incompatible_iff xs
  have h := construction_word func
  generalize he : report xs = out at i z h ⊢
  obtain ⟨w,c,r⟩ := out
  cases w <;> cases c <;> cases r <;>
    simp_all [allowed]

/-- Every signature occurs even with only two possible rows. -/
def examples : List (List Case) :=
  [[], [(0,0,0)], [(0,0,0),(0,0,1)], [(0,0,0),(0,1,0)],
   [(0,0,0),(0,1,1)], [(0,0,0),(1,1,0)], [(0,0,0),(1,1,1)]]

theorem actualExamples : examples.map report = allowed := by decide

theorem functionalExamples : ∀ l ∈ examples, ConstructionFunctional l := by
  simp [ConstructionFunctional,examples]
  <;> intros <;> simp_all

theorem exactlySeven (r : Report) :
    r ∈ allowed ↔ ∃ l, ConstructionFunctional l ∧ report l = r := by
  constructor
  · intro h
    rw [← actualExamples] at h
    obtain ⟨l,hl,e⟩ := List.mem_map.mp h
    exact ⟨l,functionalExamples l hl,e⟩
  · rintro ⟨l,h,rfl⟩
    exact onlySeven h

structure Request where
  word : Nat → Bool
  build : Nat → Bool
  route : Nat → Bool
  link : Case → Bool

def words (xs : List Case) (q : Request) :=
  xs.filter (fun x => q.word x.1)
def builds (xs : List Case) (q : Request) :=
  (words xs q).filter (fun x => q.build x.2.1)
def paths (xs : List Case) (q : Request) :=
  (builds xs q).filter (fun x => q.route x.2.2)
def accept (xs : List Case) (q : Request) :=
  (paths xs q).filter q.link

def progress (xs : List Case) (q : Request) : Report :=
  ((report (words xs q)).1,(report (builds xs q)).2.1,(report (accept xs q)).2.2)

theorem accepted (x : Case) (q : Request) :
    x ∈ accept xs q ↔ x ∈ xs ∧ q.word x.1 ∧ q.build x.2.1 ∧ q.route x.2.2 ∧ q.link x := by
  simp only [accept,paths,builds,words,List.mem_filter,and_assoc]

theorem filterOrder (q : Request) :
    report (accept xs q) = report (xs.filter (fun x =>
      q.link x && q.route x.2.2 && q.build x.2.1 && q.word x.1)) := by
  apply report_congr
  intro x
  simp only [accepted,List.mem_filter,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,⟨⟨e,d⟩,c⟩,b⟩
  · rintro ⟨a,⟨⟨e,d⟩,c⟩,b⟩
    exact ⟨a,b,c,d,e⟩

theorem closed (q : Request) (func : ConstructionFunctional xs) :
    report (accept xs q) ∈ allowed := by
  apply onlySeven
  intro x hx y hy
  exact func x ((accepted x q).mp hx).1 y ((accepted y q).mp hy).1

theorem emptyExactly (q : Request) :
    report (accept xs q) = (incompatible,incompatible,incompatible) ↔
       ¬ ∃ x ∈ xs, q.word x.1 ∧ q.build x.2.1 ∧ q.route x.2.2 ∧ q.link x := by
  rw [all_incompatible_iff]
  constructor
  · rintro h ⟨x,hx⟩
    have mem : x ∈ accept xs q := (accepted x q).mpr hx
    rw [h] at mem
    contradiction
  · intro h
    cases e : accept xs q with
    | nil => rfl
    | cons x t =>
      have mem : x ∈ accept xs q := by rw [e]; exact List.mem_cons_self _ _
      exact False.elim (h ⟨x,(accepted x q).mp mem⟩)

/-- Each individual datum occurs, yet the crossed tuple does not.
    A registered binding relates the ordered pair to the route. -/
def catalogue : List Case :=
  [(0x033F,0x0330000F,0),(0x033F,0x0330000F,5),
   (0x033F,0x000F0330,0),(0x033F,0x000F0330,5)]
def binding (x : Case) := (x.2.1 == 0x0330000F) == (x.2.2 == 0)
def crossed : Request := ⟨(· == 0x033F),(· == 0x0330000F),(· == 5),binding⟩

theorem crossedExample :
    report (paths catalogue crossed) = (unique,unique,unique) ∧
    progress catalogue crossed = (unique,unique,incompatible) ∧
    report (accept catalogue crossed) = (incompatible,incompatible,incompatible) := by
  decide

theorem backwardEvidence :
    let q : Request := { crossed with build := fun _ => true }
    progress catalogue q = (unique,ambiguous,unique) ∧
    accept catalogue q = [(0x033F,0x000F0330,5)] ∧
    report (accept catalogue q) = (unique,unique,unique) := by
  decide
end JointReturn

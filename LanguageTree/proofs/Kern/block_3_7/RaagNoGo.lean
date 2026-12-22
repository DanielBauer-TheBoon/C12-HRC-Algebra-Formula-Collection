import Lean

namespace Block3_7

/-- SPECIFIED: vertices of the 12-cycle commutation graph. -/
abbrev Generator := Fin 12

/-- SPECIFIED: adjacency in the undirected cycle C₁₂. -/
def adjacent (i j : Generator) : Prop :=
  (j.val + 12 - i.val) % 12 = 1 ∨ (i.val + 12 - j.val) % 12 = 1

/-- SPECIFIED: distinct non-adjacent generators commute in the RAAG graph. -/
def commute (i j : Generator) : Prop := i ≠ j ∧ ¬ adjacent i j

theorem adjacent_symmetric (i j : Generator) : adjacent i j ↔ adjacent j i := by
  unfold adjacent
  constructor <;> intro h <;> rcases h with h | h <;> simp_all

theorem commute_symmetric (i j : Generator) : commute i j ↔ commute j i := by
  constructor
  · rintro ⟨hne, hn⟩
    exact ⟨hne.symm, fun h => hn ((adjacent_symmetric j i).mp h)⟩
  · rintro ⟨hne, hn⟩
    exact ⟨hne.symm, fun h => hn ((adjacent_symmetric i j).mp h)⟩

/-- SPECIFIED: signed RAAG letters; `positive = false` denotes the inverse. -/
structure Letter where
  generator : Generator
  positive : Bool
  deriving DecidableEq, Repr

/-- SPECIFIED: the explicit bead alphabet used to record a piling. -/
inductive Bead where
  | signed (letter : Letter)
  | null
  deriving DecidableEq, Repr

/-- SPECIFIED: finite piling words over signed and null beads. This carrier is
an explicit data representation; no normal-form theorem is asserted here. -/
abbrev Piling := List Bead

/-- SPECIFIED: one signed occurrence in a Cartier--Foata heap. Heights record
the dependence layer at which the occurrence was inserted. -/
structure HeapBead where
  sign : Bool
  height : Nat
  deriving DecidableEq, Repr

/-- SPECIFIED: a heap is stored as twelve top-first stacks, one for each
generator. -/
abbrev RaagHeap := Generator → List HeapBead

def prevGenerator (g : Generator) : Generator :=
  ⟨(g.val + 11) % 12, Nat.mod_lt _ (by decide)⟩

def nextGenerator (g : Generator) : Generator :=
  ⟨(g.val + 1) % 12, Nat.mod_lt _ (by decide)⟩

theorem commute_ne_prev (i j : Generator) (h : commute i j) :
    j ≠ prevGenerator i := by
  intro heq
  have hv := congrArg Fin.val heq
  simp [prevGenerator] at hv
  have hadj : adjacent i j := by
    unfold adjacent
    omega
  exact h.2 hadj

theorem commute_ne_next (i j : Generator) (h : commute i j) :
    j ≠ nextGenerator i := by
  intro heq
  have hv := congrArg Fin.val heq
  simp [nextGenerator] at hv
  have hadj : adjacent i j := by
    unfold adjacent
    omega
  exact h.2 hadj

def topHeight (h : RaagHeap) (g : Generator) : Nat :=
  match h g with
  | [] => 0
  | bead :: _ => bead.height

/-- The dependent neighborhood in C₁₂ consists of the same generator and its
two cyclic neighbors. -/
def dependentHeight (h : RaagHeap) (g : Generator) : Nat :=
  max (topHeight h g)
    (max (topHeight h (prevGenerator g)) (topHeight h (nextGenerator g)))

def setHeapColumn (h : RaagHeap) (g : Generator)
    (column : List HeapBead) : RaagHeap :=
  fun j => if j = g then column else h j

def emptyHeap : RaagHeap := fun _ => []

/-- SPECIFIED: push one signed letter into its dependence stack. An inverse
top bead cancels only when it is exposed above both dependent neighbor stacks;
otherwise a fresh bead is inserted at the next dependence height. -/
def pushHeapColumn (h : RaagHeap) (x : Letter) : List HeapBead :=
  let g := x.generator
  match h g with
  | [] =>
      [{ sign := x.positive, height := dependentHeight h g + 1 }]
  | bead :: rest =>
      if bead.sign != x.positive ∧
          bead.height > max (topHeight h (prevGenerator g))
            (topHeight h (nextGenerator g)) then
        rest
      else
        { sign := x.positive, height := dependentHeight h g + 1 } :: bead :: rest

def pushHeap (h : RaagHeap) (x : Letter) : RaagHeap :=
  setHeapColumn h x.generator (pushHeapColumn h x)

theorem setHeapColumn_eq_on_ne (h : RaagHeap) (g j : Generator)
    (column : List HeapBead) (hgj : j ≠ g) :
    setHeapColumn h g column j = h j := by
  simp [setHeapColumn, hgj]

theorem setHeapColumn_commute (h : RaagHeap) (g j : Generator)
    (xs ys : List HeapBead) (hgj : g ≠ j) :
    setHeapColumn (setHeapColumn h g xs) j ys =
      setHeapColumn (setHeapColumn h j ys) g xs := by
  funext k
  by_cases hkg : k = g
  · subst k
    simp [setHeapColumn, hgj]
  · by_cases hkj : k = j
    · subst k
      simp [setHeapColumn, hgj.symm]
    · simp [setHeapColumn, hkg, hkj]

theorem pushHeapColumn_congr (h h' : RaagHeap) (x : Letter)
    (hg : h x.generator = h' x.generator)
    (hp : h (prevGenerator x.generator) = h' (prevGenerator x.generator))
    (hn : h (nextGenerator x.generator) = h' (nextGenerator x.generator)) :
    pushHeapColumn h x = pushHeapColumn h' x := by
  simp [pushHeapColumn, dependentHeight, topHeight, hg, hp, hn]

theorem pushHeap_commute (h : RaagHeap) (x y : Letter)
    (hxy : commute x.generator y.generator) :
    pushHeap (pushHeap h x) y = pushHeap (pushHeap h y) x := by
  have hyx : commute y.generator x.generator :=
    (commute_symmetric x.generator y.generator).mp hxy
  have hxy_ne : x.generator ≠ y.generator := hxy.1
  have hy_not_xprev : y.generator ≠ prevGenerator x.generator :=
    commute_ne_prev x.generator y.generator hxy
  have hy_not_xnext : y.generator ≠ nextGenerator x.generator :=
    commute_ne_next x.generator y.generator hxy
  have hx_not_yprev : x.generator ≠ prevGenerator y.generator :=
    commute_ne_prev y.generator x.generator hyx
  have hx_not_ynext : x.generator ≠ nextGenerator y.generator :=
    commute_ne_next y.generator x.generator hyx
  have hY : pushHeapColumn (pushHeap h x) y = pushHeapColumn h y := by
    apply pushHeapColumn_congr
    · exact setHeapColumn_eq_on_ne h x.generator y.generator
        (pushHeapColumn h x) hxy_ne.symm
    · exact setHeapColumn_eq_on_ne h x.generator (prevGenerator y.generator)
        (pushHeapColumn h x) hx_not_yprev.symm
    · exact setHeapColumn_eq_on_ne h x.generator (nextGenerator y.generator)
        (pushHeapColumn h x) hx_not_ynext.symm
  have hX : pushHeapColumn (pushHeap h y) x = pushHeapColumn h x := by
    apply pushHeapColumn_congr
    · exact setHeapColumn_eq_on_ne h y.generator x.generator
        (pushHeapColumn h y) hxy_ne
    · exact setHeapColumn_eq_on_ne h y.generator (prevGenerator x.generator)
        (pushHeapColumn h y) hy_not_xprev.symm
    · exact setHeapColumn_eq_on_ne h y.generator (nextGenerator x.generator)
        (pushHeapColumn h y) hy_not_xnext.symm
  have hY' : pushHeapColumn
      (setHeapColumn h x.generator (pushHeapColumn h x)) y =
        pushHeapColumn h y := by
    simpa [pushHeap] using hY
  have hX' : pushHeapColumn
      (setHeapColumn h y.generator (pushHeapColumn h y)) x =
        pushHeapColumn h x := by
    simpa [pushHeap] using hX
  change setHeapColumn (setHeapColumn h x.generator (pushHeapColumn h x))
      y.generator (pushHeapColumn
        (setHeapColumn h x.generator (pushHeapColumn h x)) y) =
    setHeapColumn (setHeapColumn h y.generator (pushHeapColumn h y))
      x.generator (pushHeapColumn
        (setHeapColumn h y.generator (pushHeapColumn h y)) x)
  rw [hY', hX']
  exact setHeapColumn_commute h x.generator y.generator
    (pushHeapColumn h x) (pushHeapColumn h y) hxy_ne

def foldHeap (word : List Letter) : RaagHeap :=
  word.foldl pushHeap emptyHeap

/-- A heap is well formed when it is reachable from the empty heap by a finite
word of `pushHeap` operations. This is the invariant domain for cancellation
and readback statements; arbitrary stacks with arbitrary heights are excluded. -/
def WellFormedHeap (h : RaagHeap) : Prop :=
  ∃ word : List Letter, foldHeap word = h

/-- SPECIFIED: every bead above the ground layer has an immediate support
bead in its own or a cyclically adjacent dependent shaft. This condition is
necessary for layer readback, but is not by itself the complete heap
well-formedness invariant. -/
def GroundedHeap (h : RaagHeap) : Prop :=
  ∀ (g : Generator) (b : HeapBead), b ∈ h g →
    b.height = 1 ∨ ∃ b' : HeapBead,
      (b' ∈ h g ∨ b' ∈ h (prevGenerator g) ∨
        b' ∈ h (nextGenerator g)) ∧ b'.height + 1 = b.height

theorem wellFormed_empty : WellFormedHeap emptyHeap :=
  ⟨[], rfl⟩

theorem wellFormed_pushHeap {h : RaagHeap} (x : Letter)
    (hh : WellFormedHeap h) : WellFormedHeap (pushHeap h x) := by
  rcases hh with ⟨word, rfl⟩
  refine ⟨word ++ [x], ?_⟩
  simp [foldHeap, List.foldl_append]

theorem emptyHeap_topHeight (g : Generator) : topHeight emptyHeap g = 0 := rfl

theorem cycle_11_zero_adjacent : adjacent 11 0 := by
  change (0 + 12 - 11) % 12 = 1 ∨ (11 + 12 - 0) % 12 = 1
  decide

def letterAt (n : Nat) : Letter :=
  ⟨⟨n % 12, Nat.mod_lt _ (by decide)⟩, true⟩

def heapColumns (h : RaagHeap) : List (List HeapBead) :=
  [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11]

def maxColumnHeight : List HeapBead → Nat
  | [] => 0
  | bead :: rest => max bead.height (maxColumnHeight rest)

def maxHeapHeight (h : RaagHeap) : Nat :=
  (heapColumns h).foldl (fun n column => max n (maxColumnHeight column)) 0

def lettersAtHeight (g : Generator) (height : Nat) : List HeapBead → List Letter
  | [] => []
  | bead :: rest =>
      (if bead.height = height then [⟨g, bead.sign⟩] else []) ++
        lettersAtHeight g height rest

def heapLayer (h : RaagHeap) (height : Nat) : List Letter :=
  lettersAtHeight 0 height (h 0) ++ lettersAtHeight 1 height (h 1) ++
  lettersAtHeight 2 height (h 2) ++ lettersAtHeight 3 height (h 3) ++
  lettersAtHeight 4 height (h 4) ++ lettersAtHeight 5 height (h 5) ++
  lettersAtHeight 6 height (h 6) ++ lettersAtHeight 7 height (h 7) ++
  lettersAtHeight 8 height (h 8) ++ lettersAtHeight 9 height (h 9) ++
  lettersAtHeight 10 height (h 10) ++ lettersAtHeight 11 height (h 11)

def readFoataAux (h : RaagHeap) : Nat → List Letter
  | 0 => []
  | n + 1 => readFoataAux h n ++ heapLayer h (n + 1)

/-- SPECIFIED: canonical layer-by-layer readout, ordered by dependence height
and then by generator index. -/
def readFoataLayers (h : RaagHeap) : List Letter :=
  readFoataAux h (maxHeapHeight h)

theorem heap_example_11_5_0 :
    heapColumns (foldHeap [letterAt 11, letterAt 5, letterAt 0]) =
      heapColumns (foldHeap [letterAt 5, letterAt 11, letterAt 0]) := by
  decide

theorem heap_example_11_5_0_at_zero :
    (foldHeap [letterAt 11, letterAt 5, letterAt 0]) 0 =
      (foldHeap [letterAt 5, letterAt 11, letterAt 0]) 0 := by
  decide

theorem foata_read_example_11_5_0 :
    readFoataLayers (foldHeap [letterAt 11, letterAt 5, letterAt 0]) =
      [letterAt 5, letterAt 11, letterAt 0] := by
  decide

theorem foata_heap_readback_example_11_5_0 :
    heapColumns
      (foldHeap (readFoataLayers (foldHeap [letterAt 11, letterAt 5, letterAt 0]))) =
    heapColumns (foldHeap [letterAt 11, letterAt 5, letterAt 0]) := by
  decide

/-- A weak height-only invariant that omits reducedness admits an adjacent
inverse pair. This witness records why stack monotonicity and neighbor-height
separation alone cannot justify general cancellation or readback. -/
def heightOnlyCounterexampleHeap : RaagHeap :=
  setHeapColumn emptyHeap 0
    [{ sign := false, height := 2 }, { sign := true, height := 1 }]

def StrictlyDescendingHeights : List HeapBead → Prop
  | [] => True
  | [_] => True
  | first :: second :: rest =>
      second.height < first.height ∧ StrictlyDescendingHeights (second :: rest)

theorem heightOnlyCounterexample_descending :
    StrictlyDescendingHeights (heightOnlyCounterexampleHeap 0) := by
  simp [StrictlyDescendingHeights, heightOnlyCounterexampleHeap,
    setHeapColumn, emptyHeap]

theorem heightOnlyCounterexample_neighbors_empty :
    heightOnlyCounterexampleHeap (prevGenerator (0 : Generator)) = [] ∧
    heightOnlyCounterexampleHeap (nextGenerator (0 : Generator)) = [] := by
  decide

theorem heightOnlyCounterexample_cancellation_fails :
    pushHeap (pushHeap heightOnlyCounterexampleHeap ⟨0, true⟩)
      ⟨0, false⟩ 0 ≠ heightOnlyCounterexampleHeap 0 := by
  decide

theorem heightOnlyCounterexample_readback_fails :
    foldHeap (readFoataLayers heightOnlyCounterexampleHeap) 0 ≠
      heightOnlyCounterexampleHeap 0 := by
  decide

/-- A positive, strictly ordered singleton stack can still carry a spurious
height gap. Any structural readback invariant must therefore require tight
dependence levels, not only descending heights and inverse-pair separation. -/
def heightGapCounterexampleHeap : RaagHeap :=
  setHeapColumn emptyHeap 0 [{ sign := true, height := 2 }]

theorem heightGapCounterexample_positive_order :
    StrictlyDescendingHeights (heightGapCounterexampleHeap 0) := by
  simp [StrictlyDescendingHeights, heightGapCounterexampleHeap,
    setHeapColumn, emptyHeap]

theorem heightGapCounterexample_readback_fails :
    foldHeap (readFoataLayers heightGapCounterexampleHeap) 0 ≠
      heightGapCounterexampleHeap 0 := by
  decide

theorem heightGapCounterexample_not_grounded :
    ¬ GroundedHeap heightGapCounterexampleHeap := by
  intro hground
  have hmem : ({ sign := true, height := 2 } : HeapBead) ∈
      heightGapCounterexampleHeap 0 := by
    simp [heightGapCounterexampleHeap, setHeapColumn, emptyHeap]
  have hs := hground 0 { sign := true, height := 2 } hmem
  rcases hs with h | ⟨b, hb, hheight⟩
  · change (2 : Nat) = 1 at h
    omega
  · rcases hb with hb | hb | hb
    · simp [heightGapCounterexampleHeap, setHeapColumn, emptyHeap] at hb
      subst b
      simp at hheight
    · simp [heightGapCounterexampleHeap, setHeapColumn, emptyHeap,
        prevGenerator] at hb
    · simp [heightGapCounterexampleHeap, setHeapColumn, emptyHeap,
        nextGenerator] at hb

def PositiveHeights : List HeapBead → Prop
  | [] => True
  | bead :: rest => 1 ≤ bead.height ∧ PositiveHeights rest

/-- SPECIFIED: the height condition requested for the structural candidate:
positive, strictly descending heights in each individual shaft. It does not
yet impose an order between dependent neighboring shafts. -/
def HeightWellFormed (h : RaagHeap) : Prop :=
  ∀ g, PositiveHeights (h g) ∧ StrictlyDescendingHeights (h g)

def IrreducibleColumn (h : RaagHeap) (g : Generator) :
    List HeapBead → Prop
  | [] => True
  | [_] => True
  | b₁ :: b₂ :: rest =>
      (b₁.sign = b₂.sign ∨ ∃ b',
        (b' ∈ h (prevGenerator g) ∨ b' ∈ h (nextGenerator g)) ∧
          b₂.height < b'.height ∧ b'.height < b₁.height) ∧
        IrreducibleColumn h g (b₂ :: rest)

/-- SPECIFIED: an inverse pair in one shaft is irreducible only when a
dependent neighboring bead lies strictly between its two heights. -/
def IrreducibleHeap (h : RaagHeap) : Prop :=
  ∀ g, IrreducibleColumn h g (h g)

def StructInvariant (h : RaagHeap) : Prop :=
  HeightWellFormed h ∧ IrreducibleHeap h ∧ GroundedHeap h

/-- Two dependent shafts assigned the same layer satisfy per-shaft ordering,
irreducibility, and grounding, but cannot be reconstructed by sequential
pushes: the second push is forced to the next layer. This shows that the
requested three clauses need a cross-shaft height-order condition. -/
def heightTieCounterexampleHeap : RaagHeap :=
  setHeapColumn (setHeapColumn emptyHeap 0 [{ sign := true, height := 1 }])
    1 [{ sign := true, height := 1 }]

theorem heightTieCounterexample_structInvariant :
    StructInvariant heightTieCounterexampleHeap := by
  constructor
  · intro g
    by_cases h0 : g = 0
    · subst g
      simp [PositiveHeights, StrictlyDescendingHeights,
        heightTieCounterexampleHeap, setHeapColumn, emptyHeap]
    · by_cases h1 : g = 1
      · subst g
        simp [PositiveHeights, StrictlyDescendingHeights,
          heightTieCounterexampleHeap, setHeapColumn, emptyHeap]
      · simp [PositiveHeights, StrictlyDescendingHeights,
          heightTieCounterexampleHeap, setHeapColumn, emptyHeap, h0, h1]
  constructor
  · intro g
    by_cases h0 : g = 0
    · subst g
      simp [IrreducibleColumn, heightTieCounterexampleHeap,
        setHeapColumn, emptyHeap]
    · by_cases h1 : g = 1
      · subst g
        simp [IrreducibleColumn, heightTieCounterexampleHeap,
          setHeapColumn, emptyHeap]
      · simp [IrreducibleColumn, heightTieCounterexampleHeap,
          setHeapColumn, emptyHeap, h0, h1]
  · intro g bead hmem
    by_cases h0 : g = 0
    · subst g
      simp [heightTieCounterexampleHeap, setHeapColumn, emptyHeap] at hmem
      subst bead
      left
      rfl
    · by_cases h1 : g = 1
      · subst g
        simp [heightTieCounterexampleHeap, setHeapColumn, emptyHeap] at hmem
        subst bead
        left
        rfl
      · simp [heightTieCounterexampleHeap, setHeapColumn, emptyHeap,
          h0, h1] at hmem

theorem heightTieCounterexample_readback_fails :
    foldHeap (readFoataLayers heightTieCounterexampleHeap) ≠
      heightTieCounterexampleHeap := by
  intro heq
  have hcol := congrFun heq (1 : Generator)
  have hfalse :
      (foldHeap (readFoataLayers heightTieCounterexampleHeap)) 1 ≠
        heightTieCounterexampleHeap 1 := by
    decide
  exact hfalse hcol

/-- SPECIFIED: applying one elementary adjacent swap to a two-letter list. -/
def swapPair (a b : Letter) : List Letter := [b, a]

theorem swapPair_involutive (a b : Letter) : swapPair b a = [a, b] := by
  rfl

/-- PROVED: the cycle has the declared edge from 0 to 1. -/
theorem cycle_zero_one_adjacent : adjacent 0 1 := by
  simp [adjacent]

/-- PROVED: opposite vertices 0 and 6 are not adjacent, and are distinct. -/
theorem cycle_zero_six_commute : commute 0 6 := by
  constructor
  · decide
  · change ¬ ((6 + 12 - 0) % 12 = 1 ∨ (0 + 12 - 6) % 12 = 1)
    decide

/-- PROVED: the small finite trace-residue candidates 0 through 3 do not square
 to 3. This is only an arithmetic check ingredient; it is not the full
crystallographic matrix theorem. -/
theorem no_small_trace_square_eq_three (t : Fin 4) : t.val * t.val ≠ 3 := by
  have ht : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 := by omega
  rcases ht with h | h | h | h
  · have e : t = 0 := Fin.ext h
    subst t
    decide
  · have e : t = 1 := Fin.ext h
    subst t
    decide
  · have e : t = 2 := Fin.ext h
    subst t
    decide
  · have e : t = 3 := Fin.ext h
    subst t
    decide

/-- SPECIFIED: finite branch codes with four first choices and three choices
per subsequent level. These encode the combinatorial branching count only;
they are not identified with RAAG group elements in this module. -/
def branchCode (n : Nat) : Type := Fin (4 * 3 ^ n)

def branchCount (n : Nat) : Nat := 4 * 3 ^ n

theorem branchCode_size (n : Nat) : branchCode n = Fin (branchCount n) := by
  rfl

/-- SPECIFIED: a finite local-fiber model with an independently supplied shell
count. The two local clauses formalize only the stated abstract consistency
predicates, not a geometric incidence theory. -/
structure FiberModel where
  shellCount : Nat → Nat
  observe : Fin 2 → Fin 1
  edgeSource : Fin 1 → Fin 2
  edgeTarget : Fin 1 → Fin 2
  fiberLaw : ∀ x y, observe x = observe y
  incidenceLaw : ∀ e, edgeSource e ≠ edgeTarget e

def toyObserve (_ : Fin 2) : Fin 1 := 0
def toySource (_ : Fin 1) : Fin 2 := 0
def toyTarget (_ : Fin 1) : Fin 2 := 1

def toyFiberLaw : ∀ x y : Fin 2, toyObserve x = toyObserve y := by
  intro x y
  exact Fin.ext (by omega)

def toyIncidenceLaw : ∀ e : Fin 1, toySource e ≠ toyTarget e := by
  intro e h
  have : (0 : Fin 2) = 1 := h
  have hv := congrArg Fin.val this
  simp at hv

def linearFiberModel : FiberModel :=
  ⟨fun n => n, toyObserve, toySource, toyTarget, toyFiberLaw, toyIncidenceLaw⟩

def quadraticFiberModel : FiberModel :=
  ⟨fun n => n * n, toyObserve, toySource, toyTarget, toyFiberLaw, toyIncidenceLaw⟩

theorem linearFiberModel_local : (∀ x y, linearFiberModel.observe x = linearFiberModel.observe y) ∧
    (∀ e, linearFiberModel.edgeSource e ≠ linearFiberModel.edgeTarget e) :=
  ⟨linearFiberModel.fiberLaw, linearFiberModel.incidenceLaw⟩

theorem quadraticFiberModel_local : (∀ x y, quadraticFiberModel.observe x = quadraticFiberModel.observe y) ∧
    (∀ e, quadraticFiberModel.edgeSource e ≠ quadraticFiberModel.edgeTarget e) :=
  ⟨quadraticFiberModel.fiberLaw, quadraticFiberModel.incidenceLaw⟩

theorem fiberModels_same_local_axioms :
    linearFiberModel.fiberLaw = quadraticFiberModel.fiberLaw ∧
    linearFiberModel.incidenceLaw = quadraticFiberModel.incidenceLaw := by
  exact ⟨rfl, rfl⟩

theorem fiberModels_different_shell_count :
    linearFiberModel.shellCount 2 ≠ quadraticFiberModel.shellCount 2 := by
  decide

/-- SPECIFIED: external base labels used in the cardinality-two ambiguity
witness. -/
inductive BaseLabel where
  | BG_CLEAN_101
  | BG_CLEAN_102
  deriving DecidableEq, Repr

/-- SPECIFIED: an admissible base carries only the internal consistency facts;
no external identification with an actual empirical base is supplied. -/
structure BaseWitness where
  label : BaseLabel
  fiberLaw : Prop
  fiberLawHolds : fiberLaw
  incidenceLaw : Prop
  incidenceLawHolds : incidenceLaw

def base101 : BaseWitness := ⟨.BG_CLEAN_101, True, True.intro, True, True.intro⟩
def base102 : BaseWitness := ⟨.BG_CLEAN_102, True, True.intro, True, True.intro⟩

def InternallyAdmissible (b : BaseWitness) : Prop := b.fiberLaw ∧ b.incidenceLaw

def UniqueActualBase : Prop := ∀ a b : BaseWitness,
  InternallyAdmissible a → InternallyAdmissible b → a = b

theorem base101_admissible : InternallyAdmissible base101 := ⟨base101.fiberLawHolds, base101.incidenceLawHolds⟩
theorem base102_admissible : InternallyAdmissible base102 := ⟨base102.fiberLawHolds, base102.incidenceLawHolds⟩
theorem base101_ne_base102 : base101 ≠ base102 := by
  intro h
  cases h

theorem not_unique_actual_base : ¬ UniqueActualBase := by
  intro h
  exact base101_ne_base102 (h base101 base102 base101_admissible base102_admissible)

/-- PROVED: explicit local witnesses show that the abstract local clauses do
not determine the supplied shell-count function. -/
theorem local_fiber_axioms_do_not_determine_shell_count :
    linearFiberModel.fiberLaw = quadraticFiberModel.fiberLaw ∧
    linearFiberModel.incidenceLaw = quadraticFiberModel.incidenceLaw ∧
    linearFiberModel.shellCount 2 ≠ quadraticFiberModel.shellCount 2 := by
  exact ⟨rfl, rfl, fiberModels_different_shell_count⟩

/-- SPECIFIED: letters in the free group on generators `a` and `b`. -/
inductive F2Letter where
  | a | aInv | b | bInv
  deriving DecidableEq, Repr

def inverseF2 : F2Letter → F2Letter
  | .a => .aInv
  | .aInv => .a
  | .b => .bInv
  | .bInv => .b

def IsReducedF2 : List F2Letter → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => inverseF2 x ≠ y ∧ IsReducedF2 (y :: rest)

/-- SPECIFIED: a freely reduced word represented by its letter list plus a
proof that no adjacent inverse pair occurs. -/
abbrev ReducedF2Word := { letters : List F2Letter // IsReducedF2 letters }

def branchLetter : Bool → F2Letter
  | true => .a
  | false => .b

theorem branchLetter_injective : ∀ {x y}, branchLetter x = branchLetter y → x = y := by
  intro x y h
  cases x <;> cases y <;> simp [branchLetter] at h ⊢

theorem positiveBranchLetters_reduced (bits : List Bool) :
    IsReducedF2 (bits.map branchLetter) := by
  induction bits with
  | nil => trivial
  | cons b rest ih =>
      cases rest with
      | nil => trivial
      | cons c tail =>
          constructor
          · cases b <;> cases c <;> decide
          · exact ih

def encodeBranchToF2 (bits : List Bool) : ReducedF2Word :=
  ⟨bits.map branchLetter, positiveBranchLetters_reduced bits⟩

theorem encodeBranchToF2_length (bits : List Bool) :
    (encodeBranchToF2 bits).1.length = bits.length := by
  simp [encodeBranchToF2]

theorem map_branchLetter_injective : ∀ {xs ys : List Bool},
    xs.map branchLetter = ys.map branchLetter → xs = ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons y ys => simp at h
  | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at h
          have hxy : x = y := branchLetter_injective h.1
          subst y
          have htail : xs.map branchLetter = ys.map branchLetter := h.2
          simp [ih htail]

theorem encodeBranchToF2_injective : ∀ {x y}, encodeBranchToF2 x = encodeBranchToF2 y → x = y := by
  intro x y h
  apply map_branchLetter_injective
  exact congrArg Subtype.val h

def binaryBranchCount (n : Nat) : Nat := 2 ^ n

theorem binaryBranchCount_zero : binaryBranchCount 0 = 1 := by
  rfl

theorem binaryBranchCount_succ (n : Nat) :
    binaryBranchCount (n + 1) = 2 * binaryBranchCount n := by
  simp [binaryBranchCount, Nat.pow_succ, Nat.mul_comm]

/-- SPECIFIED: an integer 2×2 matrix by its four entries. -/
structure IntMat2 where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
  deriving DecidableEq, Repr

def mul2 (A B : IntMat2) : IntMat2 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10,
   A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10,
   A.m10 * B.m01 + A.m11 * B.m11⟩

def trace2 (A : IntMat2) : Int := A.m00 + A.m11

def det2 (A : IntMat2) : Int := A.m00 * A.m11 - A.m01 * A.m10

def identity2 : IntMat2 := ⟨1, 0, 0, 1⟩

def sub2 (A B : IntMat2) : IntMat2 :=
  ⟨A.m00 - B.m00, A.m01 - B.m01, A.m10 - B.m10, A.m11 - B.m11⟩

def scale2 (c : Int) (A : IntMat2) : IntMat2 :=
  ⟨c * A.m00, c * A.m01, c * A.m10, c * A.m11⟩

def add2 (A B : IntMat2) : IntMat2 :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m10 + B.m10, A.m11 + B.m11⟩

def zero2 : IntMat2 := ⟨0, 0, 0, 0⟩

theorem intMat2_ext {A B : IntMat2}
    (h00 : A.m00 = B.m00) (h01 : A.m01 = B.m01)
    (h10 : A.m10 = B.m10) (h11 : A.m11 = B.m11) : A = B := by
  cases A with
  | mk a b c d =>
    cases B with
    | mk e f g h => simp_all

theorem mul2_zero_right (A : IntMat2) : mul2 A zero2 = zero2 := by
  cases A <;> simp [mul2, zero2]

theorem mul2_zero_left (A : IntMat2) : mul2 zero2 A = zero2 := by
  cases A <;> simp [mul2, zero2]

theorem mul2_add_right (A B C : IntMat2) :
    mul2 A (add2 B C) = add2 (mul2 A B) (mul2 A C) := by
  cases A with
  | mk a b c d =>
    cases B with
    | mk e f g h =>
      cases C with
      | mk i j k l =>
        simp [mul2, add2, Int.mul_add, Int.add_mul, Int.add_assoc,
          Int.add_comm, Int.add_left_comm]

theorem mul2_add_left (A B C : IntMat2) :
    mul2 (add2 A B) C = add2 (mul2 A C) (mul2 B C) := by
  cases A with
  | mk a b c d =>
    cases B with
    | mk e f g h =>
      cases C with
      | mk i j k l =>
        simp [mul2, add2, Int.mul_add, Int.add_mul, Int.add_assoc,
          Int.add_comm, Int.add_left_comm]

theorem mul2_scale_right (A B : IntMat2) (c : Int) :
    mul2 A (scale2 c B) = scale2 c (mul2 A B) := by
  cases A with
  | mk a b d e =>
    cases B with
    | mk f g h i =>
      simp [mul2, scale2, Int.mul_add, Int.add_mul, Int.mul_assoc,
        Int.mul_comm, Int.mul_left_comm]

theorem mul2_scale_left (A B : IntMat2) (c : Int) :
    mul2 (scale2 c A) B = scale2 c (mul2 A B) := by
  cases A with
  | mk a b d e =>
    cases B with
    | mk f g h i =>
      simp [mul2, scale2, Int.mul_add, Int.add_mul, Int.mul_assoc,
        Int.mul_comm, Int.mul_left_comm]

theorem scale2_add (c : Int) (A B : IntMat2) :
    scale2 c (add2 A B) = add2 (scale2 c A) (scale2 c B) := by
  cases A with
  | mk a b d e =>
    cases B with
    | mk f g h i =>
      simp [scale2, add2, Int.mul_add]

theorem scale2_scale (a b : Int) (A : IntMat2) :
    scale2 a (scale2 b A) = scale2 (a * b) A := by
  cases A <;> simp [scale2, Int.mul_assoc]

theorem add2_scale (a b : Int) (A : IntMat2) :
    add2 (scale2 a A) (scale2 b A) = scale2 (a + b) A := by
  cases A <;> simp [add2, scale2, Int.add_mul]

theorem mul2_identity_right (A : IntMat2) : mul2 A identity2 = A := by
  cases A <;> simp [mul2, identity2]

theorem mul2_identity_left (A : IntMat2) : mul2 identity2 A = A := by
  cases A <;> simp [mul2, identity2]

def pow2 : Nat → IntMat2 → IntMat2
  | 0, _ => identity2
  | n + 1, A => mul2 A (pow2 n A)

theorem mul2_assoc (A B C : IntMat2) :
    mul2 (mul2 A B) C = mul2 A (mul2 B C) := by
  cases A with
  | mk a b c d =>
    cases B with
    | mk e f g h =>
      cases C with
      | mk i j k l =>
        simp [mul2, Int.mul_assoc, Int.mul_add, Int.add_mul,
          Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem det2_mul (A B : IntMat2) : det2 (mul2 A B) = det2 A * det2 B := by
  cases A with
  | mk a b c d =>
    cases B with
    | mk e f g h =>
      simp only [det2, mul2, Int.mul_sub, Int.sub_mul, Int.mul_add,
        Int.add_mul, Int.sub_eq_add_neg]
      simp [Int.neg_add, Int.mul_neg, Int.neg_mul, Int.neg_neg,
        Int.mul_comm, Int.mul_left_comm, Int.mul_assoc,
        Int.add_comm, Int.add_left_comm, Int.add_assoc] <;> omega

theorem pow2_add (m n : Nat) (A : IntMat2) :
    pow2 (m + n) A = mul2 (pow2 m A) (pow2 n A) := by
  induction m with
  | zero =>
      cases n <;> simp [pow2, identity2, mul2]
  | succ m ih =>
      simp only [Nat.succ_add, pow2]
      rw [ih, mul2_assoc]

theorem det2_pow2 (n : Nat) (A : IntMat2) :
    det2 (pow2 n A) = det2 A ^ n := by
  induction n with
  | zero => simp [pow2, identity2, det2, Int.pow_zero]
  | succ n ih =>
      simp only [pow2]
      rw [det2_mul, ih]
      rw [Int.pow_succ]
      simp [Int.mul_comm]

theorem int_pow12_eq_one_cases (z : Int) (hz : z ^ 12 = 1) :
    z = 1 ∨ z = -1 := by
  have powabs : ∀ n : Nat, (z ^ n).natAbs = z.natAbs ^ n := by
    intro n
    induction n with
    | zero => simp [Int.pow_zero]
    | succ n ih => simp [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]
  have habs : z.natAbs ^ 12 = 1 := by
    rw [← powabs]
    simpa using congrArg Int.natAbs hz
  have hlt : z.natAbs < 2 := by
    by_cases h : z.natAbs < 2
    · exact h
    · have hge : 2 ≤ z.natAbs := Nat.le_of_not_gt h
      have hp : 2 ^ 12 ≤ z.natAbs ^ 12 := Nat.pow_le_pow_left hge 12
      have hconst : 2 ^ 12 = 4096 := by decide
      rw [hconst] at hp
      omega
  have hone : z.natAbs = 1 := by
    have hcases : z.natAbs = 0 ∨ z.natAbs = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0] at habs
    · exact h1
  cases z with
  | ofNat n =>
      simp at hone
      subst n
      exact Or.inl rfl
  | negSucc n =>
      simp at hone
      have hn : n = 0 := by omega
      subst n
      exact Or.inr rfl

theorem int_square_eq_four (t : Int) (h : t * t = 4) :
    t = 2 ∨ t = -2 := by
  have hn : t.natAbs * t.natAbs = 4 := by
    have hh := congrArg Int.natAbs h
    rw [Int.natAbs_mul] at hh
    simpa using hh
  have hlt : t.natAbs < 3 := by
    by_cases hlt : t.natAbs < 3
    · exact hlt
    · have hge : 3 ≤ t.natAbs := Nat.le_of_not_gt hlt
      have hp : 3 * 3 ≤ t.natAbs * t.natAbs := Nat.mul_le_mul hge hge
      omega
  have hcases : t.natAbs = 0 ∨ t.natAbs = 1 ∨ t.natAbs = 2 := by omega
  have hnat : t.natAbs = 2 := by
    rcases hcases with h0 | h1 | h2
    · simp [h0] at hn
    · simp [h1] at hn
    · exact h2
  cases t with
  | ofNat n =>
      simp at hnat
      subst n
      exact Or.inl rfl
  | negSucc n =>
      simp at hnat
      have hnn : n = 1 := by omega
      subst n
      exact Or.inr rfl

/-- Linear cancellation kernel used after the matrix entries are expanded.
Keeping products opaque here lets the Presburger proof remain fully
constructive. -/
theorem int_add_cancel3 (x y z : Int) :
    x + (y + (z + (-x + (-y + -z)))) = 0 := by
  omega

theorem cayley_hamilton2 (A : IntMat2) :
    (sub2 (sub2 (mul2 A A) (scale2 (trace2 A) A))
      (scale2 (-(det2 A)) identity2)).m00 = 0 ∧
    (sub2 (sub2 (mul2 A A) (scale2 (trace2 A) A))
      (scale2 (-(det2 A)) identity2)).m01 = 0 ∧
    (sub2 (sub2 (mul2 A A) (scale2 (trace2 A) A))
      (scale2 (-(det2 A)) identity2)).m10 = 0 ∧
    (sub2 (sub2 (mul2 A A) (scale2 (trace2 A) A))
      (scale2 (-(det2 A)) identity2)).m11 = 0 := by
  cases A with
  | mk a b c d =>
    simp [sub2, mul2, scale2, trace2, det2, identity2, Int.add_assoc,
      Int.add_left_comm, Int.add_comm, Int.mul_comm, Int.mul_add, Int.add_mul,
      Int.sub_eq_add_neg, Int.neg_add]
    constructor
    · exact int_add_cancel3 (a * a) (a * d) (b * c)
    · exact int_add_cancel3 (a * d) (b * c) (d * d)

theorem int_sub_sub_eq (x y z : Int) (h : x - y - z = 0) :
    x = y + z := by
  omega

theorem int_sub_eq (x y : Int) (h : x - y = 0) : x = y := by
  omega

theorem cayley_hamilton2_eq (A : IntMat2) :
    mul2 A A = add2 (scale2 (trace2 A) A)
      (scale2 (-(det2 A)) identity2) := by
  cases A with
  | mk a b c d =>
      have H := cayley_hamilton2 (⟨a, b, c, d⟩ : IntMat2)
      simp [sub2, mul2, scale2, add2, trace2, det2, identity2] at H
      rcases H with ⟨h00, h01, h10, h11⟩
      simp [mul2, scale2, add2, trace2, det2, identity2]
      constructor
      · exact int_sub_sub_eq _ _ _ h00
      · constructor
        · exact int_sub_eq _ _ h01
        · constructor
          · exact int_sub_eq _ _ h10
          · exact int_sub_sub_eq _ _ _ h11

theorem involution_det_one_trace (X : IntMat2)
    (hx : mul2 X X = identity2) (hd : det2 X = 1) :
    (trace2 X = 2 ∧ X = identity2) ∨
      (trace2 X = -2 ∧ X = scale2 (-1) identity2) := by
  have hch := cayley_hamilton2_eq X
  cases X with
  | mk a b c d =>
      simp [trace2, det2, mul2, scale2, add2, identity2] at hx hd hch
      rcases hx with ⟨hx00, hx01, hx10, hx11⟩
      rcases hch with ⟨hc00, hc01, hc10, hc11⟩
      have hta : (a + d) * a = 2 := by omega
      have htb : (a + d) * b = 0 := by omega
      have htc : (a + d) * c = 0 := by omega
      have htd : (a + d) * d = 2 := by omega
      have hsquare : (a + d) * (a + d) = 4 := by
        calc
          (a + d) * (a + d) = (a + d) * a + (a + d) * d := by
            rw [Int.mul_add]
          _ = 2 + 2 := by omega
          _ = 4 := by omega
      rcases int_square_eq_four (a + d) hsquare with htr | htr
      · left
        constructor
        · exact htr
        · simp [identity2]
          constructor
          · rw [htr] at hta
            omega
          · constructor
            · rw [htr] at htb
              omega
            · constructor
              · rw [htr] at htc
                omega
              · rw [htr] at htd
                omega
      · right
        constructor
        · exact htr
        · simp [identity2, scale2]
          constructor
          · rw [htr] at hta
            omega
          · constructor
            · rw [htr] at htb
              omega
            · constructor
              · rw [htr] at htc
                omega
              · rw [htr] at htd
                omega

def linear2 (A : IntMat2) (a b : Int) : IntMat2 :=
  add2 (scale2 a A) (scale2 b identity2)

theorem mul2_linear_left (A : IntMat2) (a b : Int) :
    mul2 A (linear2 A a b) =
      linear2 A (a * trace2 A + b) (-(a * det2 A)) := by
  rw [linear2, mul2_add_right, mul2_scale_right, mul2_scale_right,
    mul2_identity_right, cayley_hamilton2_eq A]
  cases A with
  | mk c d e f =>
      simp [linear2, add2, scale2, Int.mul_add, Int.add_mul,
        Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.mul_neg,
        Int.neg_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm]

def powerCoeffs (A : IntMat2) : Nat → Int × Int
  | 0 => (0, 1)
  | n + 1 =>
      ((powerCoeffs A n).1 * trace2 A + (powerCoeffs A n).2,
        -((powerCoeffs A n).1 * det2 A))

theorem pow2_linear (A : IntMat2) (n : Nat) :
    pow2 n A = linear2 A (powerCoeffs A n).1 (powerCoeffs A n).2 := by
  induction n with
  | zero => simp [pow2, linear2, powerCoeffs, scale2, add2, identity2]
  | succ n ih =>
      simp only [pow2, powerCoeffs]
      rw [ih, mul2_linear_left]

theorem powerCoeff6_a_det_one (A : IntMat2) (hd : det2 A = 1) :
    (powerCoeffs A 6).1 =
      trace2 A ^ 5 - 4 * trace2 A ^ 3 + 3 * trace2 A := by
  simp [powerCoeffs, hd, Int.pow_succ, Int.pow_zero, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.mul_add, Int.add_mul, Int.sub_eq_add_neg,
    Int.neg_mul, Int.mul_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  have h4 : trace2 A * (trace2 A * (trace2 A * 4)) =
      4 * (trace2 A * (trace2 A * trace2 A)) := by ac_rfl
  rw [h4]
  omega

theorem powerCoeff6_b_det_one (A : IntMat2) (hd : det2 A = 1) :
    (powerCoeffs A 6).2 =
      -(trace2 A ^ 4) + 3 * trace2 A ^ 2 - 1 := by
  simp [powerCoeffs, hd, Int.pow_succ, Int.pow_zero, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.mul_add, Int.add_mul, Int.sub_eq_add_neg,
    Int.neg_mul, Int.mul_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  have h3 : trace2 A * (trace2 A * 3) = 3 * (trace2 A * trace2 A) := by ac_rfl
  rw [h3]
  omega

theorem powerCoeff6_a_det_neg_one (A : IntMat2) (hd : det2 A = -1) :
    (powerCoeffs A 6).1 =
      trace2 A ^ 5 + 4 * trace2 A ^ 3 + 3 * trace2 A := by
  simp [powerCoeffs, hd, Int.pow_succ, Int.pow_zero, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.mul_add, Int.add_mul, Int.sub_eq_add_neg,
    Int.neg_mul, Int.mul_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  have h4 : trace2 A * (trace2 A * (trace2 A * 4)) =
      4 * (trace2 A * (trace2 A * trace2 A)) := by ac_rfl
  rw [h4]
  omega

theorem powerCoeff6_b_det_neg_one (A : IntMat2) (hd : det2 A = -1) :
    (powerCoeffs A 6).2 = trace2 A ^ 4 + 3 * trace2 A ^ 2 + 1 := by
  simp [powerCoeffs, hd, Int.pow_succ, Int.pow_zero, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.mul_add, Int.add_mul, Int.sub_eq_add_neg,
    Int.neg_mul, Int.mul_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  have h3 : trace2 A * (trace2 A * 3) = 3 * (trace2 A * trace2 A) := by ac_rfl
  rw [h3]
  omega

theorem trace2_linear2 (A : IntMat2) (a b : Int) :
    trace2 (linear2 A a b) = a * trace2 A + 2 * b := by
  cases A with
  | mk x y z w =>
      simp [trace2, linear2, add2, scale2, identity2, Int.mul_add,
        Int.add_mul, Int.mul_assoc, Int.add_assoc, Int.add_comm,
        Int.add_left_comm] <;> omega

theorem tracePoly6_det_one (t : Int) :
    (t ^ 5 - 4 * t ^ 3 + 3 * t) * t +
        2 * (-(t ^ 4) + 3 * t ^ 2 - 1) =
      t ^ 6 - 6 * t ^ 4 + 9 * t ^ 2 - 2 := by
  simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_add, Int.add_mul, Int.sub_eq_add_neg,
    Int.neg_mul, Int.mul_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  have h42 : t * (t * (t * (t * 2))) = 2 * (t * (t * (t * t))) := by ac_rfl
  have h23 : t * (t * 3) = 3 * (t * t) := by ac_rfl
  have h44 : t * (t * (t * (t * 4))) = 4 * (t * (t * (t * t))) := by ac_rfl
  have h26 : t * (t * 6) = 6 * (t * t) := by ac_rfl
  have hR4 : t * (t * (6 * (t * t))) = 6 * (t * (t * (t * t))) := by ac_rfl
  have h29 : t * (t * 9) = 9 * (t * t) := by ac_rfl
  rw [h42, h23, h44, h26, hR4, h29]
  omega

theorem tracePoly6_det_neg_one (t : Int) :
    (t ^ 5 + 4 * t ^ 3 + 3 * t) * t +
        2 * (t ^ 4 + 3 * t ^ 2 + 1) =
      t ^ 6 + 6 * t ^ 4 + 9 * t ^ 2 + 2 := by
  simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_add, Int.add_mul, Int.sub_eq_add_neg,
    Int.neg_mul, Int.mul_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  have h42 : t * (t * (t * (t * 2))) = 2 * (t * (t * (t * t))) := by ac_rfl
  have h23 : t * (t * 3) = 3 * (t * t) := by ac_rfl
  have h44 : t * (t * (t * (t * 4))) = 4 * (t * (t * (t * t))) := by ac_rfl
  have h26 : t * (t * 6) = 6 * (t * t) := by ac_rfl
  have hR4 : t * (t * (6 * (t * t))) = 6 * (t * (t * (t * t))) := by ac_rfl
  have h29 : t * (t * 9) = 9 * (t * t) := by ac_rfl
  rw [h42, h23, h44, h26, hR4, h29]
  omega

theorem trace2_pow6_det_one (A : IntMat2) (hd : det2 A = 1) :
    trace2 (pow2 6 A) =
      trace2 A ^ 6 - 6 * trace2 A ^ 4 + 9 * trace2 A ^ 2 - 2 := by
  rw [pow2_linear, trace2_linear2,
    powerCoeff6_a_det_one A hd, powerCoeff6_b_det_one A hd]
  exact tracePoly6_det_one (trace2 A)

theorem trace2_pow6_det_neg_one (A : IntMat2) (hd : det2 A = -1) :
    trace2 (pow2 6 A) =
      trace2 A ^ 6 + 6 * trace2 A ^ 4 + 9 * trace2 A ^ 2 + 2 := by
  rw [pow2_linear, trace2_linear2,
    powerCoeff6_a_det_neg_one A hd, powerCoeff6_b_det_neg_one A hd]
  exact tracePoly6_det_neg_one (trace2 A)


theorem no_nat_square_three (n : Nat) : n * n ≠ 3 := by
  intro h
  have hn : n < 4 := by
    by_cases hlt : n < 4
    · exact hlt
    · have hge : 4 ≤ n := Nat.le_of_not_gt hlt
      have hm : 4 * 4 ≤ n * n := Nat.mul_le_mul hge hge
      omega
  have hv : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hv with h0 | h1 | h2 | h3
  · subst n; omega
  · subst n; omega
  · subst n; omega
  · subst n; omega

theorem no_int_square_three (t : Int) : t * t ≠ 3 := by
  intro h
  have habs : (t * t).natAbs = (3 : Int).natAbs := congrArg Int.natAbs h
  rw [Int.natAbs_mul] at habs
  have hn : t.natAbs * t.natAbs = 3 := by simpa using habs
  exact no_nat_square_three t.natAbs hn

theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  rcases Int.le_total 0 t with hp | hn
  · exact Int.mul_nonneg hp hp
  · have hp : 0 ≤ -t := by omega
    have h := Int.mul_nonneg hp hp
    calc
      0 ≤ (-t) * (-t) := h
      _ = t * t := by simp only [Int.neg_mul_neg]

theorem int_sq_eq_zero (t : Int) (h : t * t = 0) : t = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h
  · exact h
  · exact h

theorem int_pow2_eq_zero (t : Int) (h : t ^ 2 = 0) : t = 0 := by
  apply int_sq_eq_zero t
  simpa [Int.pow_succ, Int.pow_zero] using h

theorem negative_trace_six_impossible_det_neg_one (t : Int)
    (h : t ^ 6 + 6 * t ^ 4 + 9 * t ^ 2 + 2 = -2) : False := by
  have h2 : 0 ≤ t ^ 2 := by
    have hs := int_sq_nonneg t
    simpa [Int.pow_succ, Int.pow_zero] using hs
  have h4 : 0 ≤ t ^ 4 := by
    have hs := int_sq_nonneg (t * t)
    simpa [Int.pow_succ, Int.pow_zero, Int.mul_assoc] using hs
  have h6 : 0 ≤ t ^ 6 := by
    have hs := int_sq_nonneg (t ^ 3)
    have hp : t ^ 6 = (t ^ 3) * (t ^ 3) := by
      simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]
    rw [hp]
    exact hs
  omega

theorem trace_six_negative_two_det_one_forces_zero (t : Int)
    (h : t ^ 6 - 6 * t ^ 4 + 9 * t ^ 2 - 2 = -2) : t = 0 := by
  have hp : t ^ 6 - 6 * t ^ 4 + 9 * t ^ 2 = 0 := by omega
  have hf : t ^ 6 - 6 * t ^ 4 + 9 * t ^ 2 =
      t ^ 2 * (t ^ 2 - 3) * (t ^ 2 - 3) := by
    simp [Int.pow_succ, Int.pow_zero, Int.mul_sub, Int.sub_mul, Int.mul_add,
      Int.add_mul, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_neg, Int.mul_assoc,
      Int.mul_comm, Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm]
    have hnum : (6 : Int) = 3 + 3 := by decide
    have h6 : t * (t * (t * (t * 6))) =
        t * (t * (t * (t * 3))) + t * (t * (t * (t * 3))) := by
      rw [hnum]
      simp only [Int.mul_add]
    rw [h6]
    omega
  rw [hf] at hp
  have hz : t ^ 2 * (t ^ 2 - 3) * (t ^ 2 - 3) = 0 := hp
  rw [Int.mul_eq_zero] at hz
  rcases hz with hleft | hright
  · rw [Int.mul_eq_zero] at hleft
    rcases hleft with hsquare | hthree
    · exact int_pow2_eq_zero t hsquare
    · have hsquare : t ^ 2 = 3 := by omega
      exact False.elim (no_int_square_three t
        (by simpa [Int.pow_succ, Int.pow_zero] using hsquare))
  · have hsquare : t ^ 2 = 3 := by omega
    exact False.elim (no_int_square_three t
      (by simpa [Int.pow_succ, Int.pow_zero] using hsquare))

theorem order12_matrix_reduction (M : IntMat2)
    (hM : pow2 12 M = identity2) :
    pow2 4 M = identity2 ∨ pow2 6 M = identity2 := by
  have hdet : det2 M ^ 12 = 1 := by
    have hd := det2_pow2 12 M
    rw [hM] at hd
    simpa [identity2] using hd.symm
  have hdCases := int_pow12_eq_one_cases (det2 M) hdet
  have hX2 : mul2 (pow2 6 M) (pow2 6 M) = identity2 := by
    rw [← pow2_add 6 6 M]
    simpa using hM
  have hXdet : det2 (pow2 6 M) = 1 := by
    rw [det2_pow2]
    rcases hdCases with hd | hd <;> simp [hd]
  have hX := involution_det_one_trace (pow2 6 M) hX2 hXdet
  rcases hX with hPlus | hMinus
  · exact Or.inr hPlus.2
  · have htX : trace2 (pow2 6 M) = -2 := hMinus.1
    rcases hdCases with hd | hd
    · have ht := trace2_pow6_det_one M hd
      have ht0 : trace2 M = 0 :=
        trace_six_negative_two_det_one_forces_zero (trace2 M) (by rw [← htX, ht])
      have hM2 : pow2 2 M = scale2 (-1) identity2 := by
        have hc := cayley_hamilton2_eq M
        rw [ht0, hd] at hc
        simpa [pow2, scale2, add2, identity2, mul2] using hc
      left
      rw [pow2_add 2 2 M, hM2]
      simp [mul2, scale2, identity2]
    · have ht := trace2_pow6_det_neg_one M hd
      have hfalse := negative_trace_six_impossible_det_neg_one (trace2 M)
        (by rw [← htX, ht])
      exact False.elim hfalse




/-- PROVED: the explicit cyclotomic trace invariant required by a primitive
order-12 lattice action is impossible over the integers. This is the arithmetic
obstruction ingredient; deriving that invariant from an arbitrary matrix order
hypothesis remains a separate obligation. -/
theorem no_order12_trace_invariant (M : IntMat2)
    (htrace : trace2 M * trace2 M = 3) : False :=
  no_int_square_three (trace2 M) htrace

end Block3_7

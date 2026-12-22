import block_3_7.RaagNoGo

namespace Block4_0

/-- The C₁₂ generator carrier is reused directly from the Block-3.7 piling. -/
abbrev Generator := Block3_7.Generator
abbrev SignedGenerator := Block3_7.Letter

/-- Equal or cyclically adjacent shafts are dependent. -/
def dependent (i j : Generator) : Prop := i = j ∨ Block3_7.adjacent i j

/-- Oriented presentation of the two neighboring shafts in the 12-cycle. -/
def Adjacent (i j : Generator) : Prop :=
  j = Block3_7.prevGenerator i ∨ j = Block3_7.nextGenerator i

theorem adjacent_iff_cycle (i j : Generator) :
    Block3_7.adjacent i j ↔ Adjacent i j := by
  constructor
  · intro hadj
    unfold Block3_7.adjacent at hadj
    rcases hadj with hprev | hnext
    · right
      apply Fin.ext
      change j.val = (i.val + 1) % 12
      omega
    · left
      apply Fin.ext
      change j.val = (i.val + 11) % 12
      omega
  · intro hadj
    rcases hadj with hprev | hnext
    · right
      have hv := congrArg Fin.val hprev
      change j.val = (i.val + 11) % 12 at hv
      change (i.val + 12 - j.val) % 12 = 1
      omega
    · left
      have hv := congrArg Fin.val hnext
      change j.val = (i.val + 1) % 12 at hv
      change (j.val + 12 - i.val) % 12 = 1
      omega

/-- Distinct non-adjacent shafts commute; signs do not affect dependence. -/
def independent (i j : Generator) : Prop := Block3_7.commute i j

instance dependentDecidable (i j : Generator) : Decidable (dependent i j) := by
  unfold dependent Block3_7.adjacent
  infer_instance

def signedIndependent (a b : SignedGenerator) : Prop :=
  independent a.generator b.generator

def inverse (a : SignedGenerator) : SignedGenerator :=
  { a with positive := !a.positive }

theorem dependent_symmetric (i j : Generator) : dependent i j ↔ dependent j i := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr ((Block3_7.adjacent_symmetric i j).mp h)
  · intro h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr ((Block3_7.adjacent_symmetric j i).mp h)

theorem independent_symmetric (i j : Generator) : independent i j ↔ independent j i :=
  Block3_7.commute_symmetric i j

theorem signedIndependent_symmetric (a b : SignedGenerator) :
    signedIndependent a b ↔ signedIndependent b a :=
  independent_symmetric a.generator b.generator

theorem inverse_involutive (a : SignedGenerator) : inverse (inverse a) = a := by
  cases a with
  | mk generator positive => cases positive <;> rfl

/-- The RAAG word congruence: adjacent independent swaps and adjacent inverse
cancellation. Its quotient is kept distinct from the piling carrier below. -/
inductive WordEquivalent : List SignedGenerator → List SignedGenerator → Prop
  | refl (word : List SignedGenerator) : WordEquivalent word word
  | symm {left right : List SignedGenerator} :
      WordEquivalent left right → WordEquivalent right left
  | trans {left middle right : List SignedGenerator} :
      WordEquivalent left middle → WordEquivalent middle right →
      WordEquivalent left right
  | commute (pre suffix : List SignedGenerator) (a b : SignedGenerator)
      (h : signedIndependent a b) :
      WordEquivalent (pre ++ [a, b] ++ suffix) (pre ++ [b, a] ++ suffix)
  | cancel (pre suffix : List SignedGenerator) (a : SignedGenerator) :
      WordEquivalent (pre ++ [a, inverse a] ++ suffix) (pre ++ suffix)

def wordSetoid : Setoid (List SignedGenerator) where
  r := WordEquivalent
  iseqv := {
    refl := WordEquivalent.refl
    symm := @WordEquivalent.symm
    trans := @WordEquivalent.trans
  }

abbrev RAAGElement := Quotient wordSetoid

def wordClass (word : List SignedGenerator) : RAAGElement :=
  Quotient.mk wordSetoid word

/-- Canonical carrier: the C₁₂ piling stack from Block 3.7. -/
abbrev Heap := Block3_7.RaagHeap
abbrev GroundedHeap := Block3_7.GroundedHeap
abbrev ValidHeap := Block3_7.WellFormedHeap
abbrev IrreducibleHeap := Block3_7.IrreducibleHeap

def emptyHeap : Heap := Block3_7.emptyHeap

def foldHeap (word : List SignedGenerator) : Heap := Block3_7.foldHeap word

/-- Restrict every shaft to beads whose height is at most `m`. -/
def heapTruncate (h : Heap) (m : Nat) : Heap :=
  fun g => (h g).filter (fun b => decide (b.height ≤ m))

def readFoataLayers (h : Heap) : List (List SignedGenerator) :=
  (List.range (Block3_7.maxHeapHeight h)).map
    (fun n => Block3_7.heapLayer h (n + 1))

def readFoataWord (h : Heap) : List SignedGenerator :=
  (readFoataLayers h).join

/-- A layered readout aligns list position `k` with heap height `k + 1`.
Each indexed block is exactly the signed-generator readout of that height;
the list length records the maximal occupied height. `heapLayer` fixes the
within-layer generator order by its explicit 0-through-11 concatenation. -/
def FoataLayering (layers : List (List SignedGenerator)) (h : Heap) : Prop :=
  layers = (List.range (Block3_7.maxHeapHeight h)).map
    (fun k => Block3_7.heapLayer h (k + 1))

/-- A nonempty height layer contains at least one signed generator. -/
def LayerNonempty (layer : List SignedGenerator) : Prop := layer ≠ []

/-- A layer is written in strictly increasing generator-index order. -/
def LayerSorted (layer : List SignedGenerator) : Prop :=
  layer.Pairwise (fun a b => a.generator.val < b.generator.val)

/-- Every distinct pair of letters in a layer belongs to independent shafts. -/
def LayerAntichain (layer : List SignedGenerator) : Prop :=
  layer.Pairwise (fun a b => signedIndependent a b)

/-- Every letter at height `m > 1` has a dependent support letter at `m - 1`. -/
def LayerMinimallySupported (h : Heap) (m : Nat) : Prop :=
  ∀ a ∈ Block3_7.heapLayer h m,
    ∃ b ∈ Block3_7.heapLayer h (m - 1), dependent a.generator b.generator

/-- Regression: without `StackOrdered`, a shaft may contain two beads at one
height, so the raw height layer need not be strictly sorted. -/
def repeatedHeightLayerHeap : Heap := fun g =>
  if g = 0 then
    [{ sign := true, height := 1 }, { sign := false, height := 1 }]
  else []

theorem heapLayer_sorted_needs_stack_order :
    Block3_7.heapLayer repeatedHeightLayerHeap 1 =
        [⟨0, true⟩, ⟨0, false⟩] ∧
      ¬ LayerSorted (Block3_7.heapLayer repeatedHeightLayerHeap 1) := by
  constructor
  · simp [repeatedHeightLayerHeap, Block3_7.heapLayer,
      Block3_7.lettersAtHeight]
  · simp [LayerSorted, repeatedHeightLayerHeap,
      Block3_7.heapLayer, Block3_7.lettersAtHeight]

theorem foataLayering_length {layers : List (List SignedGenerator)}
    {h : Heap} (hl : FoataLayering layers h) :
    layers.length = Block3_7.maxHeapHeight h := by
  rw [hl]
  simp

/-- The canonical extraction is aligned with the heap's height-indexed layers. -/
theorem readFoataLayers_layering (h : Heap) :
    FoataLayering (readFoataLayers h) h := by
  rfl

/-- A height-indexed, canonically ordered Foata layering is unique as a list. -/
theorem foataLayering_unique {layers : List (List SignedGenerator)}
    {h : Heap} (hl : FoataLayering layers h) :
    layers = readFoataLayers h := by
  exact hl

theorem readFoataWord_eq_block3 (h : Heap) :
    readFoataWord h = Block3_7.readFoataLayers h := by
  unfold readFoataWord readFoataLayers Block3_7.readFoataLayers
  have haux : ∀ n : Nat,
      ((List.range n).map (fun k => Block3_7.heapLayer h (k + 1))).join =
        Block3_7.readFoataAux h n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [List.range_succ, List.map_append, List.join_append,
        Block3_7.readFoataAux, ih]
  exact haux (Block3_7.maxHeapHeight h)

def heapOfWord (word : List SignedGenerator) : Heap := foldHeap word

theorem heapOfWord_valid (word : List SignedGenerator) : ValidHeap (heapOfWord word) :=
  ⟨word, rfl⟩

/-- Strictly descending bead heights within one shaft. -/
def StrictDesc : List Block3_7.HeapBead → Prop
  | [] => True
  | b :: rest => (∀ c ∈ rest, c.height < b.height) ∧ StrictDesc rest

/-- Piling beads are always above the ground layer. -/
def PositiveHeights (xs : List Block3_7.HeapBead) : Prop :=
  ∀ b ∈ xs, 0 < b.height

/-- Local stack regularity preserved by every piling push. -/
def StackOrdered (h : Heap) : Prop :=
  ∀ g, StrictDesc (h g) ∧ PositiveHeights (h g)

theorem lettersAtHeight_nil_of_lt (g : Generator) (m : Nat)
    (xs : List Block3_7.HeapBead)
    (hlt : ∀ b ∈ xs, b.height < m) :
    Block3_7.lettersAtHeight g m xs = [] := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
      have hb : b.height ≠ m := by
        intro heq
        have := hlt b (by simp)
        omega
      have hrest : ∀ c ∈ rest, c.height < m := by
        intro c hc
        exact hlt c (List.mem_cons_of_mem _ hc)
      simp [Block3_7.lettersAtHeight, hb, ih hrest]

theorem lettersAtHeight_length_le_one (g : Generator) (m : Nat)
    (xs : List Block3_7.HeapBead) (hs : StrictDesc xs) :
    (Block3_7.lettersAtHeight g m xs).length ≤ 1 := by
  induction xs with
  | nil => simp [Block3_7.lettersAtHeight]
  | cons b rest ih =>
      have htail : StrictDesc rest := hs.2
      by_cases heq : b.height = m
      · have hlt : ∀ c ∈ rest, c.height < m := by
          intro c hc
          rw [← heq]
          exact hs.1 c hc
        have hnil := lettersAtHeight_nil_of_lt g m rest hlt
        simp [Block3_7.lettersAtHeight, heq, hnil]
      · simpa [Block3_7.lettersAtHeight, heq] using ih htail

theorem pairwise_of_length_le_one {α : Type} (xs : List α)
    (r : α → α → Prop) (hn : xs.length ≤ 1) : xs.Pairwise r := by
  cases xs with
  | nil => simp
  | cons a rest =>
      cases rest with
      | nil => simp
      | cons b tail => simp at hn

theorem lettersAtHeight_sorted (g : Generator) (m : Nat)
    (xs : List Block3_7.HeapBead) (hs : StrictDesc xs) :
    LayerSorted (Block3_7.lettersAtHeight g m xs) := by
  apply pairwise_of_length_le_one
  exact lettersAtHeight_length_le_one g m xs hs

theorem lettersAtHeight_generator {g : Generator} {m : Nat}
    {xs : List Block3_7.HeapBead} {a : SignedGenerator}
    (ha : a ∈ Block3_7.lettersAtHeight g m xs) : a.generator = g := by
  induction xs with
  | nil => simp [Block3_7.lettersAtHeight] at ha
  | cons b rest ih =>
      simp only [Block3_7.lettersAtHeight, List.mem_append] at ha
      rcases ha with ha | ha
      · by_cases hb : b.height = m
        · simp [hb, List.mem_singleton] at ha
          subst a
          rfl
        · simp [hb] at ha
      · exact ih ha

theorem lettersAtHeight_mem_bead {g : Generator} {m : Nat}
    {xs : List Block3_7.HeapBead} {a : SignedGenerator}
    (ha : a ∈ Block3_7.lettersAtHeight g m xs) :
    ∃ bead ∈ xs, bead.height = m ∧ a = ⟨g, bead.sign⟩ := by
  induction xs with
  | nil => simp [Block3_7.lettersAtHeight] at ha
  | cons bead rest ih =>
      simp only [Block3_7.lettersAtHeight, List.mem_append] at ha
      rcases ha with ha | ha
      · by_cases hm : bead.height = m
        · simp [hm, List.mem_singleton] at ha
          subst a
          exact ⟨bead, by simp, hm, rfl⟩
        · simp [hm] at ha
      · obtain ⟨b, hb, hbm, hletter⟩ := ih ha
        exact ⟨b, List.mem_cons_of_mem _ hb, hbm, hletter⟩

theorem pairwise_join_map_sorted (gs : List Generator)
    (f : Generator → List SignedGenerator)
    (hgs : gs.Pairwise (fun a b => a.val < b.val))
    (hwithin : ∀ g, (f g).Pairwise
      (fun a b => a.generator.val < b.generator.val))
    (hgenerator : ∀ g a, a ∈ f g → a.generator = g) :
    (gs.map f).join.Pairwise
      (fun a b => a.generator.val < b.generator.val) := by
  induction gs with
  | nil => simp
  | cons g rest ih =>
      have hgs' := List.pairwise_cons.mp hgs
      have htail := ih hgs'.2
      rw [List.map_cons, List.join_cons]
      apply List.pairwise_append.mpr
      refine ⟨hwithin g, htail, ?_⟩
      intro a ha b hb
      obtain ⟨column, hcolumn, hbcolumn⟩ := List.mem_join.mp hb
      obtain ⟨g', hg', hcolumnEq⟩ := List.mem_map.mp hcolumn
      subst column
      have hga := hgenerator g a ha
      have hgb := hgenerator g' b hbcolumn
      have hlt := hgs'.1 g' hg'
      rw [hga, hgb]
      exact hlt

theorem pairwise_join_map_nodup (gs : List Generator)
    (f : Generator → List SignedGenerator)
    (hgs : gs.Nodup) (r : SignedGenerator → SignedGenerator → Prop)
    (hwithin : ∀ g, (f g).Pairwise r)
    (hcross : ∀ g, g ∈ gs → ∀ g', g' ∈ gs → g ≠ g' →
      ∀ a ∈ f g, ∀ b ∈ f g', r a b) :
    (gs.map f).join.Pairwise r := by
  induction gs with
  | nil => simp
  | cons g rest ih =>
      have hnodup := List.nodup_cons.mp hgs
      have htail := ih hnodup.2 (by
        intro x hx y hy hne a ha b hb
        exact hcross x (List.mem_cons_of_mem _ hx)
          y (List.mem_cons_of_mem _ hy) hne a ha b hb)
      rw [List.map_cons, List.join_cons]
      apply List.pairwise_append.mpr
      refine ⟨hwithin g, htail, ?_⟩
      intro a ha b hb
      obtain ⟨column, hcolumn, hbcolumn⟩ := List.mem_join.mp hb
      obtain ⟨g', hg', hcolumnEq⟩ := List.mem_map.mp hcolumn
      subst column
      have hne : g ≠ g' := by
        intro heq
        subst g'
        exact hnodup.1 hg'
      exact hcross g (by simp) g' (List.mem_cons_of_mem _ hg') hne a ha b hbcolumn

theorem heapLayer_sorted (h : Heap) (m : Nat) (hh : StackOrdered h) :
    LayerSorted (Block3_7.heapLayer h m) := by
  let generators : List Generator :=
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let block (g : Generator) := Block3_7.lettersAtHeight g m (h g)
  have hgens : generators.Pairwise (fun a b => a.val < b.val) := by
    dsimp [generators]
    decide
  have hwithin : ∀ g, (block g).Pairwise
      (fun a b => a.generator.val < b.generator.val) := by
    intro g
    exact lettersAtHeight_sorted g m (h g) (hh g).1
  have hgenerator : ∀ g a, a ∈ block g → a.generator = g := by
    intro g a ha
    exact lettersAtHeight_generator ha
  have hjoined : (generators.map block).join.Pairwise
      (fun a b => a.generator.val < b.generator.val) := by
    exact pairwise_join_map_sorted generators block hgens hwithin hgenerator
  have hlayer : Block3_7.heapLayer h m = (generators.map block).join := by
    simp [generators, block, Block3_7.heapLayer, List.join]
  change (Block3_7.heapLayer h m).Pairwise
    (fun a b => a.generator.val < b.generator.val)
  rw [hlayer]
  exact hjoined

/-- Distinct adjacent shafts have no beads at a common height. -/
def DependentHeightDisjoint (h : Heap) : Prop :=
  ∀ s₁ s₂ : Generator, s₁ ≠ s₂ → Adjacent s₁ s₂ →
    ∀ b₁ ∈ h s₁, ∀ b₂ ∈ h s₂, b₁.height ≠ b₂.height

theorem heapLayer_antichain (h : Heap) (m : Nat)
    (hh : StackOrdered h) (hd : DependentHeightDisjoint h) :
    LayerAntichain (Block3_7.heapLayer h m) := by
  let generators : List Generator :=
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let block (g : Generator) := Block3_7.lettersAtHeight g m (h g)
  have hgens : generators.Nodup := by
    dsimp [generators]
    decide
  have hwithin : ∀ g, LayerAntichain (block g) := by
    intro g
    apply pairwise_of_length_le_one
    exact lettersAtHeight_length_le_one g m (h g) (hh g).1
  have hcross : ∀ g, g ∈ generators → ∀ g', g' ∈ generators → g ≠ g' →
      ∀ a ∈ block g, ∀ b ∈ block g', signedIndependent a b := by
    intro g hg g' hg' hne a ha b hb
    have hga := lettersAtHeight_generator ha
    have hgb := lettersAtHeight_generator hb
    change Block3_7.commute a.generator b.generator
    unfold Block3_7.commute
    constructor
    · intro heq
      apply hne
      calc
        g = a.generator := hga.symm
        _ = b.generator := heq
        _ = g' := hgb
    · intro hadj
      rw [hga, hgb] at hadj
      have hadj' : Adjacent g g' := (adjacent_iff_cycle g g').mp hadj
      obtain ⟨ba, hba, hbah, _⟩ := lettersAtHeight_mem_bead ha
      obtain ⟨bb, hbb, hbbh, _⟩ := lettersAtHeight_mem_bead hb
      have hheight := hd g g' hne hadj' ba hba bb hbb
      apply hheight
      calc
        ba.height = m := hbah
        _ = bb.height := hbbh.symm
  have hjoined : (generators.map block).join.Pairwise
      (fun a b => signedIndependent a b) :=
    pairwise_join_map_nodup generators block hgens _ hwithin hcross
  have hlayer : Block3_7.heapLayer h m = (generators.map block).join := by
    simp [generators, block, Block3_7.heapLayer, List.join]
  change (Block3_7.heapLayer h m).Pairwise
    (fun a b => signedIndependent a b)
  rw [hlayer]
  exact hjoined

theorem bead_mem_lettersAtHeight {g : Generator} {m : Nat}
    {xs : List Block3_7.HeapBead} {b : Block3_7.HeapBead}
    (hb : b ∈ xs) (hbm : b.height = m) :
    (⟨g, b.sign⟩ : SignedGenerator) ∈ Block3_7.lettersAtHeight g m xs := by
  induction xs with
  | nil => simp at hb
  | cons c rest ih =>
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp [Block3_7.lettersAtHeight, hbm]
      · simp only [Block3_7.lettersAtHeight, List.mem_append]
        exact Or.inr (ih hb)

theorem heapLayer_mem_of_bead {h : Heap} {g : Generator} {m : Nat}
    {b : Block3_7.HeapBead} (hb : b ∈ h g) (hbm : b.height = m) :
    (⟨g, b.sign⟩ : SignedGenerator) ∈ Block3_7.heapLayer h m := by
  let generators : List Generator := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let block (k : Generator) := Block3_7.lettersAtHeight k m (h k)
  have hgen : g ∈ generators := by
    simp only [generators, List.mem_cons, List.mem_singleton, Fin.ext_iff]
    omega
  have hlayer : Block3_7.heapLayer h m = (generators.map block).join := by
    simp [generators, block, Block3_7.heapLayer, List.join]
  rw [hlayer, List.mem_join]
  refine ⟨block g, ?_, ?_⟩
  · rw [List.mem_map]
    exact ⟨g, hgen, rfl⟩
  · exact bead_mem_lettersAtHeight hb hbm

theorem heapLayer_mem_bead {h : Heap} {m : Nat} {a : SignedGenerator}
    (ha : a ∈ Block3_7.heapLayer h m) :
    ∃ g b, b ∈ h g ∧ b.height = m ∧ a = ⟨g, b.sign⟩ := by
  let generators : List Generator := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let block (g : Generator) := Block3_7.lettersAtHeight g m (h g)
  have hlayer : Block3_7.heapLayer h m = (generators.map block).join := by
    simp [generators, block, Block3_7.heapLayer, List.join]
  rw [hlayer, List.mem_join] at ha
  obtain ⟨letters, hletters, ha⟩ := ha
  obtain ⟨g, _, hlettersEq⟩ := List.mem_map.mp hletters
  subst letters
  obtain ⟨b, hb, hbm, hletter⟩ := lettersAtHeight_mem_bead ha
  exact ⟨g, b, hb, hbm, hletter⟩

theorem strictDesc_filter {xs : List Block3_7.HeapBead}
    (hs : StrictDesc xs) (p : Block3_7.HeapBead → Bool) :
    StrictDesc (xs.filter p) := by
  induction xs with
  | nil => simp [StrictDesc]
  | cons b rest ih =>
      by_cases hp : p b
      · simp only [List.filter_cons, hp, if_pos]
        constructor
        · intro c hc
          exact hs.1 c ((List.mem_filter.mp hc).1)
        · exact ih hs.2
      · simpa only [List.filter_cons, hp, if_neg] using ih hs.2

theorem stackOrdered_heapTruncate (h : Heap) (m : Nat)
    (hh : StackOrdered h) : StackOrdered (heapTruncate h m) := by
  intro g
  constructor
  · exact strictDesc_filter (hh g).1 _
  · intro b hb
    exact (hh g).2 b ((List.mem_filter.mp hb).1)

theorem topHeight_heapTruncate_le (h : Heap) (m : Nat) (g : Generator)
    (hh : StackOrdered h) : Block3_7.topHeight (heapTruncate h m) g ≤ m := by
  cases hcol : heapTruncate h m g with
  | nil => simp [Block3_7.topHeight, hcol]
  | cons b rest =>
      have hb : b ∈ heapTruncate h m g := by simp [hcol]
      have hle : b.height ≤ m :=
        of_decide_eq_true ((List.mem_filter.mp hb).2)
      simp [Block3_7.topHeight, hcol]
      exact hle

theorem heapLayer_minimallySupported (h : Heap) (m : Nat)
    (hgrounded : GroundedHeap h) (hm : 1 < m) :
    LayerMinimallySupported h m := by
  intro a ha
  let generators : List Generator := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let block (g : Generator) := Block3_7.lettersAtHeight g m (h g)
  have hlayer : Block3_7.heapLayer h m = (generators.map block).join := by
    simp [generators, block, Block3_7.heapLayer, List.join]
  rw [hlayer, List.mem_join] at ha
  obtain ⟨layer, hlayerMem, ha⟩ := ha
  obtain ⟨g, hgenMem, hlayerEq⟩ := List.mem_map.mp hlayerMem
  subst layer
  obtain ⟨bead, hbead, hheight, hletter⟩ := lettersAtHeight_mem_bead ha
  subst a
  rcases hgrounded g bead hbead with hground | ⟨support, hsupport, hsupportHeight⟩
  · omega
  · have supportHeight : support.height = m - 1 := by omega
    rcases hsupport with hs | hp | hn
    · refine ⟨⟨g, support.sign⟩, ?_, ?_⟩
      · exact heapLayer_mem_of_bead hs supportHeight
      · exact Or.inl rfl
    · refine ⟨⟨Block3_7.prevGenerator g, support.sign⟩, ?_, ?_⟩
      · exact heapLayer_mem_of_bead hp supportHeight
      · exact Or.inr ((adjacent_iff_cycle _ _).mpr (Or.inl rfl))
    · refine ⟨⟨Block3_7.nextGenerator g, support.sign⟩, ?_, ?_⟩
      · exact heapLayer_mem_of_bead hn supportHeight
      · exact Or.inr ((adjacent_iff_cycle _ _).mpr (Or.inr rfl))

theorem maxColumnHeight_pos_mem (xs : List Block3_7.HeapBead)
    (hpos : 0 < Block3_7.maxColumnHeight xs) :
    ∃ b ∈ xs, b.height = Block3_7.maxColumnHeight xs := by
  induction xs with
  | nil => simp [Block3_7.maxColumnHeight] at hpos
  | cons c rest ih =>
      by_cases hle : c.height ≤ Block3_7.maxColumnHeight rest
      · have heq : max c.height (Block3_7.maxColumnHeight rest) =
            Block3_7.maxColumnHeight rest := Nat.max_eq_right hle
        rw [Block3_7.maxColumnHeight, heq] at hpos ⊢
        obtain ⟨b, hb, hbh⟩ := ih hpos
        exact ⟨b, List.mem_cons_of_mem _ hb, hbh⟩
      · have hlt : Block3_7.maxColumnHeight rest < c.height := by omega
        have heq : max c.height (Block3_7.maxColumnHeight rest) = c.height :=
          Nat.max_eq_left (Nat.le_of_lt hlt)
        rw [Block3_7.maxColumnHeight, heq] at hpos ⊢
        exact ⟨c, by simp, rfl⟩

theorem foldl_maxColumnHeight_source (columns : List (List Block3_7.HeapBead)) :
    ∀ acc, (columns.foldl (fun n xs => max n (Block3_7.maxColumnHeight xs)) acc = acc) ∨
      ∃ xs ∈ columns,
        Block3_7.maxColumnHeight xs =
          columns.foldl (fun n xs => max n (Block3_7.maxColumnHeight xs)) acc := by
  induction columns with
  | nil => intro acc; simp
  | cons column rest ih =>
      intro acc
      have htail := ih (max acc (Block3_7.maxColumnHeight column))
      rw [List.foldl_cons]
      rcases htail with htail | ⟨xs, hxs, hxsh⟩
      · by_cases hacc : max acc (Block3_7.maxColumnHeight column) = acc
        · left
          rw [htail, hacc]
        · have hcol : max acc (Block3_7.maxColumnHeight column) =
              Block3_7.maxColumnHeight column := by omega
          right
          refine ⟨column, by simp, ?_⟩
          rw [htail, hcol]
      · right
        exact ⟨xs, List.mem_cons_of_mem _ hxs, hxsh⟩

theorem maxHeapHeight_pos_mem (h : Heap)
    (hmaxpos : 0 < Block3_7.maxHeapHeight h) :
    ∃ g b, b ∈ h g ∧ b.height = Block3_7.maxHeapHeight h := by
  let generators : List Generator := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  have hcolumns : Block3_7.heapColumns h = generators.map h := by
    simp [generators, Block3_7.heapColumns]
  have hsource := foldl_maxColumnHeight_source (Block3_7.heapColumns h) 0
  have hsource' : (Block3_7.heapColumns h).foldl
      (fun n column => max n (Block3_7.maxColumnHeight column)) 0 = 0 ∨
      ∃ column ∈ Block3_7.heapColumns h,
        Block3_7.maxColumnHeight column = Block3_7.maxHeapHeight h := by
    simpa [Block3_7.maxHeapHeight] using hsource
  rcases hsource' with hzero | ⟨column, hcolumn, hcolumnHeight⟩
  · have hzero' : Block3_7.maxHeapHeight h = 0 := by
      simpa [Block3_7.maxHeapHeight] using hzero
    have hfalse : False := by omega
    exact hfalse.elim
  · rw [hcolumns] at hcolumn
    obtain ⟨g, hg, hcolumnEq⟩ := List.mem_map.mp hcolumn
    subst column
    obtain ⟨bead, hbead, hbeadHeight⟩ :=
      maxColumnHeight_pos_mem (h g) (by rw [hcolumnHeight]; exact hmaxpos)
    exact ⟨g, bead, hbead, by rw [← hcolumnHeight]; exact hbeadHeight⟩

theorem heapLayer_max_nonempty (h : Heap)
    (hmaxpos : 0 < Block3_7.maxHeapHeight h) :
    LayerNonempty (Block3_7.heapLayer h (Block3_7.maxHeapHeight h)) := by
  obtain ⟨g, b, hb, hbh⟩ := maxHeapHeight_pos_mem h hmaxpos
  intro hempty
  have hmem := heapLayer_mem_of_bead hb hbh
  rw [hempty] at hmem
  simp at hmem

theorem heapLayer_nonempty_of_top (h : Heap) (hgrounded : GroundedHeap h)
    (htop : LayerNonempty (Block3_7.heapLayer h (Block3_7.maxHeapHeight h))) :
    ∀ d k, k + d = Block3_7.maxHeapHeight h → 1 ≤ k →
      LayerNonempty (Block3_7.heapLayer h k) := by
  intro d
  induction d with
  | zero =>
      intro k hEq hk
      have hkEq : k = Block3_7.maxHeapHeight h := by omega
      subst k
      exact htop
  | succ d ih =>
      intro k hEq hk
      have hnext : (k + 1) + d = Block3_7.maxHeapHeight h := by omega
      have hnextNonempty := ih (k + 1) hnext (by omega)
      cases hnextLayer : Block3_7.heapLayer h (k + 1) with
      | nil => exact False.elim (hnextNonempty hnextLayer)
      | cons a rest =>
          obtain ⟨b, hb, _⟩ := heapLayer_minimallySupported h (k + 1)
            hgrounded (by omega) a (by simp [hnextLayer])
          intro hempty
          have hb' : b ∈ Block3_7.heapLayer h k := by simpa using hb
          rw [hempty] at hb'
          simp at hb'

theorem heapLayer_nonempty (h : Heap) (m : Nat)
    (hgrounded : GroundedHeap h) (hm : 1 ≤ m)
    (hmmax : m ≤ Block3_7.maxHeapHeight h) :
    LayerNonempty (Block3_7.heapLayer h m) := by
  have hmaxpos : 0 < Block3_7.maxHeapHeight h := by omega
  exact heapLayer_nonempty_of_top h hgrounded
    (heapLayer_max_nonempty h hmaxpos)
    (Block3_7.maxHeapHeight h - m) m (by omega) hm

theorem strictDesc_tail {b : Block3_7.HeapBead} {xs : List Block3_7.HeapBead}
    (h : StrictDesc (b :: xs)) : StrictDesc xs := h.2

theorem strictDesc_mem_le_head {b : Block3_7.HeapBead} {xs : List Block3_7.HeapBead}
    (h : StrictDesc (b :: xs)) {c : Block3_7.HeapBead} (hc : c ∈ b :: xs) :
    c.height ≤ b.height := by
  simp only [List.mem_cons] at hc
  rcases hc with rfl | hc
  · omega
  · have hlt := h.1 c hc
    omega

theorem positive_tail {b : Block3_7.HeapBead} {xs : List Block3_7.HeapBead}
    (h : PositiveHeights (b :: xs)) : PositiveHeights xs := by
  intro c hc
  exact h c (List.mem_cons_of_mem _ hc)

theorem strict_add (b : Block3_7.HeapBead) (rest : List Block3_7.HeapBead)
    (hs : StrictDesc (b :: rest)) (n : Nat) (hn : b.height < n) :
    StrictDesc ({ sign := true, height := n } :: b :: rest) := by
  constructor
  · intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hn
    · exact Nat.lt_trans (hs.1 c hc) hn
  · exact hs

theorem positive_add (b : Block3_7.HeapBead) (rest : List Block3_7.HeapBead)
    (hp : PositiveHeights (b :: rest)) (p : Bool) (n : Nat) (hn : 0 < n) :
    PositiveHeights ({ sign := p, height := n } :: b :: rest) := by
  intro c hc
  simp only [List.mem_cons] at hc
  rcases hc with hnew | hb | hrest
  · subst c
    exact hn
  · subst c
    exact hp b (by simp)
  · exact hp c (List.mem_cons_of_mem b hrest)

theorem stackOrdered_empty : StackOrdered emptyHeap := by
  intro g
  constructor
  · simp [StrictDesc, emptyHeap, Block3_7.emptyHeap]
  · intro b hb
    simp [emptyHeap, Block3_7.emptyHeap] at hb

theorem stackOrdered_push (h : Heap) (x : SignedGenerator)
    (hh : StackOrdered h) : StackOrdered (Block3_7.pushHeap h x) := by
  intro k
  by_cases hk : k = x.generator
  · subst k
    have hs := hh x.generator
    cases hcol : h x.generator with
    | nil =>
      have hpile : Block3_7.pushHeap h x x.generator =
          [{ sign := x.positive, height := Block3_7.dependentHeight h x.generator + 1 }] := by
        simp [Block3_7.pushHeap, Block3_7.setHeapColumn,
          Block3_7.pushHeapColumn, hcol]
      rw [hpile]
      constructor
      · simp [StrictDesc]
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst b
        exact Nat.succ_pos _
    | cons b rest =>
      have hstrict : StrictDesc (b :: rest) := by simpa [hcol] using hs.1
      have hpositive : PositiveHeights (b :: rest) := by simpa [hcol] using hs.2
      let m := max (Block3_7.topHeight h (Block3_7.prevGenerator x.generator))
        (Block3_7.topHeight h (Block3_7.nextGenerator x.generator))
      let cond : Prop := ((b.sign != x.positive) = true) ∧ b.height > m
      by_cases hc : cond
      · have hpile : Block3_7.pushHeap h x x.generator = rest := by
          simp only [Block3_7.pushHeap, Block3_7.setHeapColumn, if_true]
          simp only [Block3_7.pushHeapColumn, hcol]
          rw [if_pos (by simpa [cond, m] using hc)]
        rw [hpile]
        exact ⟨strictDesc_tail hstrict, positive_tail hpositive⟩
      · have htop : Block3_7.topHeight h x.generator = b.height := by
          simp [Block3_7.topHeight, hcol]
        have hnew : b.height < Block3_7.dependentHeight h x.generator + 1 := by
          unfold Block3_7.dependentHeight
          rw [htop]
          omega
        have hnpos : 0 < Block3_7.dependentHeight h x.generator + 1 := by omega
        have hpile : Block3_7.pushHeap h x x.generator =
            { sign := x.positive, height := Block3_7.dependentHeight h x.generator + 1 } :: b :: rest := by
          simp only [Block3_7.pushHeap, Block3_7.setHeapColumn, if_true]
          simp only [Block3_7.pushHeapColumn, hcol]
          rw [if_neg (by simpa [cond, m] using hc)]
        rw [hpile]
        constructor
        · have hs' := strict_add b rest hstrict
              (Block3_7.dependentHeight h x.generator + 1) hnew
          simpa using hs'
        · have hp' := positive_add b rest hpositive x.positive
              (Block3_7.dependentHeight h x.generator + 1) hnpos
          simpa using hp'
  · simpa [Block3_7.pushHeap, Block3_7.setHeapColumn, hk] using hh k

theorem stackOrdered_foldl (h : Heap) (word : List SignedGenerator)
    (hh : StackOrdered h) : StackOrdered (word.foldl Block3_7.pushHeap h) := by
  induction word generalizing h with
  | nil => exact hh
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (Block3_7.pushHeap h a) (stackOrdered_push h a hh)

theorem foldHeap_stackOrdered (word : List SignedGenerator) :
    StackOrdered (foldHeap word) := by
  simpa [foldHeap, Block3_7.foldHeap] using
    stackOrdered_foldl emptyHeap word stackOrdered_empty


theorem member_le_top (h : Heap) (g : Generator)
    (hh : StackOrdered h) {c : Block3_7.HeapBead} (hc : c ∈ h g) :
    c.height ≤ Block3_7.topHeight h g := by
  cases hcol : h g with
  | nil => simp [hcol] at hc
  | cons b rest =>
    have hs : StrictDesc (b :: rest) := by simpa [hcol] using (hh g).1
    have hmem : c ∈ b :: rest := by simpa [hcol] using hc
    have hb := strictDesc_mem_le_head hs hmem
    simpa [Block3_7.topHeight, hcol] using hb

theorem topHeight_heapTruncate_ge_of_bead (h : Heap) (m : Nat)
    (g : Generator) (b : Block3_7.HeapBead) (hh : StackOrdered h)
    (hb : b ∈ h g) (hbm : b.height ≤ m) :
    b.height ≤ Block3_7.topHeight (heapTruncate h m) g := by
  have hb' : b ∈ heapTruncate h m g := by
    apply List.mem_filter.mpr
    refine ⟨hb, ?_⟩
    exact decide_eq_true hbm
  exact member_le_top (heapTruncate h m) g
    (stackOrdered_heapTruncate h m hh) hb'

theorem adjacent_top_le_dep (h : Heap) (g j : Generator)
    (hadj : Adjacent g j) :
    Block3_7.topHeight h j ≤ Block3_7.dependentHeight h g := by
  rcases hadj with hp | hn
  · rw [hp]
    unfold Block3_7.dependentHeight
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · rw [hn]
    unfold Block3_7.dependentHeight
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem dependentHeightDisjoint_empty : DependentHeightDisjoint emptyHeap := by
  intro s₁ s₂ _ _ b₁ hb₁
  simp [emptyHeap, Block3_7.emptyHeap] at hb₁

theorem topHeight_bead (h : Heap) (g : Generator)
    (hp : 0 < Block3_7.topHeight h g) :
    ∃ b : Block3_7.HeapBead, b ∈ h g ∧ b.height = Block3_7.topHeight h g := by
  cases hcol : h g with
  | nil => simp [Block3_7.topHeight, hcol] at hp
  | cons b rest =>
    refine ⟨b, ?_, ?_⟩
    · simp [hcol]
    · simp [Block3_7.topHeight, hcol]

theorem depHeight_support (h : Heap) (g : Generator)
    (hd : 0 < Block3_7.dependentHeight h g) :
    ∃ j : Generator, (j = g ∨ j = Block3_7.prevGenerator g ∨
      j = Block3_7.nextGenerator g) ∧
      ∃ b : Block3_7.HeapBead, b ∈ h j ∧
        b.height = Block3_7.dependentHeight h g := by
  let a := Block3_7.topHeight h g
  let p := Block3_7.topHeight h (Block3_7.prevGenerator g)
  let n := Block3_7.topHeight h (Block3_7.nextGenerator g)
  have heq : Block3_7.dependentHeight h g = max a (max p n) := rfl
  by_cases ha : max p n ≤ a
  · have hm : max a (max p n) = a := Nat.max_eq_left ha
    have haPos : 0 < a := by rw [← hm, ← heq]; exact hd
    obtain ⟨b, hb, hbh⟩ := topHeight_bead h g haPos
    refine ⟨g, Or.inl rfl, b, hb, ?_⟩
    calc
      b.height = a := hbh
      _ = max a (max p n) := hm.symm
      _ = Block3_7.dependentHeight h g := heq.symm


  · have hap : a ≤ max p n := Nat.le_of_not_ge ha
    by_cases hp : n ≤ p
    · have hm2 : max p n = p := Nat.max_eq_left hp
      have hap' : a ≤ p := by simpa [hm2] using hap
      have hm : max a (max p n) = p := by
        rw [hm2]
        exact Nat.max_eq_right hap'
      have hpPos : 0 < p := by rw [← hm, ← heq]; exact hd
      obtain ⟨b, hb, hbh⟩ := topHeight_bead h (Block3_7.prevGenerator g) hpPos
      refine ⟨Block3_7.prevGenerator g, Or.inr (Or.inl rfl), b, hb, ?_⟩
      calc
        b.height = p := hbh
        _ = max a (max p n) := hm.symm
        _ = Block3_7.dependentHeight h g := heq.symm
    · have hpn : p ≤ n := Nat.le_of_not_ge hp
      have hm2 : max p n = n := Nat.max_eq_right hpn
      have han : a ≤ n := by simpa [hm2] using hap
      have hm : max a (max p n) = n := by
        rw [hm2]
        exact Nat.max_eq_right han
      have hnPos : 0 < n := by rw [← hm, ← heq]; exact hd
      obtain ⟨b, hb, hbh⟩ := topHeight_bead h (Block3_7.nextGenerator g) hnPos
      refine ⟨Block3_7.nextGenerator g, Or.inr (Or.inr rfl), b, hb, ?_⟩
      calc
        b.height = n := hbh
        _ = max a (max p n) := hm.symm
        _ = Block3_7.dependentHeight h g := heq.symm

theorem next_prev (g : Generator) :
    Block3_7.nextGenerator (Block3_7.prevGenerator g) = g := by
  apply Fin.ext
  simp [Block3_7.nextGenerator, Block3_7.prevGenerator]
  omega

theorem prev_next (g : Generator) :
    Block3_7.prevGenerator (Block3_7.nextGenerator g) = g := by
  apply Fin.ext
  simp [Block3_7.nextGenerator, Block3_7.prevGenerator]
  omega

theorem adjacent_symm {s₁ s₂ : Generator} (h : Adjacent s₁ s₂) :
    Adjacent s₂ s₁ := by
  rcases h with hp | hn
  · right
    rw [hp]
    exact (next_prev s₁).symm
  · left
    rw [hn]
    exact (prev_next s₁).symm

theorem dependentHeightDisjoint_push_first (h : Heap) (x : SignedGenerator)
    (hd : DependentHeightDisjoint h) (hh : StackOrdered h)
    (j : Generator) (hgj : j ≠ x.generator)
    (hadj : Adjacent x.generator j) :
    ∀ b₁ ∈ Block3_7.pushHeap h x x.generator, ∀ b₂ ∈ h j,
      b₁.height ≠ b₂.height := by
  intro b₁ hb₁ b₂ hb₂ heq
  let g := x.generator
  have htop := member_le_top h j hh hb₂
  have hbound := adjacent_top_le_dep h g j hadj
  cases hcol : h g with
  | nil =>
    let n : Block3_7.HeapBead :=
      { sign := x.positive, height := Block3_7.dependentHeight h g + 1 }
    have hpush : Block3_7.pushHeap h x g = [n] := by
      simp [Block3_7.pushHeap, Block3_7.setHeapColumn,
        Block3_7.pushHeapColumn, Block3_7.dependentHeight,
        Block3_7.topHeight, hcol, n]
    have hbnew : b₁ = n := by simpa [hpush] using hb₁
    subst b₁
    dsimp [n] at heq
    omega
  | cons b rest =>
    let m := max (Block3_7.topHeight h (Block3_7.prevGenerator g))
      (Block3_7.topHeight h (Block3_7.nextGenerator g))
    let cancel := ((b.sign != x.positive) = true) ∧ b.height > m
    by_cases hc : cancel
    · have hpush : Block3_7.pushHeap h x g = rest := by
        simp [Block3_7.pushHeap, Block3_7.setHeapColumn,
          Block3_7.pushHeapColumn, hcol, cancel, hc, m]
      have hbmem : b₁ ∈ h g := by
        rw [hcol]
        exact List.mem_cons_of_mem _ (by simpa [hpush] using hb₁)
      exact hd g j hgj.symm hadj b₁ hbmem b₂ hb₂ heq
    · let n : Block3_7.HeapBead :=
        { sign := x.positive, height := Block3_7.dependentHeight h g + 1 }
      have hpush : Block3_7.pushHeap h x g = n :: b :: rest := by
        simp only [Block3_7.pushHeap, Block3_7.setHeapColumn, if_true]
        simp only [Block3_7.pushHeapColumn, hcol]
        rw [if_neg (by simpa [cancel, m] using hc)]
      have hbmem : b₁ ∈ n :: b :: rest := by simpa [hpush] using hb₁
      simp only [List.mem_cons] at hbmem
      rcases hbmem with rfl | hbmem
      · dsimp [n] at heq
        omega
      · rcases hbmem with hbeq | hbrest
        · subst b₁
          exact hd g j hgj.symm hadj b (by rw [hcol]; simp) b₂ hb₂ heq
        · have hbmem' : b₁ ∈ h g := by
            rw [hcol]
            exact List.mem_cons_of_mem _ hbrest
          exact hd g j hgj.symm hadj b₁ hbmem' b₂ hb₂ heq

theorem dependentHeightDisjoint_push (h : Heap) (x : SignedGenerator)
    (hd : DependentHeightDisjoint h) (hh : StackOrdered h) :
    DependentHeightDisjoint (Block3_7.pushHeap h x) := by
  intro s₁ s₂ hne hadj b₁ hb₁ b₂ hb₂ heq
  by_cases hs₁ : s₁ = x.generator
  · subst s₁
    have hgj : s₂ ≠ x.generator := Ne.symm hne
    have hb₂' : b₂ ∈ h s₂ := by
      simpa [Block3_7.pushHeap, Block3_7.setHeapColumn, hgj] using hb₂
    exact dependentHeightDisjoint_push_first h x hd hh s₂ hgj hadj b₁
      hb₁ b₂ hb₂' heq
  · by_cases hs₂ : s₂ = x.generator
    · subst s₂
      have hadj' : Adjacent x.generator s₁ := adjacent_symm hadj
      have hgj : s₁ ≠ x.generator := hs₁
      have hresult := dependentHeightDisjoint_push_first h x hd hh s₁ hgj hadj'
      have hb₂' : b₂ ∈ Block3_7.pushHeap h x x.generator := by
        simpa [Block3_7.pushHeap, Block3_7.setHeapColumn] using hb₂
      have hb₁' : b₁ ∈ h s₁ := by
        simpa [Block3_7.pushHeap, Block3_7.setHeapColumn, hs₁] using hb₁
      have hne' := hresult b₂ hb₂' b₁ hb₁'
      exact hne' heq.symm
    · have hb₁' : b₁ ∈ h s₁ := by
        simpa [Block3_7.pushHeap, Block3_7.setHeapColumn, hs₁] using hb₁
      have hb₂' : b₂ ∈ h s₂ := by
        simpa [Block3_7.pushHeap, Block3_7.setHeapColumn, hs₂] using hb₂
      exact hd s₁ s₂ hne hadj b₁ hb₁' b₂ hb₂' heq

theorem irreducibleColumn_mono (h h' : Heap) (g : Generator)
    (xs : List Block3_7.HeapBead)
    (hp : ∀ b ∈ h (Block3_7.prevGenerator g),
      b ∈ h' (Block3_7.prevGenerator g))
    (hn : ∀ b ∈ h (Block3_7.nextGenerator g),
      b ∈ h' (Block3_7.nextGenerator g))
    (hi : Block3_7.IrreducibleColumn h g xs) :
    Block3_7.IrreducibleColumn h' g xs := by
  induction xs with
  | nil => simpa [Block3_7.IrreducibleColumn]
  | cons b xs ih =>
    cases xs with
    | nil => simpa [Block3_7.IrreducibleColumn]
    | cons c tail =>
      simp only [Block3_7.IrreducibleColumn] at hi ⊢
      rcases hi with ⟨hpair, htail⟩
      refine ⟨?_, ?_⟩
      · rcases hpair with hs | ⟨w, hw, hlo, hhi⟩
        · exact Or.inl hs
        · rcases hw with hpw | hnw
          · exact Or.inr ⟨w, Or.inl (hp w hpw), hlo, hhi⟩
          · exact Or.inr ⟨w, Or.inr (hn w hnw), hlo, hhi⟩
      · exact ih (by simpa [Block3_7.IrreducibleColumn] using htail)

theorem irreducibleColumn_popTransfer (h h' : Heap) (g : Generator)
    (xs : List Block3_7.HeapBead) (removed : Block3_7.HeapBead)
    (hp : ∀ b ∈ h (Block3_7.prevGenerator g),
      b ∈ h' (Block3_7.prevGenerator g) ∨ b = removed)
    (hn : ∀ b ∈ h (Block3_7.nextGenerator g),
      b ∈ h' (Block3_7.nextGenerator g) ∨ b = removed)
    (hxs : ∀ b ∈ xs, b.height ≤ Block3_7.topHeight h g)
    (hcut : removed.height > Block3_7.topHeight h g)
    (hi : Block3_7.IrreducibleColumn h g xs) :
    Block3_7.IrreducibleColumn h' g xs := by
  induction xs with
  | nil => simpa [Block3_7.IrreducibleColumn]
  | cons b xs ih =>
    cases xs with
    | nil => simpa [Block3_7.IrreducibleColumn]
    | cons c tail =>
      simp only [Block3_7.IrreducibleColumn] at hi ⊢
      rcases hi with ⟨hpair, htail⟩
      refine ⟨?_, ?_⟩
      · rcases hpair with hs | ⟨w, hw, hlo, hhi⟩
        · exact Or.inl hs
        · rcases hw with hpw | hnw
          · rcases hp w hpw with hw' | hremoved
            · exact Or.inr ⟨w, Or.inl hw', hlo, hhi⟩
            · subst w
              have hcTop := hxs b (by simp)
              exact (Nat.lt_asymm hcut (Nat.lt_of_lt_of_le hhi hcTop)).elim
          · rcases hn w hnw with hw' | hremoved
            · exact Or.inr ⟨w, Or.inr hw', hlo, hhi⟩
            · subst w
              have hcTop := hxs b (by simp)
              exact (Nat.lt_asymm hcut (Nat.lt_of_lt_of_le hhi hcTop)).elim
      · apply ih
        · intro z hz
          exact hxs z (List.mem_cons_of_mem _ hz)
        · exact htail

theorem irreducibleColumn_tail (h : Heap) (g : Generator)
    (b : Block3_7.HeapBead) (xs : List Block3_7.HeapBead)
    (hi : Block3_7.IrreducibleColumn h g (b :: xs)) :
    Block3_7.IrreducibleColumn h g xs := by
  cases xs with
  | nil => simp [Block3_7.IrreducibleColumn]
  | cons c tail =>
    simpa [Block3_7.IrreducibleColumn] using hi.2

theorem truncate_head_predecessor_list (h : Heap) (g : Generator) (m : Nat)
    (b c : Block3_7.HeapBead) (rest : List Block3_7.HeapBead)
    (xs : List Block3_7.HeapBead)
    (hs : StrictDesc xs)
    (hi : Block3_7.IrreducibleColumn h g xs)
    (hb : b ∈ xs) (hbm : b.height = m + 1)
    (hfilter : xs.filter (fun z => decide (z.height ≤ m)) = c :: rest) :
    ∃ pre, xs = pre ++ [b, c] ++ rest ∧
      (c.sign = b.sign ∨ ∃ w,
        (w ∈ h (Block3_7.prevGenerator g) ∨
          w ∈ h (Block3_7.nextGenerator g)) ∧
        c.height < w.height ∧ w.height < b.height) := by
  induction xs with
  | nil => simp at hb
  | cons x tail ih =>
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hbTail
      · have hxfilter : decide (b.height ≤ m) = false := by
          simp [hbm]
        have hle : ∀ z ∈ tail, z.height ≤ m := by
          intro z hz
          have hlt := hs.1 z hz
          omega
        have hkeep : tail.filter
            (fun z => decide (z.height ≤ m)) = tail :=
          List.filter_eq_self.mpr (by
            intro z hz
            simp [hle z hz])
        have htailFilter : tail.filter
            (fun z => decide (z.height ≤ m)) = c :: rest := by
          simpa [List.filter_cons, hxfilter] using hfilter
        have htailEq : tail = c :: rest := by
          exact hkeep.symm.trans htailFilter
        have hpair : c.sign = b.sign ∨ ∃ w,
            (w ∈ h (Block3_7.prevGenerator g) ∨
              w ∈ h (Block3_7.nextGenerator g)) ∧
            c.height < w.height ∧ w.height < b.height := by
          have hi' : Block3_7.IrreducibleColumn h g
              (b :: c :: rest) := by simpa [htailEq] using hi
          simp only [Block3_7.IrreducibleColumn] at hi'
          rcases hi' with ⟨hcondition, _⟩
          rcases hcondition with hsame | ⟨w, hw, hlo, hhi⟩
          · exact Or.inl hsame.symm
          · exact Or.inr ⟨w, hw, hlo, hhi⟩
        refine ⟨[], ?_, hpair⟩
        simpa [htailEq]
      · have hxb : b.height < x.height := hs.1 b hbTail
        have hxfilter : decide (x.height ≤ m) = false := by
          have hnot : ¬ x.height ≤ m := by omega
          simp [hnot]
        have htailFilter : tail.filter
            (fun z => decide (z.height ≤ m)) = c :: rest := by
          simpa [List.filter_cons, hxfilter] using hfilter
        have hiTail : Block3_7.IrreducibleColumn h g tail :=
          irreducibleColumn_tail h g x tail hi
        obtain ⟨pre, hxs, hpair⟩ :=
          ih hs.2 hiTail hbTail htailFilter
        refine ⟨x :: pre, ?_, hpair⟩
        simpa [hxs, List.cons_append, List.append_assoc]

theorem truncate_head_predecessor (h : Heap) (g : Generator) (m : Nat)
    (b c : Block3_7.HeapBead) (rest : List Block3_7.HeapBead)
    (hh : StackOrdered h) (_hg : GroundedHeap h)
    (_hd : DependentHeightDisjoint h) (hi : IrreducibleHeap h)
    (hb : b ∈ h g) (hbm : b.height = m + 1)
    (htrunc : heapTruncate h m g = c :: rest) :
    ∃ pre, h g = pre ++ [b, c] ++ rest ∧
      (c.sign = b.sign ∨ ∃ w,
        (w ∈ h (Block3_7.prevGenerator g) ∨
          w ∈ h (Block3_7.nextGenerator g)) ∧
        c.height < w.height ∧ w.height < b.height) := by
  exact truncate_head_predecessor_list h g m b c rest (h g)
    (hh g).1 (hi g) hb hbm htrunc

theorem dependentHeight_heapTruncate_layer (h : Heap) (g : Generator)
    (m : Nat) (b : Block3_7.HeapBead) (hh : StackOrdered h)
    (hg : GroundedHeap h) (hb : b ∈ h g) (hbm : b.height = m + 1) :
    Block3_7.dependentHeight (heapTruncate h m) g = m := by
  have hdepUpper : Block3_7.dependentHeight (heapTruncate h m) g ≤ m := by
    unfold Block3_7.dependentHeight
    have hs := topHeight_heapTruncate_le h m g hh
    have hp := topHeight_heapTruncate_le h m (Block3_7.prevGenerator g) hh
    have hn := topHeight_heapTruncate_le h m (Block3_7.nextGenerator g) hh
    omega
  have hground := hg g b hb
  rcases hground with hbase | ⟨s, hs, hsm⟩
  · have hmzero : m = 0 := by omega
    subst m
    have hself : Block3_7.topHeight (heapTruncate h 0) g = 0 := by
      have hle := topHeight_heapTruncate_le h 0 g hh
      omega
    have hprev : Block3_7.topHeight (heapTruncate h 0)
        (Block3_7.prevGenerator g) = 0 := by
      have hle := topHeight_heapTruncate_le h 0 (Block3_7.prevGenerator g) hh
      omega
    have hnext : Block3_7.topHeight (heapTruncate h 0)
        (Block3_7.nextGenerator g) = 0 := by
      have hle := topHeight_heapTruncate_le h 0 (Block3_7.nextGenerator g) hh
      omega
    unfold Block3_7.dependentHeight
    rw [hself, hprev, hnext]
    rfl
  · have hsm' : s.height = m := by omega
    have hsup : m ≤ Block3_7.dependentHeight (heapTruncate h m) g := by
      rcases hs with hs | hs | hs
      · have ht := topHeight_heapTruncate_ge_of_bead h m g s hh hs (Nat.le_of_eq hsm')
        unfold Block3_7.dependentHeight
        omega
      · have ht := topHeight_heapTruncate_ge_of_bead h m
          (Block3_7.prevGenerator g) s hh hs (Nat.le_of_eq hsm')
        unfold Block3_7.dependentHeight
        omega
      · have ht := topHeight_heapTruncate_ge_of_bead h m
          (Block3_7.nextGenerator g) s hh hs (Nat.le_of_eq hsm')
        unfold Block3_7.dependentHeight
        omega
    omega

theorem pushHeap_layer_elem (h : Heap) (m : Nat) (a : SignedGenerator)
    (hh : StackOrdered h) (hg : GroundedHeap h)
    (hd : DependentHeightDisjoint h) (hi : IrreducibleHeap h)
    (ha : a ∈ Block3_7.heapLayer h (m + 1)) :
    (Block3_7.pushHeap (heapTruncate h m) a) a.generator =
        { sign := a.positive, height := m + 1 } :: heapTruncate h m a.generator ∧
      ∀ g, g ≠ a.generator →
        (Block3_7.pushHeap (heapTruncate h m) a) g = heapTruncate h m g := by
  obtain ⟨g, b, hb, hbm, hletter⟩ := heapLayer_mem_bead ha
  have hag : a.generator = g := by simpa [hletter]
  have hap : a.positive = b.sign := by simpa [hletter]
  subst a
  have hdep := dependentHeight_heapTruncate_layer h g m b hh hg hb hbm
  constructor
  · cases htrunc : heapTruncate h m g with
    | nil =>
      simp [Block3_7.pushHeap, Block3_7.setHeapColumn,
        Block3_7.pushHeapColumn, htrunc, hdep]
    | cons c rest =>
      obtain ⟨pre, hdecomp, hpair⟩ := truncate_head_predecessor h g m b c rest
        hh hg hd hi hb hbm htrunc
      have hnocancel : ¬ (c.sign != b.sign ∧
          c.height > max
            (Block3_7.topHeight (heapTruncate h m) (Block3_7.prevGenerator g))
            (Block3_7.topHeight (heapTruncate h m) (Block3_7.nextGenerator g))) := by
        intro hc
        rcases hpair with hsame | ⟨w, hw, hcw, hwb⟩
        · have hnot : ¬ ((c.sign != b.sign) = true) := by simp [hsame]
          exact hnot hc.1
        · have hwm : w.height ≤ m := by rw [hbm] at hwb; omega
          rcases hw with hw | hw
          · have htop := topHeight_heapTruncate_ge_of_bead h m
              (Block3_7.prevGenerator g) w hh hw hwm
            have hmax : Block3_7.topHeight (heapTruncate h m)
                (Block3_7.prevGenerator g) ≤
                max (Block3_7.topHeight (heapTruncate h m) (Block3_7.prevGenerator g))
                  (Block3_7.topHeight (heapTruncate h m) (Block3_7.nextGenerator g)) :=
              Nat.le_max_left _ _
            omega
          · have htop := topHeight_heapTruncate_ge_of_bead h m
              (Block3_7.nextGenerator g) w hh hw hwm
            have hmax : Block3_7.topHeight (heapTruncate h m)
                (Block3_7.nextGenerator g) ≤
                max (Block3_7.topHeight (heapTruncate h m) (Block3_7.prevGenerator g))
                  (Block3_7.topHeight (heapTruncate h m) (Block3_7.nextGenerator g)) :=
              Nat.le_max_right _ _
            omega
      have hpushColumn : Block3_7.pushHeapColumn (heapTruncate h m)
          ⟨g, b.sign⟩ =
          { sign := b.sign, height := m + 1 } :: c :: rest := by
        simp only [Block3_7.pushHeapColumn, htrunc]
        rw [if_neg (by simpa [hdep] using hnocancel)]
        simp [hdep]
      change Block3_7.setHeapColumn (heapTruncate h m) g
          (Block3_7.pushHeapColumn (heapTruncate h m) ⟨g, b.sign⟩) g = _
      simp [Block3_7.setHeapColumn, htrunc, hpushColumn]
  · intro j hj
    simp [Block3_7.pushHeap, Block3_7.setHeapColumn, hj]

theorem list_mem_split_at {α : Type} {xs : List α} {a : α}
    (ha : a ∈ xs) : ∃ pre suf, xs = pre ++ a :: suf := by
  induction xs with
  | nil => simp at ha
  | cons b rest ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨[], rest, rfl⟩
      · obtain ⟨pre, suf, hsplit⟩ := ih ha
        exact ⟨b :: pre, suf, by simp [hsplit, List.cons_append, List.append_assoc]⟩

theorem foldl_pushHeap_ne_column (h : Heap) (xs : List SignedGenerator)
    (g : Generator) (hne : ∀ a ∈ xs, a.generator ≠ g) :
    (List.foldl Block3_7.pushHeap h xs) g = h g := by
  induction xs generalizing h with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.foldl_cons]
      rw [ih (Block3_7.pushHeap h a) (by
        intro b hb
        exact hne b (List.mem_cons_of_mem _ hb))]
      have hga : g ≠ a.generator := by
        intro heq
        exact hne a (by simp) heq.symm
      simp [Block3_7.pushHeap, Block3_7.setHeapColumn, hga]

theorem pushHeap_foldl_commute (h : Heap) (pre : List SignedGenerator)
    (a : SignedGenerator)
    (hindep : ∀ b ∈ pre, signedIndependent b a) :
    Block3_7.pushHeap (List.foldl Block3_7.pushHeap h pre) a =
      List.foldl Block3_7.pushHeap (Block3_7.pushHeap h a) pre := by
  induction pre generalizing h with
  | nil => rfl
  | cons b rest ih =>
      have hba := hindep b (by simp)
      have hrest : ∀ x ∈ rest, signedIndependent x a := by
        intro x hx
        exact hindep x (List.mem_cons_of_mem _ hx)
      have hcomm : Block3_7.pushHeap (Block3_7.pushHeap h b) a =
          Block3_7.pushHeap (Block3_7.pushHeap h a) b := by
        have hcomm' := Block3_7.pushHeap_commute h b a hba
        exact hcomm'
      simp only [List.foldl_cons]
      rw [ih (Block3_7.pushHeap h b) hrest, hcomm]

theorem filter_height_succ_eq_cons {xs : List Block3_7.HeapBead}
    (hs : StrictDesc xs) (b : Block3_7.HeapBead)
    (hb : b ∈ xs) (hbm : b.height = m + 1) :
    xs.filter (fun z => decide (z.height ≤ m + 1)) =
      b :: xs.filter (fun z => decide (z.height ≤ m)) := by
  induction xs with
  | nil => simp at hb
  | cons c rest ih =>
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · have htail : ∀ z ∈ rest, z.height ≤ m := by
          intro z hz
          have hlt := hs.1 z hz
          omega
        have htailKeep : rest.filter (fun z => decide (z.height ≤ m + 1)) = rest :=
          List.filter_eq_self.mpr (by
            intro z hz
            exact decide_eq_true (Nat.le_trans (htail z hz) (Nat.le_succ m)))
        have htailKeep' : rest.filter (fun z => decide (z.height ≤ m)) = rest :=
          List.filter_eq_self.mpr (by
            intro z hz
            exact decide_eq_true (htail z hz))
        simp [List.filter_cons, hbm, htailKeep, htailKeep']
      · have hgt : b.height < c.height := hs.1 b hb
        have hcm : ¬ c.height ≤ m + 1 := by rw [hbm] at hgt; omega
        have hcm' : ¬ c.height ≤ m := by rw [hbm] at hgt; omega
        have hrest := ih hs.2 hb
        simpa [List.filter_cons, hcm, hcm'] using hrest

theorem filter_height_succ_eq_of_no_bead {xs : List Block3_7.HeapBead}
    (hne : ∀ b ∈ xs, b.height ≠ m + 1) :
    xs.filter (fun b => decide (b.height ≤ m + 1)) =
      xs.filter (fun b => decide (b.height ≤ m)) := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
      have hnot := hne b (by simp)
      have hrest : ∀ c ∈ rest, c.height ≠ m + 1 := by
        intro c hc
        exact hne c (List.mem_cons_of_mem _ hc)
      by_cases hle : b.height ≤ m
      · simp [List.filter_cons, hle, Nat.le_trans hle (Nat.le_succ m), ih hrest]
      · have hnle' : ¬ b.height ≤ m + 1 := by
          intro hbound
          have heq : b.height = m + 1 := by omega
          exact hnot heq
        have hrestEq := ih hrest
        simp [List.filter_cons, hle, hnle', hrestEq]

theorem heapTruncate_succ_eq_layer_bead (h : Heap) (m : Nat)
    (g : Generator) (b : Block3_7.HeapBead) (hh : StackOrdered h)
    (hb : b ∈ h g) (hbm : b.height = m + 1) :
    heapTruncate h (m + 1) g = b :: heapTruncate h m g := by
  simp only [heapTruncate]
  exact filter_height_succ_eq_cons (hh g).1 b hb hbm

theorem heapTruncate_succ_eq_of_no_layer_bead (h : Heap) (m : Nat)
    (g : Generator) (_hh : StackOrdered h)
    (hnone : ∀ a ∈ Block3_7.heapLayer h (m + 1), a.generator ≠ g) :
    heapTruncate h (m + 1) g = heapTruncate h m g := by
  simp only [heapTruncate]
  apply filter_height_succ_eq_of_no_bead
  intro b hb hbm
  have ha : (⟨g, b.sign⟩ : SignedGenerator) ∈ Block3_7.heapLayer h (m + 1) :=
    heapLayer_mem_of_bead hb hbm
  exact hnone _ ha rfl

theorem reconstruct_next_layer (h : Heap) (m : Nat)
    (hh : StackOrdered h) (hg : GroundedHeap h)
    (hd : DependentHeightDisjoint h) (hi : IrreducibleHeap h) :
    List.foldl Block3_7.pushHeap (heapTruncate h m)
        (Block3_7.heapLayer h (m + 1)) = heapTruncate h (m + 1) := by
  let layer := Block3_7.heapLayer h (m + 1)
  have hsorted := heapLayer_sorted h (m + 1) hh
  have hanti := heapLayer_antichain h (m + 1) hh hd
  have hpairSorted : layer.Pairwise (fun a b => a.generator.val < b.generator.val) :=
    hsorted
  have hpairIndep : layer.Pairwise (fun a b => signedIndependent a b) := hanti
  apply funext
  intro g
  by_cases hmem : ∃ a ∈ layer, a.generator = g
  · obtain ⟨a, ha, hag⟩ := hmem
    obtain ⟨pre, suf, hsplit⟩ := list_mem_split_at ha
    have hsplitSorted : (pre ++ a :: suf).Pairwise
        (fun x y => x.generator.val < y.generator.val) := by simpa [hsplit] using hpairSorted
    have hpartsSorted := List.pairwise_append.mp hsplitSorted
    have hpreLess : ∀ x ∈ pre, x.generator.val < a.generator.val := by
      intro x hx
      exact hpartsSorted.2.2 x hx a (by simp)
    have hpostGreater : ∀ x ∈ suf, a.generator.val < x.generator.val := by
      have hp := List.pairwise_cons.mp hpartsSorted.2.1
      intro x hx
      exact hp.1 x hx
    have hsplitIndep : (pre ++ a :: suf).Pairwise
        (fun x y => signedIndependent x y) := by simpa [hsplit] using hpairIndep
    have hpartsIndep := List.pairwise_append.mp hsplitIndep
    have hpreIndep : ∀ x ∈ pre, signedIndependent x a := by
      intro x hx
      exact hpartsIndep.2.2 x hx a (by simp)
    have hpreNe : ∀ x ∈ pre, x.generator ≠ g := by
      intro x hx heq
      have hlt := hpreLess x hx
      rw [heq, hag] at hlt
      omega
    have hpostNe : ∀ x ∈ suf, x.generator ≠ g := by
      intro x hx heq
      have hgt := hpostGreater x hx
      rw [heq, hag] at hgt
      omega
    have hmove := pushHeap_foldl_commute (heapTruncate h m) pre a hpreIndep
    have hwhole : List.foldl Block3_7.pushHeap (heapTruncate h m) layer =
        List.foldl Block3_7.pushHeap
          (Block3_7.pushHeap (heapTruncate h m) a) (pre ++ suf) := by
      rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append]
      rw [hmove]
    rw [hwhole, List.foldl_append]
    have hpreCol : (List.foldl Block3_7.pushHeap
        (Block3_7.pushHeap (heapTruncate h m) a) pre) g =
          (Block3_7.pushHeap (heapTruncate h m) a) g :=
      foldl_pushHeap_ne_column _ _ g hpreNe
    have hsufCol : (List.foldl Block3_7.pushHeap
        (List.foldl Block3_7.pushHeap
          (Block3_7.pushHeap (heapTruncate h m) a) pre) suf) g =
          (List.foldl Block3_7.pushHeap
            (Block3_7.pushHeap (heapTruncate h m) a) pre) g :=
      foldl_pushHeap_ne_column _ _ g hpostNe
    rw [hsufCol, hpreCol]
    have ⟨hinsert, _⟩ := pushHeap_layer_elem h m a hh hg hd hi ha
    obtain ⟨g', b, hb, hbm, hletter⟩ := heapLayer_mem_bead ha
    have hgen : g' = g := by simpa [hletter] using hag
    subst g'
    subst a
    rw [hinsert]
    have htarget := heapTruncate_succ_eq_layer_bead h m g b hh hb hbm
    have hbrec : ({ sign := b.sign, height := m + 1 } : Block3_7.HeapBead) = b := by
      cases b with
      | mk sign height => cases hbm; rfl
    rw [hbrec]
    exact htarget.symm
  · have hno : ∀ a ∈ layer, a.generator ≠ g := by
      intro a ha heq
      exact hmem ⟨a, ha, heq⟩
    have hunchanged := foldl_pushHeap_ne_column (heapTruncate h m) layer g hno
    rw [hunchanged]
    exact (heapTruncate_succ_eq_of_no_layer_bead h m g hh hno).symm

theorem maxColumnHeight_mem_le (xs : List Block3_7.HeapBead)
    {b : Block3_7.HeapBead} (hb : b ∈ xs) :
    b.height ≤ Block3_7.maxColumnHeight xs := by
  induction xs with
  | nil => simp at hb
  | cons c rest ih =>
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hb) (Nat.le_max_right _ _)

theorem foldl_maxColumnHeight_ge_acc
    (columns : List (List Block3_7.HeapBead)) (acc : Nat) :
    acc ≤ columns.foldl (fun n col => max n (Block3_7.maxColumnHeight col)) acc := by
  induction columns generalizing acc with
  | nil => simp
  | cons col rest ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _) (ih (max acc (Block3_7.maxColumnHeight col)))

theorem foldl_maxColumnHeight_ge_mem
    (columns : List (List Block3_7.HeapBead)) (acc : Nat)
    {xs : List Block3_7.HeapBead} (hxs : xs ∈ columns) :
    Block3_7.maxColumnHeight xs ≤
      columns.foldl (fun n col => max n (Block3_7.maxColumnHeight col)) acc := by
  induction columns generalizing acc with
  | nil => simp at hxs
  | cons col rest ih =>
      simp only [List.mem_cons] at hxs
      simp only [List.foldl_cons]
      rcases hxs with hEq | hxs
      · have hbound := Nat.le_trans (Nat.le_max_right acc (Block3_7.maxColumnHeight col))
          (foldl_maxColumnHeight_ge_acc rest (max acc (Block3_7.maxColumnHeight col)))
        simpa [hEq] using hbound
      · exact ih (max acc (Block3_7.maxColumnHeight col)) hxs

theorem heapColumn_mem_heapColumns (h : Heap) (g : Generator) :
    h g ∈ Block3_7.heapColumns h := by
  let generators : List Generator := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  have hg : g ∈ generators := by
    simp only [generators, List.mem_cons, List.mem_singleton, Fin.ext_iff]
    omega
  have hcolumns : Block3_7.heapColumns h = generators.map h := by
    simp [generators, Block3_7.heapColumns]
  rw [hcolumns, List.mem_map]
  exact ⟨g, hg, rfl⟩

theorem bead_height_le_maxHeapHeight (h : Heap) (g : Generator)
    (b : Block3_7.HeapBead) (hb : b ∈ h g) :
    b.height ≤ Block3_7.maxHeapHeight h := by
  have hcol := maxColumnHeight_mem_le (h g) hb
  have hcols := foldl_maxColumnHeight_ge_mem (Block3_7.heapColumns h) 0
    (heapColumn_mem_heapColumns h g)
  simpa [Block3_7.maxHeapHeight] using Nat.le_trans hcol hcols

theorem heapTruncate_zero_eq_empty (h : Heap) (hh : StackOrdered h) :
    heapTruncate h 0 = emptyHeap := by
  funext g
  unfold heapTruncate emptyHeap Block3_7.emptyHeap
  apply List.filter_eq_nil.mpr
  intro b hb
  have hpos := (hh g).2 b hb
  simp [Nat.not_le_of_lt hpos]

theorem heapTruncate_maxHeapHeight_eq (h : Heap) (hh : StackOrdered h) :
    heapTruncate h (Block3_7.maxHeapHeight h) = h := by
  funext g
  unfold heapTruncate
  apply List.filter_eq_self.mpr
  intro b hb
  exact decide_eq_true (bead_height_le_maxHeapHeight h g b hb)

theorem foldFoataPrefix_truncate (h : Heap) (k : Nat)
    (hh : StackOrdered h) (hg : GroundedHeap h)
    (hd : DependentHeightDisjoint h) (hi : IrreducibleHeap h) :
    List.foldl Block3_7.pushHeap emptyHeap
        (((List.range k).map (fun n => Block3_7.heapLayer h (n + 1))).join) =
      heapTruncate h k := by
  induction k with
  | zero =>
      change emptyHeap = heapTruncate h 0
      exact (heapTruncate_zero_eq_empty h hh).symm
  | succ k ih =>
      have hprefix :
          (((List.range (k + 1)).map (fun n => Block3_7.heapLayer h (n + 1))).join) =
            (((List.range k).map (fun n => Block3_7.heapLayer h (n + 1))).join) ++
              Block3_7.heapLayer h (k + 1) := by
        simp [List.range_succ, List.map_append, List.join_append]
      rw [hprefix, List.foldl_append, ih]
      exact reconstruct_next_layer h k hh hg hd hi

theorem foata_readback_roundtrip (h : Heap) (hh : StackOrdered h)
    (hg : GroundedHeap h) (hd : DependentHeightDisjoint h)
    (hi : IrreducibleHeap h) :
    foldHeap (readFoataWord h) = h := by
  have hprefix := foldFoataPrefix_truncate h (Block3_7.maxHeapHeight h)
    hh hg hd hi
  have hlast := heapTruncate_maxHeapHeight_eq h hh
  simpa [foldHeap, Block3_7.foldHeap, readFoataWord, readFoataLayers] using
    hprefix.trans hlast

theorem foataLayering_readback_unique
    {layers : List (List SignedGenerator)} {h : Heap}
    (hl : FoataLayering layers h) (hh : StackOrdered h)
    (hg : GroundedHeap h) (hd : DependentHeightDisjoint h)
    (hi : IrreducibleHeap h) :
    foldHeap layers.join = h := by
  rw [foataLayering_unique hl]
  simpa [readFoataWord] using foata_readback_roundtrip h hh hg hd hi

theorem prev_ne_self (g : Generator) : Block3_7.prevGenerator g ≠ g := by
  intro h
  have hv := congrArg Fin.val h
  simp [Block3_7.prevGenerator] at hv
  omega

theorem next_ne_self (g : Generator) : Block3_7.nextGenerator g ≠ g := by
  intro h
  have hv := congrArg Fin.val h
  simp [Block3_7.nextGenerator] at hv
  omega

theorem irreducible_push (h : Heap) (x : SignedGenerator)
    (hd : DependentHeightDisjoint h) (hh : StackOrdered h)
    (hi : IrreducibleHeap h) :
    IrreducibleHeap (Block3_7.pushHeap h x) := by
  let g := x.generator
  let h' := Block3_7.pushHeap h x
  intro k
  change Block3_7.IrreducibleColumn h' k (h' k)
  by_cases hk : k = g
  · subst k
    cases hcol : h g with
    | nil =>
      simp [h', Block3_7.pushHeap, Block3_7.setHeapColumn,
        Block3_7.pushHeapColumn, Block3_7.IrreducibleColumn, hcol]
    | cons b rest =>
      have hprev : h' (Block3_7.prevGenerator g) = h (Block3_7.prevGenerator g) := by
        simp [h', Block3_7.pushHeap, Block3_7.setHeapColumn, prev_ne_self]
      have hnext : h' (Block3_7.nextGenerator g) = h (Block3_7.nextGenerator g) := by
        simp [h', Block3_7.pushHeap, Block3_7.setHeapColumn, next_ne_self]
      have hold : Block3_7.IrreducibleColumn h g (b :: rest) := by
        simpa [hcol] using hi g
      have htail : Block3_7.IrreducibleColumn h' g (b :: rest) :=
        irreducibleColumn_mono h h' g (b :: rest)
          (by intro c hc; simpa [hprev] using hc)
          (by intro c hc; simpa [hnext] using hc) hold
      let m := max (Block3_7.topHeight h (Block3_7.prevGenerator g))
        (Block3_7.topHeight h (Block3_7.nextGenerator g))
      let cancel := ((b.sign != x.positive) = true) ∧ b.height > m
      by_cases hc : cancel
      · have hpush : h' g = rest := by
          dsimp [h']
          simp only [Block3_7.pushHeap, Block3_7.setHeapColumn, if_true]
          simp only [Block3_7.pushHeapColumn, hcol]
          rw [if_pos (by simpa [cancel, m] using hc)]
        rw [hpush]
        exact irreducibleColumn_tail h' g b rest htail
      · let n : Block3_7.HeapBead :=
          { sign := x.positive, height := Block3_7.dependentHeight h g + 1 }
        have hpush : h' g = n :: b :: rest := by
          dsimp [h']
          simp only [Block3_7.pushHeap, Block3_7.setHeapColumn, if_true]
          simp only [Block3_7.pushHeapColumn, hcol]
          rw [if_neg (by simpa [cancel, m] using hc)]
        have hpair : n.sign = b.sign ∨
            ∃ w, (w ∈ h' (Block3_7.prevGenerator g) ∨
              w ∈ h' (Block3_7.nextGenerator g)) ∧
              b.height < w.height ∧ w.height < n.height := by
          by_cases hsame : b.sign = x.positive
          · exact Or.inl (by simp [n, hsame])
          · have hdiff : ((b.sign != x.positive) = true) := by
              cases hbs : b.sign <;> cases hxp : x.positive <;>
                simp_all [hbs, hxp]
            have hle : b.height ≤ m := by
              by_cases hgt : b.height > m
              · have hcc : cancel := ⟨hdiff, hgt⟩
                exact False.elim (hc (by simpa [cancel] using hcc))
              · omega
            have hbpos : 0 < b.height := by
              have := (hh g).2 b (by simpa [hcol])
              exact this
            have hprevNe : Block3_7.topHeight h (Block3_7.prevGenerator g) ≠ b.height := by
              intro heq
              obtain ⟨w, hw, hwh⟩ := topHeight_bead h (Block3_7.prevGenerator g)
                (by rw [heq]; exact hbpos)
              have hne := hd g (Block3_7.prevGenerator g)
                (Ne.symm (prev_ne_self g)) (Or.inl rfl) b (by simpa [hcol]) w hw
              exact hne (by rw [hwh, heq])
            have hnextNe : Block3_7.topHeight h (Block3_7.nextGenerator g) ≠ b.height := by
              intro heq
              obtain ⟨w, hw, hwh⟩ := topHeight_bead h (Block3_7.nextGenerator g)
                (by rw [heq]; exact hbpos)
              have hne := hd g (Block3_7.nextGenerator g)
                (Ne.symm (next_ne_self g)) (Or.inr rfl) b (by simpa [hcol]) w hw
              exact hne (by rw [hwh, heq])
            have hlt : b.height < m := by
              by_cases hlt' : b.height < m
              · exact hlt'
              · have hmEq : m = b.height := by omega
                by_cases hp : Block3_7.topHeight h (Block3_7.prevGenerator g) ≥
                  Block3_7.topHeight h (Block3_7.nextGenerator g)
                · have hm : m = Block3_7.topHeight h (Block3_7.prevGenerator g) :=
                    Nat.max_eq_left hp
                  exact False.elim (hprevNe (by rw [← hm, hmEq]))
                · have hm : m = Block3_7.topHeight h (Block3_7.nextGenerator g) :=
                    Nat.max_eq_right (Nat.le_of_not_ge hp)
                  exact False.elim (hnextNe (by rw [← hm, hmEq]))
            have htopg : Block3_7.topHeight h g = b.height := by
              simp [Block3_7.topHeight, hcol]
            have hdep : Block3_7.dependentHeight h g = m := by
              unfold Block3_7.dependentHeight
              rw [htopg]
              change max b.height m = m
              exact Nat.max_eq_right hle
            by_cases hp : Block3_7.topHeight h (Block3_7.prevGenerator g) ≥
                Block3_7.topHeight h (Block3_7.nextGenerator g)
            · have hm : m = Block3_7.topHeight h (Block3_7.prevGenerator g) :=
                Nat.max_eq_left hp
              obtain ⟨w, hw, hwh⟩ := topHeight_bead h
                (Block3_7.prevGenerator g) (by rw [← hm]; omega)
              refine Or.inr ⟨w, Or.inl (by simpa [hprev] using hw), ?_, ?_⟩
              · rw [hwh, ← hm]
                exact hlt
              · simp [n, hdep, hwh, hm]
            · have hm : m = Block3_7.topHeight h (Block3_7.nextGenerator g) :=
                Nat.max_eq_right (Nat.le_of_not_ge hp)
              obtain ⟨w, hw, hwh⟩ := topHeight_bead h
                (Block3_7.nextGenerator g) (by rw [← hm]; omega)
              refine Or.inr ⟨w, Or.inr (by simpa [hnext] using hw), ?_, ?_⟩
              · rw [hwh, ← hm]
                exact hlt
              · simp [n, hdep, hwh, hm]
        rw [hpush]
        change (n.sign = b.sign ∨
          ∃ w, (w ∈ h' (Block3_7.prevGenerator g) ∨
            w ∈ h' (Block3_7.nextGenerator g)) ∧
            b.height < w.height ∧ w.height < n.height) ∧
          Block3_7.IrreducibleColumn h' g (b :: rest)
        exact ⟨hpair, htail⟩
  · have hcol : h' k = h k := by
      simp [h', Block3_7.pushHeap, Block3_7.setHeapColumn, hk]
    cases hsource : h g with
    | nil =>
      have hp : ∀ c ∈ h (Block3_7.prevGenerator k),
          c ∈ h' (Block3_7.prevGenerator k) := by
        intro c hc
        by_cases heq : Block3_7.prevGenerator k = g
        · have hfalse : c ∈ ([] : List Block3_7.HeapBead) := by
            simpa [heq, hsource] using hc
          simp at hfalse
        · simpa [h', Block3_7.pushHeap, Block3_7.setHeapColumn, heq] using hc
      have hn : ∀ c ∈ h (Block3_7.nextGenerator k),
          c ∈ h' (Block3_7.nextGenerator k) := by
        intro c hc
        by_cases heq : Block3_7.nextGenerator k = g
        · have hfalse : c ∈ ([] : List Block3_7.HeapBead) := by
            simpa [heq, hsource] using hc
          simp at hfalse
        · simpa [h', Block3_7.pushHeap, Block3_7.setHeapColumn, heq] using hc
      have hmono := irreducibleColumn_mono h h' k (h k) hp hn (by simpa using hi k)
      simpa [hcol] using hmono
    | cons b rest =>
      let m := max (Block3_7.topHeight h (Block3_7.prevGenerator g))
        (Block3_7.topHeight h (Block3_7.nextGenerator g))
      let cancel := ((b.sign != x.positive) = true) ∧ b.height > m
      by_cases hc : cancel
      · have hpush : h' g = rest := by
          dsimp [h']
          simp only [Block3_7.pushHeap, Block3_7.setHeapColumn, if_true]
          simp only [Block3_7.pushHeapColumn, hsource]
          rw [if_pos (by simpa [cancel, m] using hc)]
        have hp : ∀ c ∈ h (Block3_7.prevGenerator k),
            c ∈ h' (Block3_7.prevGenerator k) ∨ c = b := by
          intro c hcMem
          by_cases heq : Block3_7.prevGenerator k = g
          · have hmem : c ∈ b :: rest := by simpa [heq, hsource] using hcMem
            simp only [List.mem_cons] at hmem
            rcases hmem with heqBead | hrest
            · exact Or.inr heqBead
            · exact Or.inl (by rw [heq, hpush]; exact hrest)
          · exact Or.inl (by simpa [h', Block3_7.pushHeap,
              Block3_7.setHeapColumn, heq] using hcMem)
        have hn : ∀ c ∈ h (Block3_7.nextGenerator k),
            c ∈ h' (Block3_7.nextGenerator k) ∨ c = b := by
          intro c hcMem
          by_cases heq : Block3_7.nextGenerator k = g
          · have hmem : c ∈ b :: rest := by simpa [heq, hsource] using hcMem
            simp only [List.mem_cons] at hmem
            rcases hmem with heqBead | hrest
            · exact Or.inr heqBead
            · exact Or.inl (by rw [heq, hpush]; exact hrest)
          · exact Or.inl (by simpa [h', Block3_7.pushHeap,
              Block3_7.setHeapColumn, heq] using hcMem)
        have hcutOfAdj : (Block3_7.prevGenerator k = g ∨
            Block3_7.nextGenerator k = g) →
            b.height > Block3_7.topHeight h k := by
          intro hAdj
          rcases hAdj with hpEq | hnEq
          · have hk' : k = Block3_7.nextGenerator g := by
              calc
                k = Block3_7.nextGenerator (Block3_7.prevGenerator k) :=
                  (next_prev k).symm
                _ = Block3_7.nextGenerator g := congrArg _ hpEq
            have hbound : Block3_7.topHeight h k ≤ m := by
              rw [hk']
              exact Nat.le_max_right _ _
            exact Nat.lt_of_le_of_lt hbound hc.2
          · have hk' : k = Block3_7.prevGenerator g := by
              calc
                k = Block3_7.prevGenerator (Block3_7.nextGenerator k) :=
                  (prev_next k).symm
                _ = Block3_7.prevGenerator g := congrArg _ hnEq
            have hbound : Block3_7.topHeight h k ≤ m := by
              rw [hk']
              exact Nat.le_max_left _ _
            exact Nat.lt_of_le_of_lt hbound hc.2
        have hxs : ∀ c ∈ h k, c.height ≤ Block3_7.topHeight h k :=
          fun c hc => member_le_top h k hh hc
        by_cases hpEq : Block3_7.prevGenerator k = g
        · have hcut := hcutOfAdj (Or.inl hpEq)
          have hpop := irreducibleColumn_popTransfer h h' k (h k) b hp hn hxs hcut (hi k)
          simpa [hcol] using hpop
        · by_cases hnEq : Block3_7.nextGenerator k = g
          · have hcut := hcutOfAdj (Or.inr hnEq)
            have hpop := irreducibleColumn_popTransfer h h' k (h k) b hp hn hxs hcut (hi k)
            simpa [hcol] using hpop
          · have hpMono : ∀ c ∈ h (Block3_7.prevGenerator k),
                c ∈ h' (Block3_7.prevGenerator k) := by
              intro c hcMem
              simpa [h', Block3_7.pushHeap, Block3_7.setHeapColumn, hpEq] using hcMem
            have hnMono : ∀ c ∈ h (Block3_7.nextGenerator k),
                c ∈ h' (Block3_7.nextGenerator k) := by
              intro c hcMem
              simpa [h', Block3_7.pushHeap, Block3_7.setHeapColumn, hnEq] using hcMem
            have hmono := irreducibleColumn_mono h h' k (h k) hpMono hnMono (hi k)
            simpa [hcol] using hmono
      · let n : Block3_7.HeapBead :=
          { sign := x.positive, height := Block3_7.dependentHeight h g + 1 }
        have hpush : h' g = n :: b :: rest := by
          dsimp [h']
          simp only [Block3_7.pushHeap, Block3_7.setHeapColumn, if_true]
          simp only [Block3_7.pushHeapColumn, hsource]
          rw [if_neg (by simpa [cancel, m] using hc)]
        have hp : ∀ c ∈ h (Block3_7.prevGenerator k),
            c ∈ h' (Block3_7.prevGenerator k) := by
          intro c hcMem
          by_cases heq : Block3_7.prevGenerator k = g
          · have hmemOld : c ∈ b :: rest := by simpa [heq, hsource] using hcMem
            have hmemNew : c ∈ n :: b :: rest := List.mem_cons_of_mem _ hmemOld
            simpa [heq, hpush] using hmemNew
          · simpa [h', Block3_7.pushHeap,
              Block3_7.setHeapColumn, heq] using hcMem
        have hn : ∀ c ∈ h (Block3_7.nextGenerator k),
            c ∈ h' (Block3_7.nextGenerator k) := by
          intro c hcMem
          by_cases heq : Block3_7.nextGenerator k = g
          · have hmemOld : c ∈ b :: rest := by simpa [heq, hsource] using hcMem
            have hmemNew : c ∈ n :: b :: rest := List.mem_cons_of_mem _ hmemOld
            simpa [heq, hpush] using hmemNew
          · simpa [h', Block3_7.pushHeap,
              Block3_7.setHeapColumn, heq] using hcMem
        have hmono := irreducibleColumn_mono h h' k (h k) hp hn (by simpa using hi k)
        simpa [hcol] using hmono



theorem popped_member_lt (h : Heap) (g : Generator)
    (b : Block3_7.HeapBead) (rest : List Block3_7.HeapBead)
    (hh : StackOrdered h) (hcol : h g = b :: rest)
    (hopen : b.height > max
      (Block3_7.topHeight h (Block3_7.prevGenerator g))
      (Block3_7.topHeight h (Block3_7.nextGenerator g)))
    {k : Generator} (hk : k = g ∨ k = Block3_7.prevGenerator g ∨
      k = Block3_7.nextGenerator g) {c : Block3_7.HeapBead}
    (hc : c ∈ Block3_7.setHeapColumn h g rest k) : c.height < b.height := by
  rcases hk with hkg | hkp | hkn
  · have hmem : c ∈ rest := by
      simpa [Block3_7.setHeapColumn, hkg, hcol] using hc
    have hs : StrictDesc (b :: rest) := by simpa [hcol] using (hh g).1
    exact hs.1 c hmem
  · rw [hkp] at hc
    have hne : Block3_7.prevGenerator g ≠ g := prev_ne_self g
    have hmem : c ∈ h (Block3_7.prevGenerator g) := by
      simpa [Block3_7.setHeapColumn, hne] using hc
    have hle := member_le_top h (Block3_7.prevGenerator g) hh hmem
    have htop : Block3_7.topHeight h (Block3_7.prevGenerator g) ≤
        max (Block3_7.topHeight h (Block3_7.prevGenerator g))
          (Block3_7.topHeight h (Block3_7.nextGenerator g)) := Nat.le_max_left _ _
    omega
  · rw [hkn] at hc
    have hne : Block3_7.nextGenerator g ≠ g := next_ne_self g
    have hmem : c ∈ h (Block3_7.nextGenerator g) := by
      simpa [Block3_7.setHeapColumn, hne] using hc
    have hle := member_le_top h (Block3_7.nextGenerator g) hh hmem
    have htop : Block3_7.topHeight h (Block3_7.nextGenerator g) ≤
        max (Block3_7.topHeight h (Block3_7.prevGenerator g))
          (Block3_7.topHeight h (Block3_7.nextGenerator g)) := Nat.le_max_right _ _
    omega

theorem old_mem_after_insert (h : Heap) (g j : Generator)
    (new : Block3_7.HeapBead) {b : Block3_7.HeapBead}
    (hb : b ∈ h j) : b ∈ Block3_7.setHeapColumn h g (new :: h g) j := by
  by_cases hj : j = g
  · subst j
    simp only [Block3_7.setHeapColumn, if_pos rfl]
    exact List.mem_cons_of_mem _ hb
  · simpa [Block3_7.setHeapColumn, hj] using hb

theorem grounded_insertHead (h : Heap) (g : Generator)
    (new : Block3_7.HeapBead) (hg : GroundedHeap h)
    (hn : new.height = Block3_7.dependentHeight h g + 1) :
    GroundedHeap (Block3_7.setHeapColumn h g (new :: h g)) := by
  intro k c hc
  by_cases hkg : k = g
  · subst k
    have hc' : c = new ∨ c ∈ h g := by
      simpa [Block3_7.setHeapColumn] using hc
    rcases hc' with hnew | hc'
    · subst c
      by_cases hground : new.height = 1
      · exact Or.inl hground
      · right
        have hd : 0 < Block3_7.dependentHeight h g := by rw [hn] at hground; omega
        obtain ⟨j, hj, b, hb, hbh⟩ := depHeight_support h g hd
        refine ⟨b, ?_, ?_⟩
        · rcases hj with hj | hj | hj
          · subst j
            exact Or.inl (old_mem_after_insert h g g new hb)
          · subst j
            exact Or.inr (Or.inl (old_mem_after_insert h g
              (Block3_7.prevGenerator g) new hb))
          · subst j
            exact Or.inr (Or.inr (old_mem_after_insert h g
              (Block3_7.nextGenerator g) new hb))
        · rw [hbh, hn]
    · rcases hg g c hc' with hbase | ⟨b, hsupport, hheight⟩
      · exact Or.inl hbase
      · right
        refine ⟨b, ?_, hheight⟩
        rcases hsupport with hs | hp | hnbr
        · exact Or.inl (old_mem_after_insert h g g new hs)
        · exact Or.inr (Or.inl (old_mem_after_insert h g
            (Block3_7.prevGenerator g) new hp))
        · exact Or.inr (Or.inr (old_mem_after_insert h g
            (Block3_7.nextGenerator g) new hnbr))
  · have hc' : c ∈ h k := by simpa [Block3_7.setHeapColumn, hkg] using hc
    rcases hg k c hc' with hbase | ⟨b, hsupport, hheight⟩
    · exact Or.inl hbase
    · right
      refine ⟨b, ?_, hheight⟩
      rcases hsupport with hs | hp | hnbr
      · exact Or.inl (old_mem_after_insert h g k new hs)
      · exact Or.inr (Or.inl (old_mem_after_insert h g
          (Block3_7.prevGenerator k) new hp))
      · exact Or.inr (Or.inr (old_mem_after_insert h g
          (Block3_7.nextGenerator k) new hnbr))

theorem prev_eq_imp_next {k g : Generator}
    (h : Block3_7.prevGenerator k = g) : k = Block3_7.nextGenerator g := by
  calc
    k = Block3_7.nextGenerator (Block3_7.prevGenerator k) := (next_prev k).symm
    _ = Block3_7.nextGenerator g := congrArg Block3_7.nextGenerator h

theorem next_eq_imp_prev {k g : Generator}
    (h : Block3_7.nextGenerator k = g) : k = Block3_7.prevGenerator g := by
  calc
    k = Block3_7.prevGenerator (Block3_7.nextGenerator k) := (prev_next k).symm
    _ = Block3_7.prevGenerator g := congrArg Block3_7.prevGenerator h

theorem pop_support_mem (h : Heap) (g : Generator)
    (b : Block3_7.HeapBead) (rest : List Block3_7.HeapBead)
    (hh : StackOrdered h) (hcol : h g = b :: rest)
    (hopen : b.height > max
      (Block3_7.topHeight h (Block3_7.prevGenerator g))
      (Block3_7.topHeight h (Block3_7.nextGenerator g)))
    {k : Generator} {c s : Block3_7.HeapBead}
    (hc : c ∈ Block3_7.setHeapColumn h g rest k)
    (hheight : s.height + 1 = c.height)
    (hs : s ∈ h k ∨ s ∈ h (Block3_7.prevGenerator k) ∨
      s ∈ h (Block3_7.nextGenerator k)) :
    s ∈ Block3_7.setHeapColumn h g rest k ∨
      s ∈ Block3_7.setHeapColumn h g rest (Block3_7.prevGenerator k) ∨
      s ∈ Block3_7.setHeapColumn h g rest (Block3_7.nextGenerator k) := by
  by_cases hkg : k = g
  · subst k
    rcases hs with hs | hp | hn
    · have htail : s ∈ rest := by
        have hs' : s ∈ b :: rest := by simpa [hcol] using hs
        simp only [List.mem_cons] at hs'
        rcases hs' with hsb | htail
        · subst s
          have hlt := popped_member_lt h g b rest hh hcol hopen
            (Or.inl rfl) hc
          omega
        · exact htail
      exact Or.inl (by simpa [Block3_7.setHeapColumn, hcol] using htail)
    · exact Or.inr (Or.inl (by simpa [Block3_7.setHeapColumn, prev_ne_self g] using hp))
    · exact Or.inr (Or.inr (by simpa [Block3_7.setHeapColumn, next_ne_self g] using hn))
  · rcases hs with hs | hp | hn
    · exact Or.inl (by simpa [Block3_7.setHeapColumn, hkg] using hs)
    · by_cases hprev : Block3_7.prevGenerator k = g
      · have hk : k = Block3_7.nextGenerator g := prev_eq_imp_next hprev
        have htail : s ∈ rest := by
          have hs' : s ∈ b :: rest := by simpa [hprev, hcol] using hp
          simp only [List.mem_cons] at hs'
          rcases hs' with hsb | htail
          · subst s
            have hlt := popped_member_lt h g b rest hh hcol hopen
              (Or.inr (Or.inr hk)) hc
            omega
          · exact htail
        exact Or.inr (Or.inl (by simpa [Block3_7.setHeapColumn, hprev, hcol] using htail))
      · exact Or.inr (Or.inl (by simpa [Block3_7.setHeapColumn, hprev] using hp))
    · by_cases hnext : Block3_7.nextGenerator k = g
      · have hk : k = Block3_7.prevGenerator g := next_eq_imp_prev hnext
        have htail : s ∈ rest := by
          have hs' : s ∈ b :: rest := by simpa [hnext, hcol] using hn
          simp only [List.mem_cons] at hs'
          rcases hs' with hsb | htail
          · subst s
            have hlt := popped_member_lt h g b rest hh hcol hopen
              (Or.inr (Or.inl hk)) hc
            omega
          · exact htail
        exact Or.inr (Or.inr (by simpa [Block3_7.setHeapColumn, hnext, hcol] using htail))
      · exact Or.inr (Or.inr (by simpa [Block3_7.setHeapColumn, hnext] using hn))

theorem grounded_popHead (h : Heap) (g : Generator)
    (b : Block3_7.HeapBead) (rest : List Block3_7.HeapBead)
    (hh : StackOrdered h) (hg : GroundedHeap h)
    (hcol : h g = b :: rest)
    (hopen : b.height > max
      (Block3_7.topHeight h (Block3_7.prevGenerator g))
      (Block3_7.topHeight h (Block3_7.nextGenerator g))) :
    GroundedHeap (Block3_7.setHeapColumn h g rest) := by
  intro k c hc
  have hcOld : c ∈ h k := by
    by_cases hkg : k = g
    · subst k
      have htail : c ∈ rest := by
        simpa [Block3_7.setHeapColumn, hcol] using hc
      simpa [hcol] using List.mem_cons_of_mem b htail
    · simpa [Block3_7.setHeapColumn, hkg] using hc
  rcases hg k c hcOld with hbase | ⟨s, hs, hheight⟩
  · exact Or.inl hbase
  · exact Or.inr ⟨s, pop_support_mem h g b rest hh hcol hopen hc hheight hs, hheight⟩

theorem grounded_push (h : Heap) (x : SignedGenerator)
    (hh : StackOrdered h) (hg : GroundedHeap h) :
    GroundedHeap (Block3_7.pushHeap h x) := by
  let g := x.generator
  cases hcol : h g with
  | nil =>
    let new : Block3_7.HeapBead :=
      { sign := x.positive, height := Block3_7.dependentHeight h g + 1 }
    have hpile : Block3_7.pushHeap h x =
        Block3_7.setHeapColumn h g [new] := by
      funext j
      by_cases hj : j = g
      · subst j
        simp [Block3_7.pushHeap, Block3_7.setHeapColumn,
          Block3_7.pushHeapColumn, hcol, new]
      · simp [Block3_7.pushHeap, Block3_7.setHeapColumn, hj]
    rw [hpile]
    have hn : new.height = Block3_7.dependentHeight h g + 1 := rfl
    simpa [hcol] using grounded_insertHead h g new hg hn
  | cons b rest =>
    let m := max (Block3_7.topHeight h (Block3_7.prevGenerator g))
      (Block3_7.topHeight h (Block3_7.nextGenerator g))
    let cond : Prop := ((b.sign != x.positive) = true) ∧ b.height > m
    by_cases hc : cond
    · have hpile : Block3_7.pushHeap h x =
          Block3_7.setHeapColumn h g rest := by
        funext j
        by_cases hj : j = g
        · subst j
          simp only [Block3_7.pushHeap, Block3_7.setHeapColumn, if_true]
          simp only [Block3_7.pushHeapColumn, hcol]
          rw [if_pos (by simpa [cond, m] using hc)]
        · simp [Block3_7.pushHeap, Block3_7.setHeapColumn, hj]
      rw [hpile]
      have hc' : ((b.sign != x.positive) = true) ∧ b.height > m := by
        simpa [cond, m] using hc
      exact grounded_popHead h g b rest hh hg hcol hc'.2
    · let new : Block3_7.HeapBead :=
        { sign := x.positive, height := Block3_7.dependentHeight h g + 1 }
      have hpile : Block3_7.pushHeap h x =
          Block3_7.setHeapColumn h g (new :: h g) := by
        funext j
        by_cases hj : j = g
        · subst j
          simp only [Block3_7.pushHeap, Block3_7.setHeapColumn, if_true]
          simp only [Block3_7.pushHeapColumn, hcol]
          rw [if_neg (by simpa [cond, m] using hc)]
        · simp [Block3_7.pushHeap, Block3_7.setHeapColumn, hj]
      rw [hpile]
      apply grounded_insertHead h g new hg
      simp [new]

theorem pop_tight (h : Heap) (g : Generator)
    (b : Block3_7.HeapBead) (rest : List Block3_7.HeapBead)
    (hh : StackOrdered h) (hg : GroundedHeap h)
    (hcol : h g = b :: rest)
    (hopen : b.height > max
      (Block3_7.topHeight h (Block3_7.prevGenerator g))
      (Block3_7.topHeight h (Block3_7.nextGenerator g))) :
    Block3_7.dependentHeight (Block3_7.setHeapColumn h g rest) g + 1 = b.height := by
  have hstrict : StrictDesc (b :: rest) := by simpa [hcol] using (hh g).1
  have hpositive : PositiveHeights (b :: rest) := by simpa [hcol] using (hh g).2
  have hground := hg g b (by simpa [hcol])
  by_cases hb1 : b.height = 1
  · have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons c cs =>
        have hlt : c.height < b.height := hstrict.1 c (by simp)
        have hpos : 0 < c.height := hpositive c (by simp)
        omega
    have hp : Block3_7.topHeight h (Block3_7.prevGenerator g) = 0 := by
      have := Nat.le_of_lt_succ (by simpa [hb1] using hopen)
      have hp' : Block3_7.topHeight h (Block3_7.prevGenerator g) ≤
          max (Block3_7.topHeight h (Block3_7.prevGenerator g))
            (Block3_7.topHeight h (Block3_7.nextGenerator g)) := Nat.le_max_left _ _
      omega
    have hn : Block3_7.topHeight h (Block3_7.nextGenerator g) = 0 := by
      have := Nat.le_of_lt_succ (by simpa [hb1] using hopen)
      have hn' : Block3_7.topHeight h (Block3_7.nextGenerator g) ≤
          max (Block3_7.topHeight h (Block3_7.prevGenerator g))
            (Block3_7.topHeight h (Block3_7.nextGenerator g)) := Nat.le_max_right _ _
      omega
    have hd : Block3_7.dependentHeight (Block3_7.setHeapColumn h g rest) g = 0 := by
      subst rest
      unfold Block3_7.dependentHeight
      have hg0 : Block3_7.topHeight (Block3_7.setHeapColumn h g []) g = 0 := by
        simp [Block3_7.topHeight, Block3_7.setHeapColumn]
      have hp' : Block3_7.topHeight (Block3_7.setHeapColumn h g [])
          (Block3_7.prevGenerator g) = 0 := by
        simpa [Block3_7.topHeight, Block3_7.setHeapColumn, prev_ne_self] using hp
      have hn' : Block3_7.topHeight (Block3_7.setHeapColumn h g [])
          (Block3_7.nextGenerator g) = 0 := by
        simpa [Block3_7.topHeight, Block3_7.setHeapColumn, next_ne_self] using hn
      change max
        (Block3_7.topHeight (Block3_7.setHeapColumn h g []) g)
        (max (Block3_7.topHeight (Block3_7.setHeapColumn h g [])
            (Block3_7.prevGenerator g))
          (Block3_7.topHeight (Block3_7.setHeapColumn h g [])
            (Block3_7.nextGenerator g))) = 0
      rw [hg0, hp', hn']
      rfl
    omega
  · rcases hground with hneq | ⟨s, hsupport, hheight⟩
    · omega
    · have htopRest_lt :
          Block3_7.topHeight (Block3_7.setHeapColumn h g rest) g < b.height := by
        cases rest with
        | nil =>
          have hpos : 0 < b.height := hpositive b (by simp)
          simp [Block3_7.topHeight, Block3_7.setHeapColumn]
          exact hpos
        | cons r rs =>
          have hlt : r.height < b.height := hstrict.1 r (by simp)
          simpa [Block3_7.topHeight, Block3_7.setHeapColumn] using hlt
      have hprev_lt : Block3_7.topHeight h (Block3_7.prevGenerator g) < b.height := by
        have hle := Nat.le_max_left
          (Block3_7.topHeight h (Block3_7.prevGenerator g))
          (Block3_7.topHeight h (Block3_7.nextGenerator g))
        omega
      have hnext_lt : Block3_7.topHeight h (Block3_7.nextGenerator g) < b.height := by
        have hle := Nat.le_max_right
          (Block3_7.topHeight h (Block3_7.prevGenerator g))
          (Block3_7.topHeight h (Block3_7.nextGenerator g))
        omega
      have hsupp_le : s.height ≤
          max (Block3_7.topHeight (Block3_7.setHeapColumn h g rest) g)
            (max (Block3_7.topHeight h (Block3_7.prevGenerator g))
              (Block3_7.topHeight h (Block3_7.nextGenerator g))) := by
        rcases hsupport with hs | hp | hn
        · have hs' : s ∈ rest := by
            have hs0 : s ∈ b :: rest := by simpa [hcol] using hs
            simp only [List.mem_cons] at hs0
            rcases hs0 with hsb | hsrest
            · subst s
              omega
            · exact hsrest
          cases rest with
          | nil => simp at hs'
          | cons r rs =>
            have hstrictRest : StrictDesc (r :: rs) := strictDesc_tail hstrict
            have hle := strictDesc_mem_le_head hstrictRest hs'
            have htop : r.height ≤ max r.height
                (max (Block3_7.topHeight h (Block3_7.prevGenerator g))
                  (Block3_7.topHeight h (Block3_7.nextGenerator g))) :=
              Nat.le_max_left _ _
            simpa [Block3_7.topHeight, Block3_7.setHeapColumn] using
              Nat.le_trans hle htop
        · have hle := member_le_top h (Block3_7.prevGenerator g) hh hp
          exact Nat.le_trans hle (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        · have hle := member_le_top h (Block3_7.nextGenerator g) hh hn
          exact Nat.le_trans hle (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      have hmax_lt :
          max (Block3_7.topHeight (Block3_7.setHeapColumn h g rest) g)
            (max (Block3_7.topHeight h (Block3_7.prevGenerator g))
              (Block3_7.topHeight h (Block3_7.nextGenerator g))) < b.height := by
        apply Nat.max_lt.mpr
        constructor
        · exact htopRest_lt
        · exact Nat.max_lt.mpr ⟨hprev_lt, hnext_lt⟩
      have hmax_ge : s.height ≤
          max (Block3_7.topHeight (Block3_7.setHeapColumn h g rest) g)
            (max (Block3_7.topHeight h (Block3_7.prevGenerator g))
              (Block3_7.topHeight h (Block3_7.nextGenerator g))) :=
        hsupp_le
      have hdep : Block3_7.dependentHeight
          (Block3_7.setHeapColumn h g rest) g =
          max (Block3_7.topHeight (Block3_7.setHeapColumn h g rest) g)
            (max (Block3_7.topHeight h (Block3_7.prevGenerator g))
              (Block3_7.topHeight h (Block3_7.nextGenerator g))) := by
        have hp' : Block3_7.topHeight (Block3_7.setHeapColumn h g rest)
            (Block3_7.prevGenerator g) =
            Block3_7.topHeight h (Block3_7.prevGenerator g) := by
          simp [Block3_7.topHeight, Block3_7.setHeapColumn, prev_ne_self]
        have hn' : Block3_7.topHeight (Block3_7.setHeapColumn h g rest)
            (Block3_7.nextGenerator g) =
            Block3_7.topHeight h (Block3_7.nextGenerator g) := by
          simp [Block3_7.topHeight, Block3_7.setHeapColumn, next_ne_self]
        simp [Block3_7.dependentHeight, hp', hn']
      omega

theorem grounded_empty : GroundedHeap emptyHeap := by
  intro g b hb
  simp [emptyHeap, Block3_7.emptyHeap] at hb

theorem grounded_foldl (h : Heap) (word : List SignedGenerator)
    (hh : StackOrdered h) (hg : GroundedHeap h) :
    GroundedHeap (word.foldl Block3_7.pushHeap h) := by
  induction word generalizing h with
  | nil => exact hg
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (Block3_7.pushHeap h a)
      (stackOrdered_push h a hh) (grounded_push h a hh hg)

theorem foldHeap_grounded (word : List SignedGenerator) :
    GroundedHeap (foldHeap word) := by
  simpa [foldHeap, Block3_7.foldHeap] using
    grounded_foldl emptyHeap word stackOrdered_empty grounded_empty

theorem dependentHeightDisjoint_foldl (h : Heap)
    (word : List SignedGenerator) (hd : DependentHeightDisjoint h)
    (hh : StackOrdered h) :
    DependentHeightDisjoint (word.foldl Block3_7.pushHeap h) := by
  induction word generalizing h with
  | nil => exact hd
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (Block3_7.pushHeap h a)
      (dependentHeightDisjoint_push h a hd hh)
      (stackOrdered_push h a hh)

theorem foldHeap_dependentHeightDisjoint (word : List SignedGenerator) :
    DependentHeightDisjoint (foldHeap word) := by
  simpa [foldHeap, Block3_7.foldHeap] using
    dependentHeightDisjoint_foldl emptyHeap word
      dependentHeightDisjoint_empty stackOrdered_empty

theorem irreducible_empty : IrreducibleHeap emptyHeap := by
  intro g
  simp [Block3_7.IrreducibleColumn, emptyHeap, Block3_7.emptyHeap]

theorem irreducible_foldl (h : Heap) (word : List SignedGenerator)
    (hd : DependentHeightDisjoint h) (hh : StackOrdered h)
    (hi : IrreducibleHeap h) :
    IrreducibleHeap (word.foldl Block3_7.pushHeap h) := by
  induction word generalizing h with
  | nil => exact hi
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (Block3_7.pushHeap h a)
      (dependentHeightDisjoint_push h a hd hh)
      (stackOrdered_push h a hh)
      (irreducible_push h a hd hh hi)

theorem irreducible_foldHeap (word : List SignedGenerator) :
    IrreducibleHeap (foldHeap word) := by
  simpa [foldHeap, Block3_7.foldHeap] using
    irreducible_foldl emptyHeap word dependentHeightDisjoint_empty
      stackOrdered_empty irreducible_empty

theorem foldHeap_append (left right : List SignedGenerator) :
    foldHeap (left ++ right) = List.foldl Block3_7.pushHeap (foldHeap left) right := by
  simp [foldHeap, Block3_7.foldHeap, List.foldl_append]

theorem dependentHeight_pop_successor (h : Heap) (g : Generator)
    (b : Block3_7.HeapBead) (rest : List Block3_7.HeapBead)
    (hh : StackOrdered h) (hg : GroundedHeap h)
    (hcol : h g = b :: rest)
    (hopen : b.height > max
      (Block3_7.topHeight h (Block3_7.prevGenerator g))
      (Block3_7.topHeight h (Block3_7.nextGenerator g))) :
    Block3_7.dependentHeight (Block3_7.setHeapColumn h g rest) g + 1 = b.height := by
  have hstrict : StrictDesc (b :: rest) := by simpa [hcol] using (hh g).1
  have hpositive : 0 < b.height := (hh g).2 b (by simp [hcol])
  have htopRestLt : Block3_7.topHeight
      (Block3_7.setHeapColumn h g rest) g < b.height := by
    cases rest with
    | nil => simp [Block3_7.topHeight, Block3_7.setHeapColumn]; omega
    | cons c tail =>
      have hc : c.height < b.height := hstrict.1 c (by simp)
      simpa [Block3_7.topHeight, Block3_7.setHeapColumn] using hc
  have hprevLt : Block3_7.topHeight h (Block3_7.prevGenerator g) < b.height := by
    have := Nat.le_max_left
      (Block3_7.topHeight h (Block3_7.prevGenerator g))
      (Block3_7.topHeight h (Block3_7.nextGenerator g))
    omega
  have hnextLt : Block3_7.topHeight h (Block3_7.nextGenerator g) < b.height := by
    have := Nat.le_max_right
      (Block3_7.topHeight h (Block3_7.prevGenerator g))
      (Block3_7.topHeight h (Block3_7.nextGenerator g))
    omega
  have hprevEq : Block3_7.topHeight
      (Block3_7.setHeapColumn h g rest) (Block3_7.prevGenerator g) =
      Block3_7.topHeight h (Block3_7.prevGenerator g) := by
    simp [Block3_7.topHeight, Block3_7.setHeapColumn, prev_ne_self]
  have hnextEq : Block3_7.topHeight
      (Block3_7.setHeapColumn h g rest) (Block3_7.nextGenerator g) =
      Block3_7.topHeight h (Block3_7.nextGenerator g) := by
    simp [Block3_7.topHeight, Block3_7.setHeapColumn, next_ne_self]
  rcases hg g b (by simpa [hcol]) with hbase | ⟨s, hs, hsucc⟩
  · have hb1 : b.height = 1 := by omega
    have hrest0 : Block3_7.topHeight
        (Block3_7.setHeapColumn h g rest) g = 0 := by omega
    have hprev0 : Block3_7.topHeight h (Block3_7.prevGenerator g) = 0 := by omega
    have hnext0 : Block3_7.topHeight h (Block3_7.nextGenerator g) = 0 := by omega
    simp [Block3_7.dependentHeight, hprevEq, hnextEq, hrest0, hprev0, hnext0, hb1]
  · have hs' : s ∈ rest ∨ s ∈ h (Block3_7.prevGenerator g) ∨
        s ∈ h (Block3_7.nextGenerator g) := by
      rcases hs with hs | hs | hs
      · have hscol : s ∈ b :: rest := by simpa [hcol] using hs
        simp only [List.mem_cons] at hscol
        rcases hscol with hsb | hsrest
        · subst s
          omega
        · exact Or.inl hsrest
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr hs)
    have hdepGe : s.height ≤ Block3_7.dependentHeight
        (Block3_7.setHeapColumn h g rest) g := by
      unfold Block3_7.dependentHeight
      rw [hprevEq, hnextEq]
      rcases hs' with hsrest | hsprev | hsnext
      · cases rest with
        | nil => simp at hsrest
        | cons c tail =>
          have hle := strictDesc_mem_le_head (strictDesc_tail hstrict) hsrest
          simpa [Block3_7.topHeight, Block3_7.setHeapColumn] using
            Nat.le_trans hle (Nat.le_max_left _ _)
      · exact Nat.le_trans (member_le_top h _ hh hsprev)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (member_le_top h _ hh hsnext)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hrestUpper : Block3_7.topHeight
        (Block3_7.setHeapColumn h g rest) g ≤ s.height := by omega
    have hprevUpper : Block3_7.topHeight h (Block3_7.prevGenerator g) ≤ s.height := by omega
    have hnextUpper : Block3_7.topHeight h (Block3_7.nextGenerator g) ≤ s.height := by omega
    have hdepLe : Block3_7.dependentHeight
        (Block3_7.setHeapColumn h g rest) g ≤ s.height := by
      unfold Block3_7.dependentHeight
      rw [hprevEq, hnextEq]
      omega
    omega

theorem pile_append_inv_pair (h : Heap) (a : SignedGenerator)
    (hh : StackOrdered h) (hg : GroundedHeap h)
    (hd : DependentHeightDisjoint h) (hi : IrreducibleHeap h) :
    Block3_7.pushHeap (Block3_7.pushHeap h a) (inverse a) = h := by
  cases a with
  | mk g positive =>
    cases hcol : h g with
    | nil =>
      funext j
      by_cases hj : j = g
      · subst j
        simp [Block3_7.pushHeap, Block3_7.setHeapColumn,
          Block3_7.pushHeapColumn, Block3_7.dependentHeight,
          Block3_7.topHeight, inverse, hcol, prev_ne_self, next_ne_self]
      · simp [Block3_7.pushHeap, Block3_7.setHeapColumn, inverse, hj]
    | cons b rest =>
      let m := max (Block3_7.topHeight h (Block3_7.prevGenerator g))
        (Block3_7.topHeight h (Block3_7.nextGenerator g))
      let cancel := ((b.sign != positive) = true) ∧ b.height > m
      by_cases hc : cancel
      · have hbInv : b.sign = !positive := by
          cases b with
          | mk sign height =>
            cases sign <;> cases positive <;> simp_all [cancel]
        have hpopCol : Block3_7.pushHeap h ⟨g, positive⟩ g = rest := by
          simp only [Block3_7.pushHeap, Block3_7.setHeapColumn, if_true]
          simp only [Block3_7.pushHeapColumn, hcol]
          rw [if_pos (by simpa [cancel, m] using hc)]
        have hpopHeap : Block3_7.pushHeap h ⟨g, positive⟩ =
            Block3_7.setHeapColumn h g rest := by
          funext j
          by_cases hj : j = g
          · subst j
            simpa [Block3_7.setHeapColumn] using hpopCol
          · simp [Block3_7.pushHeap, Block3_7.setHeapColumn, hj]
        have hheight := dependentHeight_pop_successor h g b rest hh hg hcol hc.2
        have hnoCancel : rest = [] ∨ ∀ c tail, rest = c :: tail →
            ¬ (((c.sign != !positive) = true) ∧ c.height > m) := by
          cases rest with
          | nil => exact Or.inl rfl
          | cons c tail =>
            right
            intro d ds hrest
            cases hrest
            intro hcond
            have hpair := hi g
            simp only [Block3_7.IrreducibleColumn, hcol] at hpair
            rcases hpair.1 with hsame | ⟨w, hw, hlow, hhigh⟩
            · have hcsign : c.sign = !positive := by
                calc c.sign = b.sign := hsame.symm
                  _ = !positive := hbInv
              simp [hcsign] at hcond
            · have hwle : w.height ≤ m := by
                rcases hw with hpw | hnw
                · exact Nat.le_trans (member_le_top h _ hh hpw) (Nat.le_max_left _ _)
                · exact Nat.le_trans (member_le_top h _ hh hnw) (Nat.le_max_right _ _)
              exact (Nat.lt_asymm hcond.2 (Nat.lt_of_lt_of_le hlow hwle)).elim
        rw [hpopHeap]
        funext j
        by_cases hj : j = g
        · subst j
          cases rest with
          | nil =>
            let rb : Block3_7.HeapBead :=
              { sign := !positive, height := Block3_7.dependentHeight
                  (Block3_7.setHeapColumn h g []) g + 1 }
            have hrec : rb = b := by
              cases b with
              | mk sign height =>
                simp only [rb, Block3_7.HeapBead.mk.injEq]
                exact ⟨hbInv.symm, hheight⟩
            have hcCol : Block3_7.pushHeapColumn
                (Block3_7.setHeapColumn h g []) (inverse ⟨g, positive⟩) = [b] := by
              simp [Block3_7.pushHeapColumn, Block3_7.setHeapColumn,
                inverse, prev_ne_self, next_ne_self, rb]
              simpa [rb] using hrec
            simpa [Block3_7.pushHeap, Block3_7.setHeapColumn, inverse, hcol] using hcCol
          | cons c tail =>
            have hno' : ¬ (((c.sign != !positive) = true) ∧ c.height > m) := by
              exact hnoCancel.elim (by simp) (fun h => h c tail rfl)
            have hprev : Block3_7.topHeight
                (Block3_7.setHeapColumn h g (c :: tail)) (Block3_7.prevGenerator g) =
                Block3_7.topHeight h (Block3_7.prevGenerator g) := by
              simp [Block3_7.topHeight, Block3_7.setHeapColumn, prev_ne_self]
            have hnext : Block3_7.topHeight
                (Block3_7.setHeapColumn h g (c :: tail)) (Block3_7.nextGenerator g) =
                Block3_7.topHeight h (Block3_7.nextGenerator g) := by
              simp [Block3_7.topHeight, Block3_7.setHeapColumn, next_ne_self]
            have hnoCond : ¬ (((c.sign != !positive) = true) ∧ c.height >
                max (Block3_7.topHeight
                  (Block3_7.setHeapColumn h g (c :: tail)) (Block3_7.prevGenerator g))
                  (Block3_7.topHeight
                  (Block3_7.setHeapColumn h g (c :: tail)) (Block3_7.nextGenerator g))) := by
              intro hc'
              apply hno'
              exact ⟨by simpa [hprev, hnext, m] using hc'.1,
                by simpa [hprev, hnext, m] using hc'.2⟩
            have hcCol : Block3_7.pushHeapColumn
                (Block3_7.setHeapColumn h g (c :: tail)) (inverse ⟨g, positive⟩) = b :: c :: tail := by
              simp only [Block3_7.pushHeapColumn, inverse,
                Block3_7.setHeapColumn, if_pos rfl]
              rw [if_neg hnoCond]
              let rb : Block3_7.HeapBead :=
                { sign := !positive, height := Block3_7.dependentHeight
                    (Block3_7.setHeapColumn h g (c :: tail)) g + 1 }
              have hrec : rb = b := by
                cases b with
                | mk sign height =>
                  simp only [rb, Block3_7.HeapBead.mk.injEq]
                  exact ⟨hbInv.symm, hheight⟩
              change rb :: c :: tail = b :: c :: tail
              exact congrArg (fun z => z :: c :: tail) hrec
            simpa [Block3_7.pushHeap, Block3_7.setHeapColumn, inverse, hcol] using hcCol
        · simp [Block3_7.pushHeap, Block3_7.setHeapColumn, inverse, hj]
      · let n : Block3_7.HeapBead :=
          { sign := positive, height := Block3_7.dependentHeight h g + 1 }
        have hfirstCol : Block3_7.pushHeapColumn h ⟨g, positive⟩ = n :: b :: rest := by
          simp only [Block3_7.pushHeapColumn, hcol]
          rw [if_neg (by simpa [cancel, m] using hc)]
        have hfirstHeap : Block3_7.pushHeap h ⟨g, positive⟩ =
            Block3_7.setHeapColumn h g (n :: b :: rest) := by
          simp [Block3_7.pushHeap, Block3_7.setHeapColumn, hfirstCol]
        have hnCancel : n.height > max
            (Block3_7.topHeight (Block3_7.setHeapColumn h g (n :: b :: rest))
              (Block3_7.prevGenerator g))
            (Block3_7.topHeight (Block3_7.setHeapColumn h g (n :: b :: rest))
              (Block3_7.nextGenerator g)) := by
          have hp : Block3_7.topHeight
              (Block3_7.setHeapColumn h g (n :: b :: rest))
              (Block3_7.prevGenerator g) = Block3_7.topHeight h (Block3_7.prevGenerator g) := by
            simp [Block3_7.topHeight, Block3_7.setHeapColumn, prev_ne_self]
          have hn : Block3_7.topHeight
              (Block3_7.setHeapColumn h g (n :: b :: rest))
              (Block3_7.nextGenerator g) = Block3_7.topHeight h (Block3_7.nextGenerator g) := by
            simp [Block3_7.topHeight, Block3_7.setHeapColumn, next_ne_self]
          dsimp [n]
          rw [hp, hn]
          unfold Block3_7.dependentHeight
          omega
        have hsecondCol : Block3_7.pushHeapColumn
            (Block3_7.setHeapColumn h g (n :: b :: rest)) (inverse ⟨g, positive⟩) = b :: rest := by
          simp only [Block3_7.pushHeapColumn, inverse,
            Block3_7.setHeapColumn, if_pos rfl]
          rw [if_pos ⟨by cases positive <;> decide, hnCancel⟩]
        rw [hfirstHeap]
        funext j
        by_cases hj : j = g
        · subst j
          simpa [Block3_7.pushHeap, Block3_7.setHeapColumn,
            inverse, hcol] using hsecondCol
        · simp [Block3_7.pushHeap, Block3_7.setHeapColumn, inverse, hj]
/-- Stack order and grounding alone do not characterize a reachable piling:
an unsupported sign alternation can be popped twice. The cancellation proof
therefore has to use the stronger reachability/irreducibility invariant. -/
def cancellationInvariantGap : Heap :=
  Block3_7.setHeapColumn emptyHeap 0
    [{ sign := false, height := 2 }, { sign := true, height := 1 }]

theorem cancellationInvariantGap_witness :
    StackOrdered cancellationInvariantGap ∧
      GroundedHeap cancellationInvariantGap ∧
      Block3_7.pushHeap (Block3_7.pushHeap cancellationInvariantGap
        ⟨0, true⟩) ⟨0, false⟩ 0 ≠ cancellationInvariantGap 0 := by
  refine ⟨?_, ?_, by decide⟩
  · intro g
    by_cases hg : g = 0
    · subst g
      simp [StackOrdered, StrictDesc, PositiveHeights,
        cancellationInvariantGap, Block3_7.setHeapColumn, emptyHeap,
        Block3_7.emptyHeap]
    · simp [StackOrdered, StrictDesc, PositiveHeights,
        cancellationInvariantGap, Block3_7.setHeapColumn, emptyHeap,
        Block3_7.emptyHeap, hg]
  · intro g b hb
    by_cases hg : g = 0
    · subst g
      simp [cancellationInvariantGap, Block3_7.setHeapColumn,
        emptyHeap, Block3_7.emptyHeap] at hb ⊢
      rcases hb with hb | hb
      · subst b
        right
        refine ⟨{ sign := true, height := 1 }, ?_, by decide⟩
        exact Or.inl (by simp [cancellationInvariantGap, Block3_7.setHeapColumn,
          emptyHeap, Block3_7.emptyHeap])
      · subst b
        left
        rfl
    · simp [cancellationInvariantGap, Block3_7.setHeapColumn,
        emptyHeap, Block3_7.emptyHeap, hg] at hb

/-- The Block-3.7 height-tie regression is irreducible before the push, but a
push can create an opposite-sign adjacent pair without a strictly intermediate
blocker. Reachability/height separation is therefore needed in the induction. -/
theorem irreducible_push_height_tie_regression :
    IrreducibleHeap Block3_7.heightTieCounterexampleHeap ∧
      ¬ IrreducibleHeap
        (Block3_7.pushHeap Block3_7.heightTieCounterexampleHeap ⟨0, false⟩) := by
  constructor
  · exact Block3_7.heightTieCounterexample_structInvariant.2.1
  · intro hirr
    have hcol := hirr 0
    simp [Block3_7.IrreducibleHeap, Block3_7.IrreducibleColumn,
      Block3_7.pushHeap, Block3_7.pushHeapColumn,
      Block3_7.dependentHeight, Block3_7.topHeight,
      Block3_7.setHeapColumn, Block3_7.heightTieCounterexampleHeap,
      Block3_7.emptyHeap, Block3_7.prevGenerator, Block3_7.nextGenerator] at hcol

theorem foldHeap_commutation (pre suffix : List SignedGenerator)
    (a b : SignedGenerator) (h : signedIndependent a b) :
    foldHeap (pre ++ [a, b] ++ suffix) =
      foldHeap (pre ++ [b, a] ++ suffix) := by
  simp only [foldHeap_append, List.foldl_cons, List.foldl_nil]
  rw [Block3_7.pushHeap_commute (foldHeap pre) a b h]

abbrev RaagWordEq := WordEquivalent

theorem foldHeap_append_inv_pair (pre suffix : List SignedGenerator)
    (a : SignedGenerator) :
    foldHeap (pre ++ [a, inverse a] ++ suffix) = foldHeap (pre ++ suffix) := by
  have hpair : foldHeap (pre ++ [a, inverse a]) = foldHeap pre := by
    rw [foldHeap_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact pile_append_inv_pair (foldHeap pre) a
      (foldHeap_stackOrdered pre) (foldHeap_grounded pre)
      (foldHeap_dependentHeightDisjoint pre) (irreducible_foldHeap pre)
  have foldl_eq_of_eq : ∀ {p q : Heap}, p = q → ∀ xs : List SignedGenerator,
      List.foldl Block3_7.pushHeap p xs = List.foldl Block3_7.pushHeap q xs := by
    intro p q hp xs
    induction xs generalizing p q with
    | nil => exact hp
    | cons x xs ih =>
      simp only [List.foldl_cons]
      exact ih (congrArg (fun z => Block3_7.pushHeap z x) hp)
  calc
    foldHeap (pre ++ [a, inverse a] ++ suffix) =
        foldHeap ((pre ++ [a, inverse a]) ++ suffix) := by
          simp [List.append_assoc]
    _ = List.foldl Block3_7.pushHeap
        (foldHeap (pre ++ [a, inverse a])) suffix := foldHeap_append _ _
    _ = List.foldl Block3_7.pushHeap (foldHeap pre) suffix :=
        foldl_eq_of_eq hpair suffix
    _ = foldHeap (pre ++ suffix) := (foldHeap_append pre suffix).symm

theorem pile_respects_raagEq {left right : List SignedGenerator}
    (h : RaagWordEq left right) : foldHeap left = foldHeap right := by
  induction h with
  | refl word => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | commute pre suffix a b hcomm =>
      exact foldHeap_commutation pre suffix a b hcomm
  | cancel pre suffix a => exact foldHeap_append_inv_pair pre suffix a

theorem foldHeap_inverse_pair_empty (a : SignedGenerator) :
    foldHeap [a, inverse a] = emptyHeap := by
  cases a with
  | mk g positive =>
    cases positive <;> all_goals
    have hp : Block3_7.prevGenerator g ≠ g := by
      intro h
      have hv := congrArg Fin.val h
      simp [Block3_7.prevGenerator] at hv
      omega
    have hn : Block3_7.nextGenerator g ≠ g := by
      intro h
      have hv := congrArg Fin.val h
      simp [Block3_7.nextGenerator] at hv
      omega
    funext j
    by_cases hj : j = g
    · subst j
      simp [foldHeap, inverse, Block3_7.foldHeap, Block3_7.pushHeap,
        Block3_7.setHeapColumn, Block3_7.pushHeapColumn,
        Block3_7.dependentHeight, Block3_7.topHeight, emptyHeap,
        Block3_7.emptyHeap, hp, hn]
    · simp [foldHeap, inverse, Block3_7.foldHeap, Block3_7.pushHeap,
        Block3_7.setHeapColumn, Block3_7.pushHeapColumn,
        Block3_7.dependentHeight, Block3_7.topHeight, emptyHeap,
        Block3_7.emptyHeap, hj]

theorem wordClass_commutation (pre suffix : List SignedGenerator)
    (a b : SignedGenerator) (h : signedIndependent a b) :
    wordClass (pre ++ [a, b] ++ suffix) =
      wordClass (pre ++ [b, a] ++ suffix) :=
  Quotient.sound (WordEquivalent.commute pre suffix a b h)

theorem wordClass_free_cancellation (pre suffix : List SignedGenerator)
    (a : SignedGenerator) :
    wordClass (pre ++ [a, inverse a] ++ suffix) = wordClass (pre ++ suffix) :=
  Quotient.sound (WordEquivalent.cancel pre suffix a)

theorem b3_height_tie_regression :
    Block3_7.StructInvariant Block3_7.heightTieCounterexampleHeap ∧
      foldHeap (readFoataWord Block3_7.heightTieCounterexampleHeap) ≠
        Block3_7.heightTieCounterexampleHeap := by
  exact ⟨Block3_7.heightTieCounterexample_structInvariant,
    Block3_7.heightTieCounterexample_readback_fails⟩

end Block4_0

import B6b.PortBridge
import Block5_7.OpenPortsAndComposition

/-! Port-consuming partial composition. A network is indexed by the common
positive flux scale. Its input and output lists encode the two orientations.
Component IDs are stable across different parenthesizations. -/
namespace B6b.MatchedPortGluing

open B6b.PortBridge Block6_1

structure Face where
  owner : Nat
  site : Fin 12
  edge : B625Edge
  flux : Int
  deriving DecidableEq, Repr

def Face.key (p : Face) := (p.owner, p.site)
abbrev Link := Face × Face  -- left output, right input
abbrev Seam := List Link

def Compatible (m : Link) : Prop := m.1.edge = m.2.edge ∧ m.1.flux + m.2.flux = 0
instance (m : Link) : Decidable (Compatible m) := by unfold Compatible; infer_instance

/-- B5 matching compares equal payloads on typed input/output ports. The B6b
input transports its outward-signed flux with the opposite sign. -/
def asTyped (p : Face) (isOutput : Bool) : Block5_0.TypedPort Int :=
  ⟨toString (b625VertexCode p.edge.1) ++ "/" ++ toString (b625VertexCode p.edge.2),
   if isOutput then .output else .input, if isOutput then p.flux else -p.flux⟩

theorem typed_match (m : Link) (h : Compatible m) :
    (asTyped m.1 true).direction = .output ∧ (asTyped m.2 false).direction = .input ∧
    (asTyped m.1 true).label = (asTyped m.2 false).label ∧
    (asTyped m.1 true).payload = (asTyped m.2 false).payload := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [asTyped, h.1]
  · change m.1.flux = -m.2.flux
    calc
      _ = (m.1.flux + m.2.flux) + -m.2.flux := by rw [Int.add_assoc, Int.add_right_neg, Int.add_zero]
      _ = _ := by rw [h.2, Int.zero_add]

def b5Match (m : Link) (h : Compatible m) : Block5_7.PortMatch Int :=
  let ht := typed_match m h
  ⟨asTyped m.1 true, asTyped m.2 false, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩

def Unique (xs : List Face) := xs.Pairwise (fun x y => x.key ≠ y.key)
def Owned (xs : List Face) (owners : List Nat) := ∀ p ∈ xs, p.owner ∈ owners

structure Network (scale : DIC.Positive) where
  owners : List Nat
  inputs : List Face
  outputs : List Face
  ledger : Seam
  residual : Int
  ownerUnique : owners.Nodup
  inputsUnique : Unique inputs
  outputsUnique : Unique outputs
  inputsOwned : Owned inputs owners
  outputsOwned : Owned outputs owners
  ledgerMatched : ∀ l ∈ ledger, Compatible l

private def sites : List (Fin 12) := [0,1,2,3,4,5,6,7,8,9,10,11]
theorem sites_complete (i : Fin 12) : i ∈ sites := (by decide : ∀ j : Fin 12, j ∈ sites) i
private theorem sites_unique : sites.Nodup := by decide

def faceAt (owner : Nat) (sel : Selector) (f : Block3_6.Fiber24) (i : Fin 12) (o : Fin 2) : Face :=
  ⟨owner, i, sel.edge i, f (i,o)⟩

theorem counterport_iff (a b : Nat) (sa sb : Selector) (f g : Block3_6.Fiber24) (i j : Fin 12) :
    Compatible (faceAt a sa f i 0, faceAt b sb g j 1) ↔
      directedEdge sa (i,0) = reverseEdge (directedEdge sb (j,1)) ∧ f (i,0) + g (j,1) = 0 := Iff.rfl

/-- Orientation 0 is output, orientation 1 input. Both store the canonical
base edge. The directed input edge is its reverse. -/
def frame (scale : DIC.Positive) (owner : Nat) (sel : Selector) (f : Block3_6.Fiber24)
    (residual : Int := 0) : Network scale := by
  let faces := fun (o : Fin 2) => sites.map (fun i => faceAt owner sel f i o)
  have uniqueAt : ∀ o, Unique (faces o) := by
    intro o
    apply List.pairwise_map.mpr
    exact sites_unique.imp (fun ne eq => ne (congrArg Prod.snd eq))
  have ownedAt : ∀ o, Owned (faces o) [owner] := by
    intro o p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact List.mem_cons_self ..
  exact ⟨[owner], faces 1, faces 0, [], residual, by simp [List.Nodup],
    uniqueAt 1, uniqueAt 0, ownedAt 1, ownedAt 0, (fun _ h => nomatch h)⟩

/-- Preserve Step-4 rejection information and accept only its actual fiber. -/
def fromRun (owner : Nat) (r : Run) (residual : Int := 0) : Except (NonIntegralPort r) (Network r.scale) :=
  match project r with
  | .accept f .. => .ok (frame r.scale owner r.selector f residual)
  | .nonIntegralPort err => .error err

def empty (s : DIC.Positive) : Network s :=
  ⟨[], [], [], [], 0, .nil, .nil, .nil, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

def remove (requested : List Face) (xs : List Face) : List Face :=
  match requested with
  | [] => xs
  | p :: ps => remove ps (xs.erase p)

/-- Each request must be present at the instant it is consumed. -/
def Available (requested : List Face) (xs : List Face) : Prop :=
  match requested with
  | [] => True
  | p :: ps => p ∈ xs ∧ Available ps (xs.erase p)

instance availableDec (rs xs : List Face) : Decidable (Available rs xs) :=
  match rs with
  | [] => isTrue True.intro
  | p :: ps =>
    letI := availableDec ps (xs.erase p)
    inferInstanceAs (Decidable (p ∈ xs ∧ Available ps (xs.erase p)))

def Separate (a b : List Nat) := ∀ i ∈ a, i ∉ b
instance (a b : List Nat) : Decidable (Separate a b) := by unfold Separate; infer_instance

structure Ready {s} (a b : Network s) (m : Seam) : Prop where
  separate : Separate a.owners b.owners
  mates : ∀ p ∈ m, Compatible p
  outFree : Available (m.map Prod.fst) a.outputs
  inFree : Available (m.map Prod.snd) b.inputs

private theorem remove_sub (rs xs : List Face) : List.Sublist (remove rs xs) xs := by
  induction rs generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons p ps ih => exact (ih (xs.erase p)).trans (List.erase_sublist _ _)

private theorem req_mem {rs xs : List Face} (h : Available rs xs) {p : Face} (hp : p ∈ rs) : p ∈ xs := by
  induction rs generalizing xs with
  | nil => cases hp
  | cons x rs ih =>
    rcases List.mem_cons.mp hp with he | ht
    · exact he ▸ h.1
    · exact List.mem_of_mem_erase (ih h.2 ht)

private theorem append_owned {xs ys : List Face} {a b : List Nat}
    (hx : Owned xs a) (hy : Owned ys b) : Owned (xs ++ ys) (a ++ b) := by
  intro p hp
  rcases List.mem_append.mp hp with ha | hb
  · exact List.mem_append.mpr (.inl (hx p ha))
  · exact List.mem_append.mpr (.inr (hy p hb))

private theorem append_unique {xs ys : List Face} {a b : List Nat}
    (sep : Separate a b) (hx : Owned xs a) (hy : Owned ys b)
    (ux : Unique xs) (uy : Unique ys) : Unique (xs ++ ys) := by
  apply List.pairwise_append.mpr
  refine ⟨ux, uy, ?_⟩
  intro x mx y my eq
  have he : x.owner = y.owner := congrArg Prod.fst eq
  exact sep _ (hx x mx) (he ▸ hy y my)

private theorem remove_owned (rs : List Face) {xs owners} (h : Owned xs owners) : Owned (remove rs xs) owners :=
  fun p hp => h p ((remove_sub rs xs).subset hp)

/-- Only matched rows disappear. The ledger records seams in spatial
component order, with the caller's order inside each seam. -/
def glue {s} (a b : Network s) (m : Seam) (h : Ready a b m) : Network s where
  owners := a.owners ++ b.owners
  inputs := a.inputs ++ remove (m.map Prod.snd) b.inputs
  outputs := remove (m.map Prod.fst) a.outputs ++ b.outputs
  ledger := a.ledger ++ m ++ b.ledger
  residual := a.residual + b.residual
  ownerUnique := List.pairwise_append.mpr ⟨a.ownerUnique, b.ownerUnique,
    fun x hx _ hy he => h.separate x hx (he ▸ hy)⟩
  inputsUnique := append_unique h.separate a.inputsOwned (remove_owned _ b.inputsOwned)
    a.inputsUnique (b.inputsUnique.sublist (remove_sub ..))
  outputsUnique := append_unique h.separate (remove_owned _ a.outputsOwned) b.outputsOwned
    (a.outputsUnique.sublist (remove_sub ..)) b.outputsUnique
  inputsOwned := append_owned a.inputsOwned (remove_owned _ b.inputsOwned)
  outputsOwned := append_owned (remove_owned _ a.outputsOwned) b.outputsOwned
  ledgerMatched := by
    intro l hl
    rcases List.mem_append.mp hl with head | last
    · rcases List.mem_append.mp head with first | mid
      · exact a.ledgerMatched l first
      · exact h.mates l mid
    · exact b.ledgerMatched l last

inductive Reject where
  | scaleMismatch | ownerCollision | incompatiblePair | outputUnavailable | inputUnavailable
  deriving Repr, DecidableEq

def glueChecked {s} (a b : Network s) (m : Seam) : Except Reject (Network s) :=
  if hs : Separate a.owners b.owners then
    if hm : ∀ p ∈ m, Compatible p then
      if ho : Available (m.map Prod.fst) a.outputs then
        if hi : Available (m.map Prod.snd) b.inputs then .ok (glue a b m ⟨hs,hm,ho,hi⟩)
        else .error .inputUnavailable
      else .error .outputUnavailable
    else .error .incompatiblePair
  else .error .ownerCollision

theorem checked_ready {s} {a b : Network s} {m} (h : Ready a b m) :
    glueChecked a b m = .ok (glue a b m h) := by
  unfold glueChecked
  rw [dif_pos h.separate, dif_pos h.mates, dif_pos h.outFree, dif_pos h.inFree]

theorem checked_success_iff {s} (a b : Network s) (m) :
    (∃ n, glueChecked a b m = .ok n) ↔ Ready a b m := by
  constructor
  · intro ⟨n, hn⟩
    unfold glueChecked at hn
    split at hn <;> try contradiction
    split at hn <;> try contradiction
    split at hn <;> try contradiction
    split at hn <;> try contradiction
    constructor <;> assumption
  · intro h; exact ⟨_, checked_ready h⟩

def glueAcrossScales {s t : DIC.Positive} (a : Network s) (b : Network t) (m : Seam) :
    Except Reject (Network s) :=
  if eq : t = s then glueChecked a (eq ▸ b) m else .error .scaleMismatch

theorem scales_must_agree {s t} (a : Network s) (b : Network t) (m) (hne : t ≠ s) :
    glueAcrossScales a b m = .error .scaleMismatch := by simp [glueAcrossScales,hne]

private theorem full_nodup {xs : List Face} (h : Unique xs) : xs.Nodup :=
  h.imp (fun hkey he => hkey (congrArg Face.key he))

/-- The erase proofs here use decidable equality on finite data. -/
private theorem mem_erase {xs : List Face} (hd : xs.Nodup) (p x : Face) :
    p ∈ xs.erase x ↔ p ≠ x ∧ p ∈ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have nd := List.pairwise_cons.mp hd
    by_cases hy : y = x
    · subst y
      rw [List.erase_cons_head]
      constructor
      · intro hp
        exact ⟨fun he => nd.1 p hp he.symm, List.mem_cons_of_mem _ hp⟩
      · intro ⟨hne,hp⟩
        exact (List.mem_cons.mp hp).resolve_left hne
    · rw [List.erase_cons_tail (by simpa using hy : ¬ (y == x)), List.mem_cons, ih nd.2, List.mem_cons]
      constructor
      · rintro (he | h)
        · exact ⟨he ▸ hy, .inl he⟩
        · exact ⟨h.1, .inr h.2⟩
      · rintro ⟨hne, he | ht⟩
        · exact .inl he
        · exact .inr ⟨hne,ht⟩

theorem remaining_iff (rs xs : List Face) (nodup : xs.Nodup) (p : Face) :
    p ∈ remove rs xs ↔ p ∈ xs ∧ p ∉ rs := by
  induction rs generalizing xs with
  | nil => simp [remove]
  | cons x rs ih =>
    rw [remove, ih _ (nodup.erase _), mem_erase nodup]
    simp only [List.mem_cons, not_or]
    exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩

theorem exposed_outputs {s} (a b : Network s) (m) (h : Ready a b m) (p) :
    p ∈ (glue a b m h).outputs ↔ (p ∈ a.outputs ∧ p ∉ m.map Prod.fst) ∨ p ∈ b.outputs := by
  exact List.mem_append.trans (or_congr (remaining_iff _ _ (full_nodup a.outputsUnique) p) Iff.rfl)

theorem exposed_inputs {s} (a b : Network s) (m) (h : Ready a b m) (p) :
    p ∈ (glue a b m h).inputs ↔ p ∈ a.inputs ∨ (p ∈ b.inputs ∧ p ∉ m.map Prod.snd) := by
  exact List.mem_append.trans (or_congr Iff.rfl (remaining_iff _ _ (full_nodup b.inputsUnique) p))

theorem free_keys_injective {s} (a b : Network s) (m) (h : Ready a b m) :
    Unique (glue a b m h).inputs ∧ Unique (glue a b m h).outputs :=
  ⟨(glue a b m h).inputsUnique, (glue a b m h).outputsUnique⟩

def fluxSum : List Face → Int
  | [] => 0
  | p :: ps => p.flux + fluxSum ps

private theorem sum_append (a b : List Face) : fluxSum (a ++ b) = fluxSum a + fluxSum b := by
  induction a with
  | nil => simp [fluxSum, Int.zero_add]
  | cons p ps ih => simp [fluxSum, ih, Int.add_assoc]

private theorem sum_erase (xs : List Face) (p : Face) (h : p ∈ xs) :
    fluxSum xs = p.flux + fluxSum (xs.erase p) := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    by_cases he : x = p
    · subst x; rw [List.erase_cons_head]; rfl
    · rw [List.erase_cons_tail (by simpa using he : ¬ (x == p))]
      change x.flux + fluxSum xs = p.flux + (x.flux + fluxSum (xs.erase p))
      rw [ih ((List.mem_cons.mp h).resolve_left (Ne.symm he))]
      exact Int.add_left_comm .. 

private theorem sum_remove {rs xs : List Face} (h : Available rs xs) :
    fluxSum xs = fluxSum rs + fluxSum (remove rs xs) := by
  induction rs generalizing xs with
  | nil => simp [remove, fluxSum, Int.zero_add]
  | cons x rs ih =>
    calc
      _ = x.flux + fluxSum (xs.erase x) := sum_erase xs x h.1
      _ = _ := by rw [ih h.2]; exact (Int.add_assoc ..).symm

private theorem erase_length (xs : List Face) (p : Face) (h : p ∈ xs) :
    (xs.erase p).length + 1 = xs.length := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    by_cases he : x = p
    · subst x; rw [List.erase_cons_head]; rfl
    · rw [List.erase_cons_tail (by simpa using he : ¬ (x == p))]
      exact congrArg Nat.succ (ih ((List.mem_cons.mp h).resolve_left (Ne.symm he)))

private theorem remove_length {rs xs : List Face} (h : Available rs xs) :
    (remove rs xs).length + rs.length = xs.length := by
  induction rs generalizing xs with
  | nil => rfl
  | cons x rs ih =>
    change ((remove rs (xs.erase x)).length + rs.length).succ = _
    rw [ih h.2]; exact erase_length xs x h.1

def freeCount {s} (a : Network s) := a.inputs.length + a.outputs.length

theorem two_ports_per_match {s} (a b : Network s) (m) (h : Ready a b m) :
    freeCount (glue a b m h) + (m.length + m.length) = freeCount a + freeCount b := by
  have ho := remove_length h.outFree
  have hi := remove_length h.inFree
  simp only [List.length_map] at ho hi
  change (List.length (a.inputs ++ _) + List.length (_ ++ b.outputs)) + _ = _
  rw [List.length_append, List.length_append]
  unfold freeCount
  rw [← ho, ← hi]
  ac_rfl

theorem seam_flux_zero (m : Seam) (h : ∀ p ∈ m, Compatible p) :
    fluxSum (m.map Prod.fst) + fluxSum (m.map Prod.snd) = 0 := by
  induction m with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have head := (h x (List.mem_cons_self ..)).2
    change (x.1.flux + _) + (x.2.flux + _) = 0
    calc
      _ = (x.1.flux + x.2.flux) + (fluxSum (xs.map Prod.fst) + fluxSum (xs.map Prod.snd)) := by ac_rfl
      _ = _ := by rw [head, tail]; rfl

def boundary {s} (n : Network s) := fluxSum n.inputs + fluxSum n.outputs
def total {s} (n : Network s) := boundary n + n.residual

theorem flux_conserved {s} (a b : Network s) (m) (h : Ready a b m) :
    boundary (glue a b m h) = boundary a + boundary b := by
  change fluxSum (a.inputs ++ _) + fluxSum (_ ++ b.outputs) =
    (fluxSum a.inputs + fluxSum a.outputs) + (fluxSum b.inputs + fluxSum b.outputs)
  rw [sum_append, sum_append, sum_remove h.outFree, sum_remove h.inFree]
  have zero := seam_flux_zero m h.mates
  calc
    _ = _ + (0 : Int) := (Int.add_zero _).symm
    _ = _ := by rw [← zero]; ac_rfl

theorem total_conserved {s} (a b : Network s) (m) (h : Ready a b m) :
    total (glue a b m h) = total a + total b := by
  unfold total
  rw [flux_conserved]
  change (_ + _) + (a.residual + b.residual) = _
  ac_rfl

theorem matched_consumed {s} {a b : Network s} {m} (h : Ready a b m) {link} (hm : link ∈ m) :
    link.1 ∉ (glue a b m h).outputs ∧ link.2 ∉ (glue a b m h).inputs := by
  have ho := List.mem_map_of_mem Prod.fst hm
  have hi := List.mem_map_of_mem Prod.snd hm
  constructor
  · intro hx
    rcases (exposed_outputs _ _ _ h _).mp hx with left | right
    · exact left.2 ho
    · exact h.separate _ (a.outputsOwned _ (req_mem h.outFree ho)) (b.outputsOwned _ right)
  · intro hx
    rcases (exposed_inputs _ _ _ h _).mp hx with left | right
    · exact h.separate _ (a.inputsOwned _ left) (b.inputsOwned _ (req_mem h.inFree hi))
    · exact right.2 hi

private theorem erase_left (xs ys : List Face) (p : Face) (h : p ∈ xs) :
    (xs ++ ys).erase p = xs.erase p ++ ys := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    by_cases he : x = p
    · subst x; simp only [List.cons_append, List.erase_cons_head]
    · have hne : ¬(x == p) := by simpa using he
      simp only [List.cons_append, List.erase_cons_tail hne, ih ((List.mem_cons.mp h).resolve_left (Ne.symm he))]

private theorem erase_right (xs ys : List Face) (p : Face) (h : p ∉ xs) :
    (xs ++ ys).erase p = xs ++ ys.erase p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ne : x ≠ p := fun he => h (he ▸ List.mem_cons_self ..)
    have hne : ¬(x == p) := by simpa using ne
    simp only [List.cons_append, List.erase_cons_tail hne, ih (fun hp => h (List.mem_cons_of_mem x hp))]

private theorem remove_in_left {rs xs : List Face} (h : Available rs xs) (ys : List Face) :
    Available rs (xs ++ ys) ∧ remove rs (xs ++ ys) = remove rs xs ++ ys := by
  induction rs generalizing xs with
  | nil => exact ⟨True.intro, rfl⟩
  | cons p rs ih =>
    have step := ih h.2
    have eq := erase_left xs ys p h.1
    exact ⟨⟨List.mem_append.mpr (.inl h.1), eq ▸ step.1⟩, by
      change remove rs ((xs ++ ys).erase p) = _
      rw [eq]; exact step.2⟩

private theorem remove_in_right {rs ys : List Face} (h : Available rs ys) (xs : List Face)
    (apart : ∀ p ∈ rs, p ∉ xs) :
    Available rs (xs ++ ys) ∧ remove rs (xs ++ ys) = xs ++ remove rs ys := by
  induction rs generalizing ys with
  | nil => exact ⟨True.intro, rfl⟩
  | cons p rs ih =>
    have step := ih h.2 (fun z hz => apart z (List.mem_cons_of_mem _ hz))
    have eq := erase_right xs ys p (apart p (List.mem_cons_self ..))
    exact ⟨⟨List.mem_append.mpr (.inr h.1), eq ▸ step.1⟩, by
      change remove rs ((xs ++ ys).erase p) = _
      rw [eq]; exact step.2⟩

private theorem right_seam_apart {s} {a b c : Network s} {p q}
    (ab : Ready a b p) (bc : Ready b c q) :
    ∀ x ∈ q.map Prod.fst, x ∉ remove (p.map Prod.fst) a.outputs := by
  intro x hx old
  exact ab.separate _ (remove_owned _ a.outputsOwned x old) (b.outputsOwned x (req_mem bc.outFree hx))

/-- The outer checks follow from the two local matches and disjoint A/C
owners. No outer result or rebracketing equation is a premise. -/
theorem ready_left {s} {a b c : Network s} {p q}
    (ab : Ready a b p) (bc : Ready b c q) (ac : Separate a.owners c.owners) :
    Ready (glue a b p ab) c q := by
  refine ⟨?_, bc.mates, (remove_in_right bc.outFree _ (right_seam_apart ab bc)).1, bc.inFree⟩
  intro i hi
  rcases List.mem_append.mp hi with ha | hb
  · exact ac i ha
  · exact bc.separate i hb

theorem ready_right {s} {a b c : Network s} {p q}
    (ab : Ready a b p) (bc : Ready b c q) (ac : Separate a.owners c.owners) :
    Ready a (glue b c q bc) p := by
  refine ⟨?_, ab.mates, ab.outFree, (remove_in_left ab.inFree _).1⟩
  intro i hi hbc
  rcases List.mem_append.mp hbc with hb | hc
  · exact ab.separate i hi hb
  · exact ac i hi hc

private theorem network_ext {s} {x y : Network s}
    (owners : x.owners = y.owners) (inputs : x.inputs = y.inputs)
    (outputs : x.outputs = y.outputs) (ledger : x.ledger = y.ledger)
    (residual : x.residual = y.residual) : x = y := by
  cases x; cases y
  cases owners; cases inputs; cases outputs; cases ledger; cases residual
  rfl

theorem glue_associative {s} {a b c : Network s} {p q}
    (ab : Ready a b p) (bc : Ready b c q) (ac : Separate a.owners c.owners) :
    glue (glue a b p ab) c q (ready_left ab bc ac) =
    glue a (glue b c q bc) p (ready_right ab bc ac) := by
  apply network_ext
  · exact List.append_assoc ..
  · change (a.inputs ++ remove _ b.inputs) ++ remove _ c.inputs = a.inputs ++ remove _ (b.inputs ++ remove _ c.inputs)
    rw [(remove_in_left ab.inFree _).2, List.append_assoc]
  · change remove _ (remove _ a.outputs ++ b.outputs) ++ c.outputs = remove _ a.outputs ++ (remove _ b.outputs ++ c.outputs)
    rw [(remove_in_right bc.outFree _ (right_seam_apart ab bc)).2, List.append_assoc]
  · simp only [glue, List.append_assoc]
  · exact Int.add_assoc ..

theorem ordered_ledger {s} {a b c : Network s} {p q}
    (ab : Ready a b p) (bc : Ready b c q) (ac : Separate a.owners c.owners) :
    (glue (glue a b p ab) c q (ready_left ab bc ac)).ledger =
      a.ledger ++ p ++ b.ledger ++ q ++ c.ledger := rfl

theorem checked_associative {s} {a b c : Network s} {p q}
    (ab : Ready a b p) (bc : Ready b c q) (ac : Separate a.owners c.owners) :
    (glueChecked a b p).bind (fun x => glueChecked x c q) =
      (glueChecked b c q).bind (fun y => glueChecked a y p) := by
  rw [checked_ready ab, checked_ready bc]
  change glueChecked (glue a b p ab) c q = glueChecked a (glue b c q bc) p
  rw [checked_ready (ready_left ab bc ac), checked_ready (ready_right ab bc ac),
    glue_associative ab bc ac]

theorem empty_left {s} (a : Network s) : glueChecked (empty s) a [] = .ok a := by
  have h : Ready (empty s) a [] := ⟨(fun _ ha => nomatch ha), (fun _ hp => nomatch hp), trivial, trivial⟩
  rw [checked_ready h]
  exact congrArg Except.ok (network_ext rfl rfl rfl rfl (Int.zero_add _))

theorem empty_right {s} (a : Network s) : glueChecked a (empty s) [] = .ok a := by
  have h : Ready a (empty s) [] := ⟨(fun _ _ hp => nomatch hp), (fun _ hp => nomatch hp), trivial, trivial⟩
  rw [checked_ready h]
  apply congrArg Except.ok
  apply network_ext <;> simp [glue, empty, remove, Int.add_zero]

private def ledgerMatches (ms : Seam) (h : ∀ m ∈ ms, Compatible m) : List (Block5_7.PortMatch Int) :=
  match ms with
  | [] => []
  | m :: rest => b5Match m (h m (List.mem_cons_self ..)) ::
      ledgerMatches rest (fun l hl => h l (List.mem_cons_of_mem m hl))

/-- Export the actual remaining ports, all ordered witnesses and the signed ledger
to the frozen B5.7 types. -/
def toB5 {s} (a : Network s) : Block5_7.PortNetwork Int where
  inputs := a.inputs.map (fun p => asTyped p false)
  outputs := a.outputs.map (fun p => asTyped p true)
  connections := ledgerMatches a.ledger a.ledgerMatched
  accounting := ⟨boundary a, a.residual, total a, rfl⟩

theorem b5_associative {s} {a b c : Network s} {p q}
    (ab : Ready a b p) (bc : Ready b c q) (ac : Separate a.owners c.owners) :
    toB5 (glue (glue a b p ab) c q (ready_left ab bc ac)) =
    toB5 (glue a (glue b c q bc) p (ready_right ab bc ac)) :=
  congrArg toB5 (glue_associative ab bc ac)

end B6b.MatchedPortGluing

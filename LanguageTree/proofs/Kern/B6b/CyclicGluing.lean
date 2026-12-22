import B6b.MatchedPortGluing

namespace B6b.CyclicGluing

open MatchedPortGluing

/-- The order inside each leg is part of the ledger. The two mandatory forward
    legs give at least three owners, including the anchor. -/
structure Leg where
  target : Nat
  pairs : Seam
  deriving DecidableEq, Repr

structure RingPlan where
  anchor : Nat
  first : Leg
  second : Leg
  further : List Leg
  returning : Seam
  deriving DecidableEq, Repr

def RingPlan.legs (p : RingPlan) := p.first :: p.second :: p.further
def RingPlan.owners (p : RingPlan) := p.anchor :: p.legs.map Leg.target
def RingPlan.history (p : RingPlan) := p.legs.bind Leg.pairs

def lastOwner (start : Nat) : List Leg → Nat
  | [] => start
  | leg :: rest => lastOwner leg.target rest

def Directed (src dst : Nat) (pairs : Seam) : Prop :=
  pairs ≠ [] ∧ ∀ l ∈ pairs, l.1.owner = src ∧ l.2.owner = dst
instance (src dst : Nat) (m : Seam) : Decidable (Directed src dst m) := by
  unfold Directed; infer_instance

def ForwardPath (start : Nat) : List Leg → Prop
  | [] => True
  | h :: t => Directed start h.target h.pairs ∧ ForwardPath h.target t
instance pathDec (a : Nat) (legs : List Leg) : Decidable (ForwardPath a legs) :=
  match legs with
  | [] => isTrue True.intro
  | h::t =>
    letI := pathDec h.target t
    inferInstanceAs (Decidable (Directed a h.target h.pairs ∧ ForwardPath h.target t))

inductive Role where | output | input deriving Repr, DecidableEq
def Role.endpoint : Role → Link → Face | .output => Prod.fst | .input => Prod.snd
def free {s} (r : Role) (n : Network s) := match r with | .output => n.outputs | .input => n.inputs
def inventory {s} (r : Role) (n : Network s) := n.ledger.map r.endpoint ++ free r n
abbrev PortKey := Nat × Fin 12

def weight (w : Face → Int) : List Face → Int
  | [] => 0
  | x :: xs => w x + weight w xs

def uses (k : PortKey) (xs : List Face) := weight (fun x => if x.key = k then 1 else 0) xs
def Once (xs : List Face) : Prop := ∀ p ∈ xs, uses p.key xs ≤ 1
instance (xs : List Face) : Decidable (Once xs) := by unfold Once; infer_instance

structure ReadyToClose {s} (n : Network s) (p : RingPlan) : Prop where
  owners : n.owners = p.owners
  forward : ForwardPath p.anchor p.legs
  history : n.ledger = p.history
  outLinear : Once (inventory .output n)
  inLinear : Once (inventory .input n)
  direction : Directed (lastOwner p.anchor p.legs) p.anchor p.returning
  mates : ∀ l ∈ p.returning, Compatible l
  outFree : Available (p.returning.map Prod.fst) n.outputs
  inFree : Available (p.returning.map Prod.snd) n.inputs

private theorem remainder_sub (rs xs : List Face) : (remove rs xs).Sublist xs := by
  induction rs generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons p ps ih => exact (ih (xs.erase p)).trans (List.erase_sublist _ _)

/-- Consume inside the already assembled network. Each identity, free list and
    residual comes from that one network; append the return exactly once. -/
def closeRing {s} (n : Network s) (p : RingPlan) (h : ReadyToClose n p) : Network s where
  owners := n.owners
  inputs := remove (p.returning.map Prod.snd) n.inputs
  outputs := remove (p.returning.map Prod.fst) n.outputs
  ledger := n.ledger ++ p.returning
  residual := n.residual
  ownerUnique := n.ownerUnique
  inputsUnique := n.inputsUnique.sublist (remainder_sub ..)
  outputsUnique := n.outputsUnique.sublist (remainder_sub ..)
  inputsOwned := fun x hx => n.inputsOwned x ((remainder_sub ..).subset hx)
  outputsOwned := fun x hx => n.outputsOwned x ((remainder_sub ..).subset hx)
  ledgerMatched := fun x hx => (List.mem_append.mp hx).elim (n.ledgerMatched x) (h.mates x)

inductive Fault where
  | ownerOrder | brokenPath | ledgerHistory | reusedHistoricalOutput | reusedHistoricalInput
  | wrongReturn | incompatiblePair | outputUnavailable | inputUnavailable
  deriving Repr, DecidableEq

def closeChecked {s} (n : Network s) (p : RingPlan) : Except Fault (Network s) :=
  if ho : n.owners = p.owners then
    if hp : ForwardPath p.anchor p.legs then
      if hh : n.ledger = p.history then
        if hlo : Once (inventory .output n) then
          if hli : Once (inventory .input n) then
            if hd : Directed (lastOwner p.anchor p.legs) p.anchor p.returning then
              if hm : ∀ l ∈ p.returning, Compatible l then
                if hso : Available (p.returning.map Prod.fst) n.outputs then
                  if hsi : Available (p.returning.map Prod.snd) n.inputs then
                    .ok (closeRing n p ⟨ho,hp,hh,hlo,hli,hd,hm,hso,hsi⟩)
                  else .error .inputUnavailable
                else .error .outputUnavailable
              else .error .incompatiblePair
            else .error .wrongReturn
          else .error .reusedHistoricalInput
        else .error .reusedHistoricalOutput
      else .error .ledgerHistory
    else .error .brokenPath
  else .error .ownerOrder

theorem checked_ready {s} {n : Network s} {p : RingPlan} (h : ReadyToClose n p) :
    closeChecked n p = .ok (closeRing n p h) := by
  unfold closeChecked
  rw [dif_pos h.owners,dif_pos h.forward,dif_pos h.history,dif_pos h.outLinear,
    dif_pos h.inLinear,dif_pos h.direction,dif_pos h.mates,dif_pos h.outFree,dif_pos h.inFree]

theorem checked_exact {s} {n z : Network s} {p : RingPlan} :
    closeChecked n p = .ok z ↔ ∃ h : ReadyToClose n p, z = closeRing n p h := by
  constructor
  · intro ok
    unfold closeChecked at ok
    repeat (split at ok <;> try contradiction)
    exact ⟨⟨by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,
      by assumption,by assumption,by assumption⟩,(Except.ok.inj ok).symm⟩
  · rintro ⟨h,rfl⟩; exact checked_ready h

theorem ordered_cycle {s} {n : Network s} {p} (h : ReadyToClose n p) :
    (closeRing n p h).owners = p.owners ∧ p.owners.Nodup ∧
    (closeRing n p h).ledger = p.history ++ p.returning ∧
    (closeRing n p h).residual = n.residual :=
  ⟨h.owners,h.owners ▸ n.ownerUnique,congrArg (· ++ p.returning) h.history,rfl⟩

private theorem last_on_path (a : Nat) (legs : List Leg) :
    lastOwner a legs ∈ a :: legs.map Leg.target := by
  induction legs generalizing a with
  | nil => exact List.mem_cons_self ..
  | cons l ls ih => exact List.mem_cons_of_mem _ (ih l.target)

theorem return_from_distinct_owner {s} {n : Network s} {p} (h : ReadyToClose n p) :
    lastOwner p.anchor p.legs ≠ p.anchor := by
  have nd := (ordered_cycle h).2.1
  have absent := (List.nodup_cons.mp nd).1
  have member : lastOwner p.anchor p.legs ∈ p.legs.map Leg.target :=
    last_on_path p.first.target (p.second :: p.further)
  intro eq; exact absent (eq ▸ member)

theorem stable_free_order {s} {n : Network s} {p} (h : ReadyToClose n p) :
    (closeRing n p h).inputs.Sublist n.inputs ∧ (closeRing n p h).outputs.Sublist n.outputs :=
  ⟨remainder_sub _ _,remainder_sub _ _⟩

theorem typed_return {s} {n : Network s} {p} (h : ReadyToClose n p) (l : Link) (hl : l ∈ p.returning) :
    l.1.owner = lastOwner p.anchor p.legs ∧ l.2.owner = p.anchor ∧
    (asTyped l.1 true).direction = .output ∧ (asTyped l.2 false).direction = .input ∧
    (asTyped l.1 true).label = (asTyped l.2 false).label ∧
    (asTyped l.1 true).payload = (asTyped l.2 false).payload :=
  ⟨(h.direction.2 l hl).1,(h.direction.2 l hl).2,typed_match l (h.mates l hl)⟩

theorem remaining_exact {s} {n : Network s} {p} (h : ReadyToClose n p) (r : Role) (f : Face) :
    f ∈ free r (closeRing n p h) ↔ f ∈ free r n ∧ f ∉ p.returning.map r.endpoint := by
  cases r
  · exact remaining_iff _ _ (n.outputsUnique.imp (fun ne eq => ne (congrArg Face.key eq))) _
  · exact remaining_iff _ _ (n.inputsUnique.imp (fun ne eq => ne (congrArg Face.key eq))) _

theorem consumed {s} {n : Network s} {p} (h : ReadyToClose n p) (l : Link) (hl : l ∈ p.returning) :
    l.1 ∉ (closeRing n p h).outputs ∧ l.2 ∉ (closeRing n p h).inputs :=
  ⟨fun ho => ((remaining_exact h .output l.1).mp ho).2 (List.mem_map_of_mem Prod.fst hl),
   fun hi => ((remaining_exact h .input l.2).mp hi).2 (List.mem_map_of_mem Prod.snd hl)⟩

private theorem weight_append (w : Face → Int) (xs ys : List Face) :
    weight w (xs ++ ys) = weight w xs + weight w ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => simp [weight,ih,Int.add_assoc]

private theorem weight_erase (w : Face → Int) (x : Face) (xs : List Face) (hx : x ∈ xs) :
    weight w xs = w x + weight w (xs.erase x) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    by_cases h : y = x
    · subst y; rw [List.erase_cons_head]; rfl
    · rw [List.erase_cons_tail (by simpa using h)]
      change w y + weight w ys = w x + (w y + weight w (ys.erase x))
      rw [ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h)),Int.add_left_comm]

private theorem weight_remove (w : Face → Int) (rs xs : List Face) (h : Available rs xs) :
    weight w xs = weight w rs + weight w (remove rs xs) := by
  induction rs generalizing xs with
  | nil => simp [weight,remove]
  | cons x rs ih =>
    calc
      _ = w x + weight w (xs.erase x) := weight_erase w x xs h.1
      _ = _ := by rw [ih _ h.2]; simp [weight,remove,Int.add_assoc]

theorem inventory_preserved {s} {n : Network s} {p} (h : ReadyToClose n p) (r : Role) (w : Face → Int) :
    weight w (inventory r (closeRing n p h)) = weight w (inventory r n) := by
  have bal (xs rs hs : List Face) (av : Available rs xs) :
      weight w ((hs ++ rs) ++ remove rs xs) = weight w (hs ++ xs) := by
    rw [weight_append,weight_append,weight_append,weight_remove w rs xs av,Int.add_assoc]
  cases r
  · simp only [inventory,Role.endpoint,free,closeRing,List.map_append]; exact bal _ _ _ h.outFree
  · simp only [inventory,Role.endpoint,free,closeRing,List.map_append]; exact bal _ _ _ h.inFree

private theorem once_key (xs : List Face) (h : Once xs) (k : PortKey) : uses k xs ≤ 1 := by
  by_cases seen : ∃ f ∈ xs, f.key = k
  · obtain ⟨f,hf,rfl⟩ := seen
    exact h f hf
  · have zero (ys : List Face) (absent : ∀ f ∈ ys, f.key ≠ k) : uses k ys = 0 := by
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        have hy := absent y (List.mem_cons_self ..)
        have tail := ih (fun f hf => absent f (List.mem_cons_of_mem _ hf))
        change (if y.key = k then 1 else 0) + uses k ys = 0
        simp [hy,tail]
    rw [zero xs (by simpa using seen)]
    decide

theorem no_role_alias {s} {n : Network s} {p} (h : ReadyToClose n p) (r : Role) (k : PortKey) :
    uses k (inventory r (closeRing n p h)) ≤ 1 := by
  unfold uses
  rw [inventory_preserved h]
  cases r
  · exact once_key _ h.outLinear k
  · exact once_key _ h.inLinear k

private theorem weight_flux (xs : List Face) : weight Face.flux xs = fluxSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [weight,fluxSum,ih]

theorem flux_conserved {s} {n : Network s} {p} (h : ReadyToClose n p) :
    boundary (closeRing n p h) = boundary n := by
  have hi := weight_remove Face.flux _ _ h.inFree
  have ho := weight_remove Face.flux _ _ h.outFree
  simp only [weight_flux] at hi ho
  have neutral := seam_flux_zero _ h.mates
  unfold boundary; simp only [closeRing]; omega

theorem total_conserved {s} {n : Network s} {p} (h : ReadyToClose n p) :
    total (closeRing n p h) = total n := by
  unfold total
  rw [flux_conserved h]
  rfl

private theorem unit_weight (xs : List Face) :
    weight (fun _ => 1) xs = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [weight,ih,Int.add_comm]

private theorem remainder_count (rs xs : List Face) (h : Available rs xs) :
    (remove rs xs).length + rs.length = xs.length := by
  have bal := weight_remove (fun _ => 1) rs xs h
  simp only [unit_weight] at bal
  omega

theorem two_ports_per_return {s} {n : Network s} {p} (h : ReadyToClose n p) :
    freeCount (closeRing n p h) + 2*p.returning.length = freeCount n := by
  have hi := remainder_count _ _ h.inFree
  have ho := remainder_count _ _ h.outFree
  simp only [List.length_map] at hi ho
  unfold freeCount; simp only [closeRing]; omega

theorem replay_rejected {s} {n : Network s} {p} (h : ReadyToClose n p) :
    closeChecked (closeRing n p h) p = .error .ledgerHistory := by
  have diff : n.ledger ++ p.returning ≠ p.history := by
    intro eq
    have len := congrArg List.length eq
    rw [List.length_append,h.history] at len
    have empty : p.returning = [] := List.length_eq_zero.mp (by omega)
    exact h.direction.1 empty
  simp only [closeChecked,closeRing,dif_pos h.owners,dif_pos h.forward,dif_neg diff]

/-- Checked serial association followed by exactly the same return command.
    The existence premise is the explicit finite readiness contract on the open
    path. No equality of precomputed closed outcomes is assumed. -/
def afterSerial {s} (res : Except Reject (Network s)) (p : RingPlan) :
    Except (Reject ⊕ Fault) (Network s) :=
  match res with
  | .error e => .error (.inl e)
  | .ok n => (closeChecked n p).mapError Sum.inr

theorem associative_closure {s} {a b c : Network s} {ab bc} (hab : Ready a b ab)
    (hbc : Ready b c bc) (hac : Separate a.owners c.owners) (p : RingPlan) :
    afterSerial ((glueChecked a b ab).bind (fun x => glueChecked x c bc)) p =
    afterSerial ((glueChecked b c bc).bind (fun x => glueChecked a x ab)) p :=
  congrArg (fun x => afterSerial x p) (MatchedPortGluing.checked_associative hab hbc hac)

theorem triangle_success {s} {a b c : Network s} {ab bc} (hab : Ready a b ab)
    (hbc : Ready b c bc) (hac : Separate a.owners c.owners) (p : RingPlan)
    (ok : ReadyToClose (glue (glue a b ab hab) c bc (ready_left hab hbc hac)) p) :
    ∃ z, afterSerial ((glueChecked a b ab).bind (fun x => glueChecked x c bc)) p = .ok z ∧
      afterSerial ((glueChecked b c bc).bind (fun x => glueChecked a x ab)) p = .ok z := by
  rw [← associative_closure hab hbc hac p]
  rw [MatchedPortGluing.checked_ready hab]
  simp only [Except.bind]
  rw [MatchedPortGluing.checked_ready (ready_left hab hbc hac)]
  refine ⟨closeRing _ _ ok, ?_, ?_⟩ <;> simp [afterSerial,checked_ready ok,Except.mapError]

inductive AssemblyFault where
  | missingFrame (index : Nat)
  | extraFrame (index : Nat)
  | wrongFrame (index : Nat)
  | nonemptyHistory (index : Nat)
  | serial (index : Nat) (reason : Reject)
  | closure (reason : Fault)
  deriving DecidableEq, Repr

private def requireFrame {s} (index owner : Nat) (n : Network s) : Except AssemblyFault Unit :=
  if n.owners ≠ [owner] then .error (.wrongFrame index)
  else if n.ledger ≠ [] then .error (.nonemptyHistory index) else .ok ()

/-- Each step consumes the free ports of the actual next single-owner frame.
    Frame indices are zero-based. The first serial seam leads to frame 1. -/
private def extendPath {s} (index : Nat) (n : Network s) :
    List Leg → List (Network s) → Except AssemblyFault (Network s)
  | [], [] => .ok n
  | [], _ :: _ => .error (.extraFrame index)
  | _ :: _, [] => .error (.missingFrame index)
  | leg :: legs, b :: bs => do
    requireFrame index leg.target b
    let joined ← (glueChecked n b leg.pairs).mapError (.serial index)
    extendPath (index+1) joined legs bs

def assemblePath {s} (p : RingPlan) : List (Network s) → Except AssemblyFault (Network s)
  | [] => .error (.missingFrame 0)
  | a :: rest => do
    requireFrame 0 p.anchor a
    extendPath 1 a p.legs rest

def assembleRing {s} (p : RingPlan) (frames : List (Network s)) : Except AssemblyFault (Network s) := do
  let openPath ← assemblePath p frames
  (closeChecked openPath p).mapError .closure

theorem assembly_exact {s} (p : RingPlan) (frames : List (Network s)) (z : Network s) :
    assembleRing p frames = .ok z ↔ ∃ n, assemblePath p frames = .ok n ∧
      ∃ h : ReadyToClose n p, z = closeRing n p h := by
  cases a : assemblePath p frames with
  | error e => simp [assembleRing,a,bind,Except.bind]
  | ok n =>
    cases c : closeChecked n p with
    | error e => simp [assembleRing,a,c,bind,Except.bind,Except.mapError,← checked_exact]
    | ok m => simp [assembleRing,a,c,bind,Except.bind,Except.mapError,← checked_exact]

/-- Every checked assembly returns the declared full ledger and preserves the
    open-path total. Both statements concern the same result. -/
theorem assembly_preserves_trace {s} {p : RingPlan} {frames : List (Network s)} {z : Network s}
    (ok : assembleRing p frames = .ok z) :
    z.owners = p.owners ∧ z.ledger = p.history ++ p.returning ∧
      ∃ n, assemblePath p frames = .ok n ∧ total z = total n := by
  obtain ⟨n,openPath,h,rfl⟩ := (assembly_exact ..).mp ok
  exact ⟨h.owners,(ordered_cycle h).2.2.1,n,openPath,total_conserved h⟩

def sumTotals {s} : List (Network s) → Int
  | [] => 0
  | n :: ns => total n + sumTotals ns

private theorem serial_total {s} (a b z : Network s) (m : Seam)
    (ok : glueChecked a b m = .ok z) : total z = total a + total b := by
  obtain h := (MatchedPortGluing.checked_success_iff a b m).mp ⟨z,ok⟩
  rw [MatchedPortGluing.checked_ready h] at ok
  cases ok
  exact MatchedPortGluing.total_conserved a b m h

private theorem extended_total {s} (legs : List Leg) (index : Nat)
    (n z : Network s) (rest : List (Network s))
    (ok : extendPath index n legs rest = .ok z) : total z = total n + sumTotals rest := by
  induction legs generalizing index n rest with
  | nil =>
    cases rest with
    | nil => simp [extendPath] at ok; cases ok; simp [sumTotals]
    | cons b bs => simp [extendPath] at ok
  | cons leg legs ih =>
    cases rest with
    | nil => simp [extendPath] at ok
    | cons b bs =>
      cases f : requireFrame index leg.target b with
      | error e => simp [extendPath,f,bind,Except.bind] at ok
      | ok u =>
        cases g : glueChecked n b leg.pairs with
        | error e => simp [extendPath,f,g,bind,Except.bind,Except.mapError] at ok
        | ok nb =>
          simp [extendPath,f,g,bind,Except.bind,Except.mapError] at ok
          rw [ih _ nb bs ok,serial_total n b nb leg.pairs g]
          simp [sumTotals,Int.add_assoc]

theorem ring_total_from_frames {s} {frames : List (Network s)} {p} {z : Network s}
    (ok : assembleRing p frames = .ok z) : total z = sumTotals frames := by
  obtain ⟨_,_,n,path,balance⟩ := assembly_preserves_trace ok
  rw [balance]
  cases frames with
  | nil => simp [assemblePath] at path
  | cons a rest =>
    cases f : requireFrame 0 p.anchor a with
    | error e => simp [assemblePath,f,bind,Except.bind] at path
    | ok u =>
      simp [assemblePath,f,bind,Except.bind] at path
      exact extended_total p.legs 1 a n rest path

end B6b.CyclicGluing

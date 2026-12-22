import Std

/- A fixed endomorphism is applied repeatedly. We compare the equivalence
   relations of the current values, not the numerical values themselves.
   The iteration depth and the order of the initial states are shared. -/
namespace Stabil

variable {X Y : Type} {f g : X → X} {k i j n : Nat} {x y : X}

def lauf (f : X → X) : Nat → X → X
  | 0, u => u
  | i+1, u => f (lauf f i u)

/-- This is the kernel relation on initial states. -/
def gleich (f : X → X) (i j : Nat) : Prop :=
  ∀ x y, lauf f i x = lauf f i y ↔ lauf f j x = lauf f j y

def stabil (f : X → X) (k : Nat) := gleich f k (k+1)

theorem rechts (f : X → X) (k : Nat) (x : X) :
    lauf f (k+1) x = lauf f k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

theorem addition (f : X → X) (i j : Nat) (x : X) :
    lauf f (i+j) x = lauf f j (lauf f i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

theorem erhalten (h : lauf f i x = lauf f i y) (n : Nat) :
    lauf f (i+n) x = lauf f (i+n) y := by
  rw [addition,addition,h]

theorem verschieben (h : gleich f i j) (n : Nat) : gleich f (n+i) (n+j) := by
  intro u v
  rw [addition,addition,addition,addition]
  exact h _ _

theorem naechste (h : stabil f k) : stabil f (k+1) := by
  intro u v
  have q := h (f u) (f v)
  rw [rechts f (k+1) u,rechts f (k+1) v,rechts f k u,rechts f k v]
  exact q

theorem weiter (h : stabil f k) (n : Nat) : stabil f (k+n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact naechste ih

theorem alleTiefen (h : stabil f k) (n : Nat) : gleich f k (k+n) := by
  induction n with
  | zero => exact fun _ _ => Iff.rfl
  | succ n ih =>
    intro u v
    exact (ih u v).trans (weiter h n u v)

theorem plateau (h : stabil f k) (i j : Nat) : gleich f (k+i) (k+j) :=
  fun u v => (alleTiefen h i u v).symm.trans (alleTiefen h j u v)

/-- Side labels s separate exactly the inputs not separated by the
    current output. The same label function can still be used later. -/
def ergaenzt (f : X → X) (k : Nat) (s : X → Y) : Prop :=
  ∀ u v, lauf f k u = lauf f k v → s u = s v → u = v

theorem gleicheZusaetze (h : stabil f k) (n : Nat) (s : X → Y) :
    ergaenzt f k s ↔ ergaenzt f (k+n) s :=
  ⟨fun a u v e => a u v ((alleTiefen h n u v).mpr e),
   fun a u v e => a u v ((alleTiefen h n u v).mp e)⟩

theorem gleicheBreiten (h : stabil f k) (n b : Nat) :
    (∃ s : X → Fin (2^b), ergaenzt f k s) ↔
      ∃ s : X → Fin (2^b), ergaenzt f (k+n) s :=
  ⟨fun ⟨s,a⟩ => ⟨s,(gleicheZusaetze h n s).mp a⟩,
   fun ⟨s,a⟩ => ⟨s,(gleicheZusaetze h n s).mpr a⟩⟩

section Kandidaten
variable [DecidableEq X]

def klasse (xs : List X) (f : X → X) (k : Nat) (wert : X) : List X :=
  xs.filter (fun u => decide (lauf f k u = wert))

theorem gehoert {xs : List X} :
    x ∈ klasse xs f k y ↔ x ∈ xs ∧ lauf f k x = y := by
  simp [klasse]

theorem gleicheListe (h : stabil f k) (n : Nat) (xs : List X) (x : X) :
    klasse xs f k (lauf f k x) = klasse xs f (k+n) (lauf f (k+n) x) := by
  apply List.filter_congr
  exact fun u _ => decide_eq_decide.mpr (alleTiefen h n u x)

theorem gleicherRang (h : stabil f k) (n : Nat) (xs : List X) (x : X) (r : Nat) :
    (klasse xs f k (lauf f k x)).get? r =
    (klasse xs f (k+n) (lauf f (k+n) x)).get? r := by
  rw [gleicheListe h n]

theorem gleicheZahl (h : stabil f k) (n : Nat) (xs : List X) (x : X) :
    (klasse xs f k (lauf f k x)).length =
    (klasse xs f (k+n) (lauf f (k+n) x)).length :=
  congrArg List.length (gleicheListe h n xs x)

end Kandidaten

def linksinvers (f g : X → X) : Prop := ∀ u, g (f u) = u
def bijektiv (f : X → X) : Prop := (∀ u v, f u = f v → u = v) ∧ (∀ v, ∃ u, f u = v)

theorem links (h : linksinvers f g) (k : Nat) : linksinvers (lauf f k) (lauf g k) := by
  intro u
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rechts g]
    change lauf g k (g (f (lauf f k u))) = u
    rw [h _]
    exact ih

theorem beidseitig (linksOk : linksinvers f g) (rechtsOk : linksinvers g f) (k : Nat) :
    linksinvers (lauf f k) (lauf g k) ∧ linksinvers (lauf g k) (lauf f k) :=
  ⟨links linksOk k,links rechtsOk k⟩

theorem injektiv (h : ∀ u v, f u = f v → u = v) (k : Nat) :
    ∀ x y, lauf f k x = lauf f k y → x = y := by
  intro x y
  induction k with
  | zero => exact id
  | succ k ih => exact fun e => ih (h _ _ e)

theorem surjektiv (h : ∀ v, ∃ u, f u = v) (k : Nat) : ∀ y, ∃ x, lauf f k x = y := by
  induction k with
  | zero => exact fun y => ⟨y,rfl⟩
  | succ k ih =>
    intro y
    obtain ⟨z,hz⟩ := h y
    obtain ⟨u,hu⟩ := ih z
    exact ⟨u,(congrArg f hu).trans hz⟩

theorem bijektion (h : bijektiv f) (k : Nat) : bijektiv (lauf f k) :=
  ⟨injektiv h.1 k,surjektiv h.2 k⟩

theorem periode (h : ∀ x, lauf f (k+1) x = x) :
    linksinvers f (lauf f k) ∧ linksinvers (lauf f k) f :=
  ⟨fun x => (rechts f k x).symm.trans (h x),h⟩

theorem vonAnfang (h : linksinvers f g) : stabil f 0 := by
  intro u v
  change u = v ↔ f u = f v
  exact ⟨congrArg f,fun e => (h u).symm.trans ((congrArg g e).trans (h v))⟩


section Differenz
variable {op : X → X → X} {null : X}

def differenz (op : X → X → X) (null : X) := ∀ u v, op u v = null ↔ u = v
def vertraeglich (f : X → X) (op : X → X → X) := ∀ u v, f (op u v) = op (f u) (f v)

theorem fest (hd : differenz op null) (hf : vertraeglich f op) : f null = null := by
  have e := hf null null
  rw [(hd null null).mpr rfl,(hd (f null) (f null)).mpr rfl] at e
  exact e

theorem festAlle (hd : differenz op null) (hf : vertraeglich f op) (k : Nat) :
    lauf f k null = null := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg f ih).trans (fest hd hf)

theorem linear (hf : vertraeglich f op) (k : Nat) : vertraeglich (lauf f k) op := by
  intro u v
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg f ih).trans (hf _ _)

theorem nulltest (hd : differenz op null) (hf : vertraeglich f op) (k : Nat) :
    lauf f k (op x y) = null ↔ lauf f k x = lauf f k y := by
  rw [linear hf k x y]
  exact hd _ _

theorem nullkern (hd : differenz op null) (hf : vertraeglich f op) :
    gleich f i j ↔ ∀ u, lauf f i u = null ↔ lauf f j u = null := by
  constructor
  · intro h u
    have e := h u null
    rwa [festAlle hd hf,festAlle hd hf] at e
  · intro h u v
    exact (nulltest hd hf i).symm.trans ((h (op u v)).trans (nulltest hd hf j))

variable [DecidableEq X]

theorem nullfolge (fix : f null = null) (xs : List X) (i : Nat) :
    (klasse xs f i null).Sublist (klasse xs f (i+1) null) := by
  let p := fun u => decide (lauf f i u = null)
  have filter : (klasse xs f (i+1) null).filter p = klasse xs f i null := by
    unfold klasse
    rw [List.filter_filter]
    apply List.filter_congr
    intro u _
    apply decide_eq_decide.mpr
    simp only [p,decide_eq_true_eq]
    exact ⟨And.left,fun e => ⟨e,(congrArg f e).trans fix⟩⟩
  rw [← filter]
  exact List.filter_sublist _

theorem nullzahl {xs : List X} (voll : ∀ u, u ∈ xs)
    (hd : differenz op null) (hf : vertraeglich f op) :
    stabil f k ↔ (klasse xs f k null).length = (klasse xs f (k+1) null).length := by
  constructor
  · intro h
    have e := gleicheZahl h 1 xs null
    rwa [festAlle hd hf,festAlle hd hf] at e
  · intro h
    have e := (nullfolge (fest hd hf) xs k).eq_of_length h
    apply (nullkern hd hf).mpr
    intro u
    have eq : u ∈ klasse xs f k null ↔ u ∈ klasse xs f (k+1) null := by rw [e]
    simpa only [gehoert,voll,true_and] using eq

end Differenz

def xorFeld (u v : Y → Bool) : Y → Bool := fun i => Bool.xor (u i) (v i)

theorem xorNull : differenz (xorFeld (Y:=Y)) (fun _ => false) := by
  intro u v
  constructor
  · intro h
    funext a
    have e : Bool.xor (u a) (v a) = false := congrFun h a
    exact (by decide : ∀ i j : Bool, Bool.xor i j = false → i = j) _ _ e
  · intro h
    subst v
    funext a
    exact (by decide : ∀ i : Bool, Bool.xor i i = false) (u a)

theorem xorKern {L : (Y → Bool) → (Y → Bool)} (hl : vertraeglich L xorFeld) :
    stabil L k ↔ ∀ u, lauf L k u = (fun _ => false) ↔ lauf L (k+1) u = (fun _ => false) :=
  nullkern xorNull hl


section Endlich
variable [DecidableEq X] {xs : List X}

/-- Keep the last representative of each observed class. -/
def vertreter (g : X → X) : List X → List X
  | [] => []
  | u::us => if g u ∈ us.map g then vertreter g us else u :: vertreter g us

theorem teilliste (g : X → X) (xs : List X) : (vertreter g xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons u us ih =>
    rw [vertreter]
    split
    · exact ih.cons _
    · exact ih.cons₂ _

theorem erfasst (g : X → X) (hx : x ∈ xs) :
    ∃ a ∈ vertreter g xs, g a = g x := by
  induction xs generalizing x with
  | nil => exact (List.not_mem_nil _ hx).elim
  | cons u us ih =>
    rw [vertreter]
    split
    · next hu =>
      rcases List.mem_cons.mp hx with rfl|q
      · obtain ⟨v,hv,eq⟩ := List.mem_map.mp hu
        obtain ⟨a,ha,e⟩ := ih hv
        exact ⟨a,ha,e.trans eq⟩
      · exact ih q
    · rcases List.mem_cons.mp hx with rfl|q
      · exact ⟨_,List.mem_cons.mpr (Or.inl rfl),rfl⟩
      · obtain ⟨a,ha,e⟩ := ih q
        exact ⟨a,List.mem_cons.mpr (Or.inr ha),e⟩

theorem einmal (hx : x ∈ vertreter g xs) (hy : y ∈ vertreter g xs) (e : g x = g y) :
    x = y := by
  induction xs with
  | nil => exact (List.not_mem_nil _ hx).elim
  | cons u us ih =>
    rw [vertreter] at hx hy
    by_cases h : g u ∈ us.map g
    · rw [if_pos h] at hx hy
      exact ih hx hy
    · rw [if_neg h] at hx hy
      rcases List.mem_cons.mp hx with ex|x1 <;> rcases List.mem_cons.mp hy with ey|y1
      · exact ex.trans ey.symm
      · subst x
        exact (h (List.mem_map.mpr ⟨y,(teilliste g us).subset y1,e.symm⟩)).elim
      · subst y
        exact (h (List.mem_map.mpr ⟨x,(teilliste g us).subset x1,e⟩)).elim
      · exact ih x1 y1

theorem verdichtung (f : X → X) (k : Nat) (xs : List X) :
    (vertreter (lauf f (k+1)) xs).Sublist (vertreter (lauf f k) xs) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons u us ih =>
    rw [vertreter,vertreter]
    by_cases h : lauf f k u ∈ us.map (lauf f k)
    · obtain ⟨v,hv,e⟩ := List.mem_map.mp h
      have hnext : lauf f (k+1) u ∈ us.map (lauf f (k+1)) := List.mem_map.mpr ⟨v,hv,congrArg f e⟩
      rw [if_pos h,if_pos hnext]
      exact ih
    · rw [if_neg h]
      split
      · exact ih.cons _
      · exact ih.cons₂ _

theorem zaehltest (voll : ∀ u, u ∈ xs)
    (h : (vertreter (lauf f (k+1)) xs).length = (vertreter (lauf f k) xs).length) :
    stabil f k := by
  have eq := (verdichtung f k xs).eq_of_length h
  intro u v
  constructor
  · exact congrArg f
  · intro e
    obtain ⟨a,ha,ea⟩ := erfasst (lauf f k) (voll u)
    obtain ⟨b,hb,eb⟩ := erfasst (lauf f k) (voll v)
    rw [← eq] at ha hb
    have same := einmal ha hb ((congrArg f ea).trans (e.trans (congrArg f eb.symm)))
    exact ea.symm.trans ((congrArg (lauf f k) same).trans eb)

theorem hoechstens (voll : ∀ u, u ∈ xs) (start : X)
    (budget : (vertreter (lauf f k) xs).length ≤ n+1) : stabil f (k+n) := by
  induction n generalizing k with
  | zero =>
    have le := (verdichtung f k xs).length_le
    obtain ⟨u,hu,_⟩ := erfasst (lauf f (k+1)) (voll start)
    have pos := List.length_pos_of_mem hu
    exact zaehltest (k:=k) voll (by omega)
  | succ n ih =>
    have le := (verdichtung f k xs).length_le
    by_cases h : (vertreter (lauf f (k+1)) xs).length = (vertreter (lauf f k) xs).length
    · exact weiter (zaehltest voll h) _
    · rw [show k+n.succ = (k+1)+n by omega]
      exact ih (k:=k+1) (by omega)

theorem endlich (f : X → X) (voll : ∀ u, u ∈ xs) (start : X) :
    stabil f (xs.length-1) := by
  have le := (teilliste (lauf f 0) xs).length_le
  have pos := List.length_pos_of_mem (voll start)
  have st := hoechstens (k:=0) (n:=xs.length-1) (f:=f) voll start (by omega)
  rwa [Nat.zero_add] at st

end Endlich
end Stabil

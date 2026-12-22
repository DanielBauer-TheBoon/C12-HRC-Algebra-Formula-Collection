import Bit

/- XOR-Folgen auf endlichen Bitwörtern. Die Zahl der Stellen ist für
   diese Aussagen beliebig. Der Katalog wird über das Prädikat A gebunden. -/
namespace Folge

theorem assoziativ (a b c : Nat) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl
theorem tausch (a b : Nat) : a ^^^ b = b ^^^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem leer (a : Nat) : 0 ^^^ a = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor,Nat.zero_testBit]
  cases a.testBit i <;> rfl
theorem doppelt (a : Nat) : a ^^^ a = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor,Nat.zero_testBit]
  cases a.testBit i <;> rfl

def wert : List Nat → Nat
  | [] => 0
  | x :: r => x ^^^ wert r

theorem kette (l r : List Nat) : wert (l ++ r) = wert l ^^^ wert r := by
  induction l with
  | nil => exact (leer _).symm
  | cons a l ih => rw [List.cons_append,wert,wert,ih,assoziativ]
theorem einzel (a : Nat) : wert [a] = a := by
  rw [wert,wert,tausch,leer]

inductive Ordnung : List Nat → List Nat → Prop
  | gleich (l) : Ordnung l l
  | schritt (l a b r) : Ordnung (l ++ a :: b :: r) (l ++ b :: a :: r)
  | kette {l m r} : Ordnung l m → Ordnung m r → Ordnung l r

theorem umordnen {l r : List Nat} (h : Ordnung l r) : wert l = wert r := by
  induction h with
  | gleich => rfl
  | schritt l a b r =>
    rw [kette,kette,wert,wert,wert,wert,← assoziativ a,tausch a b,assoziativ b]
  | kette _ _ ih ig => exact ih.trans ig

inductive Baum
  | blatt (w : Nat)
  | paar (l r : Baum)
  deriving DecidableEq

def folge : Baum → List Nat
  | .blatt a => [a]
  | .paar l r => folge l ++ folge r
def ausgabe : Baum → Nat
  | .blatt a => a
  | .paar l r => ausgabe l ^^^ ausgabe r

theorem ausklammern (t : Baum) : ausgabe t = wert (folge t) := by
  induction t with
  | blatt x => exact (einzel x).symm
  | paar l r il ir => rw [ausgabe,folge,kette,il,ir]
theorem gleicherWert {u v : Baum} (h : Ordnung (folge u) (folge v)) :
    ausgabe u = ausgabe v := by rw [ausklammern,ausklammern,umordnen h]

def erlaubt (A : Nat → Prop) (l : List Nat) := ∀ a ∈ l, A a
def kurz (A : Nat → Prop) (l : List Nat) :=
  erlaubt A l ∧ ∀ r, erlaubt A r → wert r = wert l → l.length ≤ r.length

variable {A : Nat → Prop} {l : List Nat} {a : Nat}
theorem rest (h : kurz A (a::l)) : kurz A l := by
  refine ⟨fun x u => h.1 x (List.mem_cons.mpr (Or.inr u)),?_⟩
  intro r hr eq
  have g : erlaubt A (a::r) := by
    intro x hx
    rcases List.mem_cons.mp hx with e|e
    · exact h.1 x (List.mem_cons.mpr (Or.inl e))
    · exact hr _ e
  exact Nat.le_of_succ_le_succ (h.2 _ g (by rw [wert,wert,eq]))

theorem ohneNull (h : kurz A l) : 0 ∉ l := by
  intro p
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp p
  have g : erlaubt A (u ++ v) := by
    intro x e
    apply h.1
    rcases List.mem_append.mp e with m|m
    · exact List.mem_append.mpr (Or.inl m)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr m)))
  have q := h.2 _ g (by rw [kette,kette,wert,leer])
  simp only [List.length_append,List.length_cons] at q
  omega

theorem keineKopie (h : kurz A (a::l)) : a ∉ l := by
  intro p
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp p
  have g : erlaubt A (u ++ v) := by
    intro x e
    apply h.1
    apply List.mem_cons.mpr
    apply Or.inr
    rcases List.mem_append.mp e with m|m
    · exact List.mem_append.mpr (Or.inl m)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr m)))
  have q := h.2 _ g (by
    rw [kette,wert,kette,wert,← assoziativ a,tausch a (wert u),assoziativ,
      ← assoziativ a a,doppelt,leer])
  simp only [List.length_append,List.length_cons] at q
  omega

theorem ohneWiederholung (h : kurz A l) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x r ih => exact List.nodup_cons.mpr ⟨keineKopie h,ih (rest h)⟩

theorem paarMinimal (a b : Nat) (p : A a) (q : A b)
    (u : a ^^^ b ≠ 0) (v : ¬ A (a ^^^ b)) : kurz A [a,b] := by
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|e
    · exact p
    rcases List.mem_cons.mp e with rfl|e
    · exact q
    · exact (List.not_mem_nil _ e).elim
  · intro r hr e
    rw [wert,einzel] at e
    match r with
    | [] => exact (u e.symm).elim
    | [c] =>
      rw [einzel] at e
      exact (v (e ▸ hr c (by simp))).elim
    | _::_::_ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem doppelteHerkunft :
    wert [0x000F,0x0330] = 0x033F ∧ wert [0x0CC0,0x0FFF] = 0x033F ∧
    0x000F ∉ ([0x0CC0,0x0FFF] : List Nat) := by decide

theorem beideMinimal (p : A 0x000F) (q : A 0x0330) (r : A 0x0CC0) (s : A 0x0FFF)
    (v : ¬ A 0x033F) : kurz A [0x000F,0x0330] ∧ kurz A [0x0CC0,0x0FFF] :=
  ⟨paarMinimal _ _ p q (by decide) v, paarMinimal _ _ r s (by decide) v⟩

abbrev Positionen := Fin 3 × Fin 3 × Fin 3
def perm (n : Fin 6) : Positionen :=
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)][n.val]!
def plan (j : Fin 12) : Bool × Positionen :=
  (j.val % 2 = 1, perm ⟨j.val / 2,by have q := j.isLt; omega⟩)
def baue (x : Fin 3 → Nat) (k : Bool × Positionen) : Baum :=
  let a := Baum.blatt (x k.2.1)
  let b := Baum.blatt (x k.2.2.1)
  let c := Baum.blatt (x k.2.2.2)
  if k.1 then .paar a (.paar b c) else .paar (.paar a b) c
theorem sechs :
    (∀ i j : Fin 6, perm i = perm j → i = j) ∧
    ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (a,b,c) = perm 0 ∨ (a,b,c) = perm 1 ∨ (a,b,c) = perm 2 ∨
      (a,b,c) = perm 3 ∨ (a,b,c) = perm 4 ∨ (a,b,c) = perm 5 := by decide
theorem zwoelf :
    (∀ i j : Fin 12, plan i = plan j → i = j) ∧
    ∀ b : Bool, ∀ i : Fin 6, plan ⟨(if b then 1 else 0)+2*i.val,by
      have q := i.isLt
      split <;> omega⟩ = (b,perm i) := by decide

theorem syntaktisch (x : Fin 3 → Nat) (verschieden : ∀ i j, x i = x j → i = j)
    (u v : Bool × Positionen) (h : baue x u = baue x v) : u = v := by
  rcases u with ⟨b,i,j,k⟩
  rcases v with ⟨c,l,m,n⟩
  cases b <;> cases c <;> simp [baue] at h
  · obtain ⟨⟨a,b⟩,c⟩ := h
    rw [verschieden _ _ a,verschieden _ _ b,verschieden _ _ c]
  · obtain ⟨a,b,c⟩ := h
    rw [verschieden _ _ a,verschieden _ _ b,verschieden _ _ c]

theorem linksOderRechts (x : Fin 3 → Nat) (b : Bool) (a c d : Fin 3) :
    ausgabe (baue x (b,a,c,d)) = x a ^^^ (x c ^^^ x d) := by
  cases b
  · exact assoziativ _ _ _
  · rfl

theorem alleGleich (x : Fin 3 → Nat) (j : Fin 12) :
    ausgabe (baue x (plan j)) = x 0 ^^^ (x 1 ^^^ x 2) := by
  have allgemein : ∀ i : Fin 6, ∀ b : Bool,
      ausgabe (baue x (b,perm i)) = x 0 ^^^ (x 1 ^^^ x 2) := by
    intro i b
    have t : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
    rcases t i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact linksOderRechts x b 0 1 2
    · rw [show perm 1 = (0,2,1) by rfl,linksOderRechts,tausch (x 2) (x 1)]
    · rw [show perm 2 = (1,0,2) by rfl,linksOderRechts,← assoziativ,
        tausch (x 1) (x 0),assoziativ]
    · rw [show perm 3 = (1,2,0) by rfl,linksOderRechts,← assoziativ,tausch]
    · rw [show perm 4 = (2,0,1) by rfl,linksOderRechts,tausch,assoziativ]
    · rw [show perm 5 = (2,1,0) by rfl,linksOderRechts,tausch (x 1) (x 0),
        tausch (x 2),assoziativ]
  exact allgemein ⟨j.val / 2,by have q := j.isLt; omega⟩ (j.val % 2 = 1)

theorem vierBits (x : Fin 3 → Nat) (verschieden : ∀ i j, x i = x j → i = j)
    {b : Nat} (tag : Baum → Fin (2^b)) (lesen : Nat → Fin (2^b) → Baum)
    (ok : ∀ i, let t := baue x (plan i)
               lesen (ausgabe t) (tag t) = t) : 4 ≤ b := by
  have q : 12 ≤ 2^b := by
    apply Bit.kapazitaet (fun i => tag (baue x (plan i)))
    intro i j e
    apply zwoelf.1
    apply syntaktisch x verschieden
    have a := ok i
    have c := ok j
    dsimp only at a c
    rw [alleGleich,e] at a
    rw [alleGleich] at c
    exact a.symm.trans c
  by_cases a : b ≤ 3
  · have w : 2^b ≤ 8 := Nat.pow_le_pow_right (by decide) a
    omega
  · omega

def schleife (a : Nat) (l : List Nat) : Nat → List Nat
  | 0 => l
  | n+1 => a :: a :: schleife a l n
theorem schleifenwert (a : Nat) (l : List Nat) (n : Nat) :
    wert (schleife a l n) = wert l ∧
    (schleife a l n).length = l.length + 2*n := by
  induction n with
  | zero => simp [schleife]
  | succ n ih =>
    rw [schleife,wert,wert,← assoziativ,doppelt,leer,ih.1,
      List.length_cons,List.length_cons,ih.2]
    exact ⟨rfl,by omega⟩

theorem unbeschraenkt (a : Nat) (l : List Nat) (b : Nat)
    (tag : List Nat → Fin (2^b)) (lesen : Nat → Fin (2^b) → List Nat) :
    ¬ ∀ n : Nat, let r := schleife a l n
                 lesen (wert r) (tag r) = r := by
  intro ok
  have g : 2^b + 1 ≤ 2^b := by
    apply Bit.kapazitaet (fun i => tag (schleife a l i.val))
    intro i j e
    have p := ok i.val
    have q := ok j.val
    dsimp only at p q
    rw [(schleifenwert _ _ _).1,e] at p
    rw [(schleifenwert _ _ _).1] at q
    have r := congrArg List.length (p.symm.trans q)
    rw [(schleifenwert _ _ _).2,(schleifenwert _ _ _).2] at r
    apply Fin.ext
    omega
  exact Nat.not_succ_le_self _ g
























end Folge

import Rang

/- A and B may already be whole observation traces. The list xs fixes the
   domain and ordering of the permitted starts. A rank may depend on the
   observed class. The third reading has no access to the first two unless
   the encoder's type explicitly includes them. -/
namespace Rest

variable {X Y Z W : Type} {xs : List X} {x : X} {f : X → Y} {g : X → Z}
  {y : Y} {z : Z} {b : Nat}

def paar (f : X → Y) (g : X → Z) (x : X) := (f x,g x)

def trennt (xs : List X) (f : X → Y) : Prop :=
  ∀ u ∈ xs, ∀ v ∈ xs, f u = f v → u = v

def lesbar (xs : List X) (f : X → Y) : Prop :=
  ∃ lesen : Y → Option X, ∀ u ∈ xs, lesen (f u) = some u

def ergaenzt (xs : List X) (f : X → Y) (g : X → Z) : Prop :=
  ∀ u ∈ xs, ∀ v ∈ xs, f u = f v → u ≠ v → g u ≠ g v

theorem rueckTrennt (h : lesbar xs f) : trennt xs f := by
  obtain ⟨d,r⟩ := h
  intro u hu v hv e
  exact Option.some.inj ((r u hu).symm.trans ((congrArg d e).trans (r v hv)))

theorem paarTrennt [DecidableEq X] : trennt xs (paar f g) ↔ ergaenzt xs f g := by
  constructor
  · intro h u hu v hv e ne w
    exact ne (h u hu v hv (Prod.ext e w))
  · intro h u hu v hv e
    by_cases q : u = v
    · exact q
    · exact (h u hu v hv (congrArg Prod.fst e) q (congrArg Prod.snd e)).elim

theorem keinErsatz (u v : X) (hu : u ∈ xs) (hv : v ∈ xs)
    (gleich : f u = f v) (anders : u ≠ v) (ableiten : Y → Z) :
    ¬ lesbar xs (paar f (ableiten ∘ f)) := by
  intro h
  exact anders (rueckTrennt h u hu v hv (Prod.ext gleich (congrArg ableiten gleich)))

/-- The bit length of n - 1, with zero bits at n = 0 or n = 1. -/
def bits (n : Nat) : Nat := if n ≤ 1 then 0 else (n-1).log2 + 1

theorem bitsLe {n : Nat} : bits n ≤ b ↔ n ≤ 2^b := by
  unfold bits
  split
  · next le =>
    exact ⟨fun _ => Nat.le_trans le (Nat.two_pow_pos b),fun _ => Nat.zero_le _⟩
  · next lt =>
    have gt : 1 < n := Nat.lt_of_not_ge lt
    have nz : n-1 ≠ 0 := Nat.sub_ne_zero_of_lt gt
    change (n-1).log2 < b ↔ _
    rw [Nat.log2_lt nz]
    change n-1+1 ≤ 2^b ↔ n ≤ 2^b
    rw [Nat.sub_add_cancel (Nat.le_of_lt gt)]

section Klassen
variable [DecidableEq Y]

def klasse (xs : List X) (f : X → Y) (y : Y) : List X :=
  xs.filter (fun u => decide (f u = y))

theorem gehoert : x ∈ klasse xs f y ↔ x ∈ xs ∧ f x = y := by
  simp [klasse]

theorem eindeutig (h : xs.Nodup) : (klasse xs f y).Nodup :=
  List.Pairwise.filter _ h

theorem klassenschnitt [DecidableEq Z] :
    klasse xs (paar f g) (y,z) = klasse (klasse xs f y) g z := by
  unfold klasse
  rw [List.filter_filter]
  apply congrArg (fun p => xs.filter p)
  funext u
  simp [paar,and_comm]

theorem verfeinerung [DecidableEq Z] :
    (klasse xs (paar f g) (y,z)).length ≤ (klasse xs f y).length := by
  rw [klassenschnitt]
  exact List.length_filter_le _ _

theorem lesbarGenau : lesbar xs f ↔ trennt xs f := by
  refine ⟨rueckTrennt,?_⟩
  intro h
  refine ⟨fun a => (klasse xs f a).head?,?_⟩
  intro u hu
  have hm : u ∈ klasse xs f (f u) := gehoert.mpr ⟨hu,rfl⟩
  have eindeutigHier : ∀ v ∈ klasse xs f (f u), v = u := by
    intro v hv
    obtain ⟨hx,hy⟩ := gehoert.mp hv
    exact h v hx u hu hy
  dsimp only
  cases e : klasse xs f (f u) with
  | nil => rw [e] at hm; exact (List.not_mem_nil _ hm).elim
  | cons v l =>
    rw [e] at eindeutigHier
    exact congrArg some (eindeutigHier v (List.mem_cons.mpr (Or.inl rfl)))

theorem dritte [DecidableEq X] [DecidableEq Z] [DecidableEq W] (c : X → W) :
    lesbar xs (paar (paar f g) c) ↔
      ∀ u ∈ xs, ∀ v ∈ xs, f u = f v → g u = g v → u ≠ v → c u ≠ c v := by
  rw [lesbarGenau,paarTrennt]
  constructor
  · intro h u hu v hv hf hg
    exact h u hu v hv (Prod.ext hf hg)
  · intro h u hu v hv eq
    exact h u hu v hv (congrArg Prod.fst eq) (congrArg Prod.snd eq)

/-- Compute a finite maximum, including the empty-domain convention. -/
def maximum (s : X → Nat) : List X → Nat
  | [] => 0
  | u::us => max (s u) (maximum s us)

theorem maximumLe (s : X → Nat) {m : Nat} :
    maximum s xs ≤ m ↔ ∀ u ∈ xs, s u ≤ m := by
  induction xs with
  | nil => simp [maximum]
  | cons a l ih => simp [maximum,Nat.max_le,ih]

def groesste (xs : List X) (f : X → Y) : Nat :=
  maximum (fun u => (klasse xs f (f u)).length) xs

theorem obergrenze {m : Nat} :
    groesste xs f ≤ m ↔ ∀ a, (klasse xs f a).length ≤ m := by
  unfold groesste
  rw [maximumLe]
  constructor
  · intro h a
    by_cases le : (klasse xs f a).length ≤ m
    · exact le
    · have hp := Nat.lt_of_le_of_lt (Nat.zero_le m) (Nat.lt_of_not_ge le)
      obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp hp
      obtain ⟨hx,hy⟩ := gehoert.mp hu
      exact hy ▸ h u hx
  · exact fun h u _ => h (f u)

theorem keinWachstum [DecidableEq Z] :
    groesste xs (paar f g) ≤ groesste xs f := by
  apply obergrenze.mpr
  rintro ⟨a,c⟩
  exact Nat.le_trans verfeinerung (obergrenze.mp (Nat.le_refl (groesste xs f)) a)

def machbar (xs : List X) (f : X → Y) (b : Nat) : Prop :=
  ∃ code : X → Fin (2^b), ∃ lesen : Y → Fin (2^b) → Option X,
    ∀ u ∈ xs, lesen (f u) (code u) = some u

omit [DecidableEq Y] in
theorem ohneZusatz : machbar xs f 0 ↔ lesbar xs f := by
  constructor
  · rintro ⟨k,d,ok⟩
    refine ⟨fun a => d a ⟨0,Nat.two_pow_pos 0⟩,?_⟩
    intro u hu
    have e : k u = ⟨0,Nat.two_pow_pos 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (k u).isLt))
    rw [← e]
    exact ok u hu
  · rintro ⟨d,ok⟩
    exact ⟨fun _ => ⟨0,Nat.two_pow_pos 0⟩,fun a _ => d a,ok⟩

section Breite
variable [DecidableEq X]

theorem rangGenau (h : xs.Nodup) : machbar xs f b ↔ groesste xs f ≤ 2^b := by
  rw [obergrenze,← Rang.proEndwert f (klasse xs f) (fun _ => eindeutig h)
    (fun _ _ hm => (gehoert.mp hm).2)]
  constructor
  · rintro ⟨k,d,ok⟩
    exact ⟨k,d,fun _ u hu => ok u (gehoert.mp hu).1⟩
  · rintro ⟨k,d,ok⟩
    exact ⟨k,d,fun u hu => ok (f u) u (gehoert.mpr ⟨hu,rfl⟩)⟩

theorem festeBreite (h : xs.Nodup) :
    machbar xs f b ↔ bits (groesste xs f) ≤ b := by
  rw [rangGenau h,bitsLe]

theorem lokal (h : xs.Nodup) (a : Y) :
    (∃ code : X → Fin (2^b), ∃ lesen : Fin (2^b) → Option X,
      ∀ u ∈ klasse xs f a, lesen (code u) = some u) ↔
      bits (klasse xs f a).length ≤ b := by
  rw [Rang.listeGenau (eindeutig h),bitsLe]

theorem minimum (h : xs.Nodup) (unten : 2^b < groesste xs f)
    (oben : groesste xs f ≤ 2^(b+1)) :
    machbar xs f (b+1) ∧ ∀ k, k < b+1 → ¬ machbar xs f k := by
  refine ⟨(rangGenau h).mpr oben,?_⟩
  intro k hk hkann
  exact Nat.not_lt_of_ge (Nat.le_trans ((rangGenau h).mp hkann)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ hk))) unten

theorem keineMehrkosten [DecidableEq Z] (h : xs.Nodup) (ok : machbar xs f b) :
    machbar xs (paar f g) b :=
  (rangGenau h).mpr (Nat.le_trans keinWachstum ((rangGenau h).mp ok))

/-- The extra observation supplies the distinction. Its conditional encoder
    has access to both the previous observations and the extra one. -/
def bedingt (xs : List X) (f : X → Y) (g : X → Z) (b : Nat) : Prop :=
  ∃ code : Y → Z → Fin (2^b), ∃ lesen : Y → Fin (2^b) → Option X,
    ∀ u ∈ xs, lesen (f u) (code (f u) (g u)) = some u

theorem bedingtGenau [DecidableEq Z] (h : xs.Nodup) :
    bedingt xs f g b ↔ ergaenzt xs f g ∧ groesste xs f ≤ 2^b := by
  constructor
  · rintro ⟨k,d,ok⟩
    have combined : lesbar xs (paar f g) :=
      ⟨fun p => d p.1 (k p.1 p.2),ok⟩
    exact ⟨paarTrennt.mp (rueckTrennt combined),
      (rangGenau h).mp ⟨fun u => k (f u) (g u),d,ok⟩⟩
  · rintro ⟨gut,platz⟩
    obtain ⟨r,rr⟩ := lesbarGenau.mpr (paarTrennt.mpr gut)
    obtain ⟨k,d,ok⟩ := (rangGenau h).mpr platz
    refine ⟨fun a c => ((r (a,c)).map k).getD ⟨0,Nat.two_pow_pos b⟩,d,?_⟩
    intro u hu
    have e : r (f u,g u) = some u := rr u hu
    dsimp only
    rw [e]
    exact ok u hu

end Breite
end Klassen
/-- A more restrictive encoder has only the extra observation. -/
def getrennt (xs : List X) (f : X → Y) (g : X → Z) (b : Nat) : Prop :=
  ∃ code : Z → Fin (2^b), ∃ lesen : Y → Fin (2^b) → Option X,
    ∀ u ∈ xs, lesen (f u) (code (g u)) = some u

theorem getrenntGenau [DecidableEq X] [DecidableEq Y] :
    getrennt xs f g b ↔ ∃ k : Z → Fin (2^b), ergaenzt xs f (k ∘ g) := by
  constructor
  · rintro ⟨k,d,ok⟩
    exact ⟨k,paarTrennt.mp (rueckTrennt ⟨fun p => d p.1 p.2,ok⟩)⟩
  · rintro ⟨k,h⟩
    obtain ⟨d,ok⟩ := lesbarGenau.mpr (paarTrennt.mpr h)
    exact ⟨k,fun a c => d (a,c),ok⟩

theorem gemeinsamEinfacher (h : getrennt xs f g b) : bedingt xs f g b := by
  obtain ⟨k,d,r⟩ := h
  exact ⟨fun _ => k,d,r⟩

/- For each of three pair labels, two of the three symbols of the third
   observation occur together. Each pair of symbols must be distinguished
   somewhere. With the label available, a single local bit always suffices. -/
def sechs : List Nat := [0,1,2,3,4,5]
def basis (u : Nat) := u/2
def zeichen (u : Nat) := (basis u + u%2)%3

theorem lokalEinBit : bedingt sechs basis zeichen 1 ∧ ¬ bedingt sechs basis zeichen 0 := by
  have nd : sechs.Nodup := by simp [sechs,List.nodup_cons]
  have ok : ergaenzt sechs basis zeichen := by
    unfold ergaenzt
    simp only [sechs,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    repeat' apply And.intro
    all_goals decide
  rw [bedingtGenau nd,bedingtGenau nd]
  exact ⟨⟨ok,by decide⟩,fun h => (by decide : ¬ groesste sechs basis ≤ 2^0) h.2⟩

theorem getrenntZweiBit : getrennt sechs basis zeichen 2 ∧ ¬ getrennt sechs basis zeichen 1 := by
  rw [getrenntGenau,getrenntGenau]
  constructor
  · refine ⟨fun a => ⟨a%4,Nat.mod_lt _ (by decide)⟩,?_⟩
    unfold ergaenzt
    simp only [sechs,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    repeat' apply And.intro
    all_goals decide
  · rintro ⟨k,h⟩
    have e01 : k 0 ≠ k 1 := h 0 (by decide) 1 (by decide) rfl (by decide)
    have e12 : k 1 ≠ k 2 := h 2 (by decide) 3 (by decide) rfl (by decide)
    have e20 : k 2 ≠ k 0 := h 4 (by decide) 5 (by decide) rfl (by decide)
    exact (by decide : ∀ i j k : Fin (2^1), i ≠ j → j ≠ k → k ≠ i → False)
      (k 0) (k 1) (k 2) e01 e12 e20


/- Concrete six-reading example on 16-bit starts, position zero on the left.
   S12 is represented by (number of ones, sum of their positions). These
   integers determine and are determined by the two scaled moments. -/
def m48 (u : Nat) : Nat :=
  (u >>> 4) ^^^ ((u &&& 4095) <<< 4) ^^^ ((u &&& 0xcccc) >>> 2) ^^^
  ((u &&& 0x3333) <<< 2) ^^^ ((u &&& 0xaaaa) >>> 1) ^^^ ((u &&& 0x5555) <<< 1)

def s12 (u : Nat) : Nat × Nat :=
  (List.range 16).foldl (fun p i =>
    let w := (u >>> (15-i)) % 2
    (p.1+w,p.2+i*w)) (0,0)

def grundspur (u : Nat) : Nat → List ((Nat × Nat) × Nat)
  | 0 => []
  | n+1 => (s12 u,u%12) :: grundspur (m48 u) n

def parspur (u : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (((u >>> 15) ^^^ (u >>> 14) ^^^ (u >>> 13)) % 2) * 2^n + parspur (m48 u) n

def s12m06 (u : Nat) := grundspur u 6
def m31 (u : Nat) := parspur u 6

def zeuge (u v p q : Nat) : Prop :=
  u < 65536 ∧ v < 65536 ∧ u ≠ v ∧ s12m06 u = s12m06 v ∧ m31 u = p ∧ m31 v = q

theorem konflikt {u v p q : Nat} {k : Nat → Fin (2^b)}
    {d : List ((Nat × Nat) × Nat) → Fin (2^b) → Option Nat}
    (ok : ∀ x ∈ List.range 65536, d (s12m06 x) (k (m31 x)) = some x)
    (h : zeuge u v p q) : k p ≠ k q := by
  obtain ⟨hl,hr,ne,gleich,hp,hq⟩ := h
  intro eq
  have a := ok u (List.mem_range.mpr hl)
  have c := ok v (List.mem_range.mpr hr)
  rw [gleich,hp,eq,← hq] at a
  exact ne (Option.some.inj (a.symm.trans c))

theorem vierKennungen (h : getrennt (List.range 65536) s12m06 m31 b) : 2 ≤ b := by
  obtain ⟨k,d,ok⟩ := h
  have h01 : k 0 ≠ k 54 := konflikt ok (u:=0x106B) (v:=0x2097) (by unfold zeuge; decide)
  have h02 : k 0 ≠ k 27 := konflikt ok (u:=0x7B1B) (v:=0xB727) (by unfold zeuge; decide)
  have h03 : k 0 ≠ k 45 := konflikt ok (u:=0x67BF) (v:=0x9B7F) (by unfold zeuge; decide)
  have h12 : k 54 ≠ k 27 := konflikt ok (u:=0x9840) (v:=0x6480) (by unfold zeuge; decide)
  have h13 : k 54 ≠ k 45 := konflikt ok (u:=0x4728) (v:=0x8B14) (by unfold zeuge; decide)
  have h23 : k 27 ≠ k 45 := konflikt ok (u:=0x1F9B) (v:=0x2F67) (by unfold zeuge; decide)
  have vier : ∀ i j k l : Fin (2^b), i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      k ≠ l → 4 ≤ 2^b := by
    intro i j k l e01 e02 e03 e12 e13 e23
    omega
  have platz := vier _ _ _ _ h01 h02 h03 h12 h13 h23
  by_cases hb : b ≤ 1
  · have klein := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    omega
  · exact Nat.lt_of_not_ge hb

/- Allein.py verifies exhaustiveness over the full 16-bit domain.
   Here the kernel checks both first bits on all listed pairs. -/
def doppel : List (Nat × Nat) :=
  [(0x1068,0x2094),(0x106B,0x2097),(0x1F98,0x2F64),(0x1F9B,0x2F67),
   (0x442B,0x8817),(0x4728,0x8B14),(0x48D8,0x84E4),(0x4BDB,0x87E7),
   (0x6480,0x9840),(0x64BF,0x987F),(0x6780,0x9B40),(0x67BF,0x9B7F),
   (0x684F,0x948F),(0x6870,0x94B0),(0x6B4F,0x978F),(0x6B70,0x97B0),
   (0x74EB,0xB8D7),(0x77E8,0xBBD4),(0x7818,0xB424),(0x7B1B,0xB727),
   (0xD098,0xE064),(0xD09B,0xE067),(0xDF68,0xEF94),(0xDF6B,0xEF97)]

def ersteZwei (p : Nat) : Fin (2^2) := ⟨(p/16)%4,Nat.mod_lt _ (by decide)⟩

theorem direkt : ∀ e ∈ doppel, ersteZwei (m31 e.1) ≠ ersteZwei (m31 e.2) := by
  have a : doppel.all (fun e => decide (ersteZwei (m31 e.1) ≠ ersteZwei (m31 e.2))) = true := by decide
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp a e he)

theorem zweiGenuegen (voll : ∀ u v : Nat, u < 65536 → v < 65536 → u < v →
    s12m06 u = s12m06 v → (u,v) ∈ doppel) :
    getrennt (List.range 65536) s12m06 m31 2 := by
  apply getrenntGenau.mpr
  refine ⟨ersteZwei,?_⟩
  intro u hu v hv e ne
  have a := List.mem_range.mp hu
  have c := List.mem_range.mp hv
  change ersteZwei (m31 u) ≠ ersteZwei (m31 v)
  by_cases lt : u < v
  · exact direkt (u,v) (voll u v a c lt e)
  · exact Ne.symm (direkt (v,u) (voll v u c a (by omega) e.symm))

end Rest

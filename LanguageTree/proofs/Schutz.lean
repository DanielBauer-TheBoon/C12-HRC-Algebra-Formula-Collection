import Std

/- One received position is either observed (some) or a known erasure (none).
   Only equal lengths are compared. Errors count substitutions on observed
   positions. Symbols may be individual bits or fixed agreed blocks. -/
namespace Schutz

variable {X A : Type} {u v : A} {w z : List A} {r : List (Option A)}
  {a b e s d n : Nat} {xs : List X} {c : X → List A}

def luecken : List (Option A) → Nat
  | [] => 0
  | none::rs => luecken rs + 1
  | some _::rs => luecken rs

variable [DecidableEq A]

def anders (u v : A) : Nat := if u = v then 0 else 1

def abstand : List A → List A → Nat
  | u::us,v::vs => anders u v + abstand us vs
  | _,_ => 0

def fehler : List A → List (Option A) → Nat
  | _::us,none::rs => fehler us rs
  | u::us,some v::rs => anders u v + fehler us rs
  | _,_ => 0

def passt (w : List A) (r : List (Option A)) (e s : Nat) : Prop :=
  w.length = r.length ∧ luecken r ≤ s ∧ fehler w r ≤ e

instance (w : List A) (r : List (Option A)) (e s : Nat) :
    Decidable (passt w r e s) := by unfold passt; infer_instance

def gemeinsam (w z : List A) (a b s : Nat) : Prop :=
  ∃ r, passt w r a s ∧ passt z r b s

theorem gleichNull (u : A) : anders u u = 0 := if_pos rfl

theorem dreieck (u v p : A) : anders u v ≤ anders u p + anders v p := by
  by_cases hu : u = p
  · subst u
    by_cases hv : v = p
    · subst v; simp [anders]
    · simp [anders,hv,Ne.symm hv]
  · unfold anders
    rw [if_neg hu]
    split <;> omega

theorem deckung (hw : w.length = r.length) (hz : z.length = r.length) :
    abstand w z ≤ fehler w r + fehler z r + luecken r := by
  induction r generalizing w z with
  | nil => cases w <;> cases z <;> simp [fehler,abstand,luecken] at *
  | cons p rs ih =>
    cases w with
    | nil => simp at hw
    | cons u us =>
      cases z with
      | nil => simp at hz
      | cons v vs =>
        simp only [List.length_cons,Nat.succ.injEq] at hw hz
        have h := ih hw hz
        cases p with
        | none =>
          simp only [abstand,fehler,luecken]
          have le : anders u v ≤ 1 := by unfold anders; split <;> decide
          omega
        | some t =>
          simp only [abstand,fehler,luecken]
          have le := dreieck u v t
          omega

theorem notwendig (h : gemeinsam w z a b s) : abstand w z ≤ a+b+s := by
  obtain ⟨r,⟨hw,hl,ha⟩,hz,_,hb⟩ := h
  exact Nat.le_trans (deckung hw hz) (Nat.add_le_add (Nat.add_le_add ha hb) hl)

/-- Equal positions use the common symbol. For every unequal position take
    one unit from a remaining budget, making a witness for both messages. -/
theorem zeuge (laenge : w.length = z.length) (h : abstand w z ≤ a+b+s) :
    gemeinsam w z a b s := by
  induction w generalizing z a b s with
  | nil =>
    have hz : z = [] := by cases z <;> simp_all
    subst z
    exact ⟨[],by simp [passt,luecken,fehler]⟩
  | cons u us ih =>
    cases z with
    | nil => simp at laenge
    | cons v vs =>
      simp only [List.length_cons,Nat.succ.injEq] at laenge
      rw [abstand] at h
      by_cases eq : u = v
      · subst v
        rw [gleichNull,Nat.zero_add] at h
        obtain ⟨t,hu,hv⟩ := ih laenge h
        exact ⟨some u::t,by simpa [passt,luecken,fehler,gleichNull] using hu,
          by simpa [passt,luecken,fehler,gleichNull] using hv⟩
      have diff : anders u v = 1 := if_neg eq
      rw [diff] at h
      cases a with
      | succ i =>
        obtain ⟨t,⟨lu,ls,eu⟩,⟨lv,_,ev⟩⟩ := ih (a:=i) (b:=b) (s:=s) laenge (by omega)
        refine ⟨some v::t,⟨congrArg Nat.succ lu,ls,?_⟩,⟨congrArg Nat.succ lv,ls,?_⟩⟩
        · rw [fehler,diff]; omega
        · rwa [fehler,gleichNull,Nat.zero_add]
      | zero =>
        cases b with
        | succ j =>
          obtain ⟨t,⟨lu,ls,eu⟩,⟨lv,_,ev⟩⟩ := ih (a:=0) (b:=j) (s:=s) laenge (by omega)
          refine ⟨some u::t,⟨congrArg Nat.succ lu,ls,?_⟩,⟨congrArg Nat.succ lv,ls,?_⟩⟩
          · rwa [fehler,gleichNull,Nat.zero_add]
          · rw [fehler,anders,if_neg (Ne.symm eq)]; omega
        | zero =>
          cases s with
          | zero => exact False.elim (by omega)
          | succ k =>
            obtain ⟨t,⟨lu,ls,eu⟩,⟨lv,_,ev⟩⟩ := ih (a:=0) (b:=0) (s:=k) laenge (by omega)
            exact ⟨none::t,⟨congrArg Nat.succ lu,Nat.succ_le_succ ls,eu⟩,
              ⟨congrArg Nat.succ lv,Nat.succ_le_succ ls,ev⟩⟩

theorem schnitt (laenge : w.length = z.length) :
    gemeinsam w z a b s ↔ abstand w z ≤ a+b+s :=
  ⟨notwendig,zeuge laenge⟩


def einheitlich (xs : List X) (c : X → List A) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, (c x).length = (c y).length

def ab (xs : List X) (c : X → List A) (d : Nat) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → d ≤ abstand (c x) (c y)

def minimum (xs : List X) (c : X → List A) (d : Nat) : Prop :=
  ab xs c d ∧ ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ abstand (c x) (c y) = d

def getrennt (xs : List X) (c : X → List A) (a b s : Nat) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ¬ gemeinsam (c x) (c y) a b s

/-- An altered word cannot match a different start exactly on the
    unerased positions. Erasures alone must also retain the start. -/
def erkennbar (xs : List X) (c : X → List A) (e s : Nat) :=
  getrennt xs c e 0 s

def korrigierbar (xs : List X) (c : X → List A) (e s : Nat) : Prop :=
  ∃ lesen : List (Option A) → Option X,
    ∀ x ∈ xs, ∀ r, passt (c x) r e s → lesen r = some x

theorem paarweise (hl : einheitlich xs c) :
    getrennt xs c a b s ↔ ab xs c (a+b+s+1) := by
  constructor
  · intro ht x hx y hy ne
    exact Nat.lt_of_not_ge (fun le => ht x hx y hy ne (zeuge (hl x hx y hy) le))
  · intro hd x hx y hy ne h
    exact Nat.not_lt_of_ge (notwendig h) (hd x hx y hy ne)

theorem grenze (hl : einheitlich xs c) (hd : minimum xs c d) :
    getrennt xs c a b s ↔ a+b+s < d := by
  rw [paarweise hl]
  obtain ⟨le,x,hx,y,hy,ne,eq⟩ := hd
  constructor
  · intro h
    rw [← eq]
    exact h x hx y hy ne
  · intro h u hu v hv e
    exact Nat.lt_of_lt_of_le h (le u hu v hv e)

theorem erkennen (hl : einheitlich xs c) (hd : minimum xs c d) :
    erkennbar xs c e s ↔ e+s < d := by
  unfold erkennbar
  rw [grenze hl hd,Nat.add_zero]

def kandidaten (xs : List X) (c : X → List A) (e s : Nat)
    (r : List (Option A)) : List X :=
  xs.filter (fun x => decide (passt (c x) r e s))

theorem kandidat {x : X} :
    x ∈ kandidaten xs c e s r ↔ x ∈ xs ∧ passt (c x) r e s := by
  simp [kandidaten]

/-- At most one distinct candidate. This reader is used only with proven
    separation and a received word within the promised error budgets. -/
def lesen (xs : List X) (c : X → List A) (e s : Nat) (r : List (Option A)) :=
  (kandidaten xs c e s r).head?

theorem rueck [DecidableEq X] (h : getrennt xs c e e s)
    {x : X} (hx : x ∈ xs) (hp : passt (c x) r e s) : lesen xs c e s r = some x := by
  have hm : x ∈ kandidaten xs c e s r := kandidat.mpr ⟨hx,hp⟩
  have eq : ∀ y ∈ kandidaten xs c e s r, y = x := by
    intro y hy
    obtain ⟨inListe,p⟩ := kandidat.mp hy
    by_cases q : y = x
    · exact q
    · exact (h y inListe x hx q ⟨r,p,hp⟩).elim
  unfold lesen
  cases a : kandidaten xs c e s r with
  | nil => rw [a] at hm; exact (List.not_mem_nil _ hm).elim
  | cons y ys =>
    rw [a] at eq
    exact congrArg some (eq y (List.mem_cons.mpr (Or.inl rfl)))

theorem eindeutig [DecidableEq X] :
    korrigierbar xs c e s ↔ getrennt xs c e e s := by
  constructor
  · rintro ⟨f,ok⟩ x hx y hy ne ⟨t,tx,ty⟩
    exact ne (Option.some.inj ((ok x hx t tx).symm.trans (ok y hy t ty)))
  · intro h
    exact ⟨lesen xs c e s,fun _ hx _ hp => rueck h hx hp⟩

theorem korrigieren [DecidableEq X] (hl : einheitlich xs c) (hd : minimum xs c d) :
    korrigierbar xs c e s ↔ 2*e+s < d := by
  rw [eindeutig,grenze hl hd,Nat.two_mul]

theorem alarm (h : erkennbar xs c e s) {x : X} (hx : x ∈ xs) (hp : passt (c x) r e s)
    (veraendert : 0 < fehler (c x) r) : kandidaten xs c 0 s r = [] := by
  cases a : kandidaten xs c 0 s r with
  | nil => rfl
  | cons y ys =>
    have hm : y ∈ kandidaten xs c 0 s r := by rw [a]; exact List.mem_cons.mpr (Or.inl rfl)
    obtain ⟨hy,p⟩ := kandidat.mp hm
    have ne : x ≠ y := by
      intro q
      subst y
      exact Nat.not_lt_of_ge p.2.2 veraendert
    exact (h x hx y hy ne ⟨r,hp,p⟩).elim


theorem konsistenz [DecidableEq X] (h : erkennbar xs c e s) {x y : X}
    (hx : x ∈ xs) (hy : y ∈ xs) (hp : passt (c x) r e s) (sauber : passt (c y) r 0 s) :
    x = y := by
  by_cases ne : x = y
  · exact ne
  · exact (h x hx y hy ne ⟨r,hp,sauber⟩).elim

theorem vierReicht [DecidableEq X] (hl : einheitlich xs c) (hd : ab xs c 4) :
    korrigierbar xs c 1 1 ∧ erkennbar xs c 2 1 ∧ erkennbar xs c 3 0 :=
  ⟨eindeutig.mpr ((paarweise hl).mpr hd),(paarweise hl).mpr hd,(paarweise hl).mpr hd⟩

theorem vierExakt [DecidableEq X] (hl : einheitlich xs c) (hd : minimum xs c 4) :
    (korrigierbar xs c e s ↔ 2*e+s < 4) ∧ (erkennbar xs c e s ↔ e+s < 4) :=
  ⟨korrigieren hl hd,erkennen hl hd⟩

theorem positiv (gleich : w.length = z.length) (ne : w ≠ z) : 1 ≤ abstand w z := by
  induction w generalizing z with
  | nil =>
    cases z with
    | nil => exact (ne rfl).elim
    | cons => simp at gleich
  | cons u us ih =>
    cases z with
    | nil => simp at gleich
    | cons v vs =>
      simp only [List.length_cons,Nat.succ.injEq] at gleich
      rw [abstand]
      by_cases eq : u = v
      · subst v
        rw [gleichNull,Nat.zero_add]
        exact ih gleich (fun e => ne (congrArg (u :: ·) e))
      · rw [anders,if_neg eq]
        exact Nat.le_add_right _ _

/-- Four copies of each symbol. No interleaving or dependence on the
    surrounding packet is required. -/
def vier : List A → List A
  | [] => []
  | u::us => u::u::u::u::vier us

omit [DecidableEq A] in
theorem umfang (w : List A) : (vier w).length = 4*w.length := by
  induction w with
  | nil => rfl
  | cons u us ih =>
    simp only [vier,List.length_cons,ih]
    omega

theorem vierAbstand (w z : List A) : abstand (vier w) (vier z) = 4 * abstand w z := by
  induction w generalizing z with
  | nil => rfl
  | cons u us ih =>
    cases z with
    | nil => rfl
    | cons v vs =>
      simp only [vier,abstand,ih]
      omega

omit [DecidableEq A] in
theorem vierLaenge (hl : einheitlich xs c) : einheitlich xs (vier ∘ c) := by
  intro x hx y hy
  simp only [Function.comp_apply,umfang,hl x hx y hy]

theorem vierfach (hl : einheitlich xs c)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, c x = c y → x = y) : ab xs (vier ∘ c) 4 := by
  intro x hx y hy ne
  have p := positiv (hl x hx y hy) (fun eq => ne (inj x hx y hy eq))
  simp only [Function.comp_apply,vierAbstand]
  omega

theorem vierfachRueck [DecidableEq X] (hl : einheitlich xs c)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, c x = c y → x = y) {x : X} (hx : x ∈ xs)
    (hp : passt (vier (c x)) r 1 1) : lesen xs (vier ∘ c) 1 1 r = some x :=
  rueck ((paarweise (vierLaenge hl)).mpr (vierfach hl inj)) hx hp

theorem vierfachMinimum (hl : einheitlich xs c)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, c x = c y → x = y)
    {x y : X} (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) (eins : abstand (c x) (c y) = 1) :
    minimum xs (vier ∘ c) 4 := by
  refine ⟨vierfach hl inj,x,hx,y,hy,ne,?_⟩
  simp only [Function.comp_apply,vierAbstand,eins,Nat.mul_one]

/-- Concrete ties exactly on the correction boundary, following a single bit. -/
theorem zweiFehler :
    passt (vier [false]) [some false,some true,some false,some true] 2 0 ∧
    passt (vier [true]) [some false,some true,some false,some true] 2 0 := by decide

theorem zweiLuecken :
    passt (vier [false]) [some false,some true,none,none] 1 2 ∧
    passt (vier [true]) [some false,some true,none,none] 1 2 := by decide

theorem unbemerkt :
    passt (vier [false]) [some true,some true,some true,none] 3 1 ∧
    passt (vier [true]) [some true,some true,some true,none] 0 1 := by decide

theorem andereKennung :
    lesen [false,true] (fun x => vier [x]) 1 1 [some true,some true,some true,some true] =
       some true ∧
    lesen [false,true] (fun x => vier [x]) 0 0 [some true,some true,some true,some true] =
       some true := by decide

end Schutz

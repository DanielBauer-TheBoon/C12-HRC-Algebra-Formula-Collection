import Std
/- Räumliche Tiefe i = 0 bezeichnet die gewählte Randfläche.
   Eine Schicht ist ein Wert aus A. Die lokale Regel muss bei bekannten
   ersten beiden Argumenten in der dritten Schicht umkehrbar sein. -/
namespace Flaeche

structure Regel (A : Type) where
  rand : A
  vor : A → A → A → A
  innen : A → A → A → A
  links : ∀ l c r, innen l c (vor l c r) = r
  rechts : ∀ l c y, vor l c (innen l c y) = y

variable {A : Type} (R : Regel A) (n : Nat)

def vorher (f : Nat → A) (i : Nat) : A := if i = 0 then R.rand else f (i-1)

def lauf (f : Nat → A) : Nat → Nat → A
  | 0 => f
  | t+1 => fun i =>
    R.vor (vorher R (lauf f t) i) (lauf f t i)
      (if i+1<n then lauf f t (i+1) else R.rand)

def lese (f : Nat → A) (t : Nat) := lauf R n f t 0

/-- Aus der gemessenen Randfolge v entsteht schichtweise das Paar aus
    vorheriger und aktueller Schicht. Die innere Bestimmung an i,t
    benötigt lediglich die ersten i+t+1 Ablesungen. -/
def paar (v : Nat → A) : Nat → Nat → A × A
  | 0 => fun t => (R.rand, v t)
  | i+1 => fun t =>
    let p := paar v i t
    (p.2, R.innen p.1 p.2 (paar v i (t+1)).2)

def lesen (v : Nat → A) (i : Nat) : A := (paar R v i 0).2

theorem nachInnen (v f : Nat → A) (k : Nat)
    (passt : ∀ t, t<k → v t = lese R n f t)
    (i t : Nat) (zeit : i+t<k) (ort : i<n) :
    paar R v i t = (vorher R (lauf R n f t) i, lauf R n f t i) := by
  induction i generalizing t with
  | zero =>
    have h := passt t (by omega)
    simp [paar, vorher, h, lese]
  | succ i ih =>
    simp only [paar]
    rw [ih t (by omega) (by omega), ih (t+1) (by omega) (by omega)]
    simp only [Prod.mk.injEq, lauf, if_pos ort, R.links]
    simp [vorher]

theorem rueck (v f : Nat → A) (k : Nat)
    (passt : ∀ t, t<k → v t = lese R n f t)
    (i : Nat) (zeit : i<k) (ort : i<n) : lesen R v i = f i := by
  exact congrArg Prod.snd (nachInnen R n v f k passt i 0 zeit ort)

theorem ohneFernwirkung (f g : Nat → A) (k : Nat)
    (gleich : ∀ i, i<k → f i = g i)
    (i t : Nat) (h : i+t<k) :
    lauf R n f t i = lauf R n g t i := by
  induction t generalizing i with
  | zero => exact gleich i h
  | succ t ih =>
    have prev : vorher R (lauf R n f t) i = vorher R (lauf R n g t) i := by
      unfold vorher
      split
      · rfl
      · exact ih _ (by omega)
    simp only [lauf]
    rw [prev, ih i (by omega), ih (i+1) (by omega)]

theorem praefix (f g : Nat → A) (k : Nat) (hk : k≤n) :
    (∀ t, t<k → lese R n f t = lese R n g t) ↔ (∀ i, i<k → f i = g i) := by
  constructor
  · intro h i hi
    have ort : i<n := Nat.lt_of_lt_of_le hi hk
    exact (rueck R n (lese R n f) f k (fun _ _ => rfl) i hi ort).symm.trans
      (rueck R n _ g k h i hi ort)
  · intro h t ht
    exact ohneFernwirkung R n f g k h 0 t (by omega)

theorem paarVorher (v : Nat → A) (i t : Nat) :
    vorher R (fun j => (paar R v j t).2) i = (paar R v i t).1 := by
  cases i <;> simp [vorher, paar]

theorem nachAussen (v : Nat → A) (i t : Nat) (h : i+t<n) :
    lauf R n (lesen R v) t i = (paar R v i t).2 := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have prev : vorher R (lauf R n (lesen R v) t) i = (paar R v i t).1 := by
      rw [← paarVorher]
      unfold vorher
      split
      · rfl
      · exact ih _ (by omega)
    simp only [lauf]
    rw [prev, ih i (by omega), if_pos (show i+1<n by omega),
        ih (i+1) (by omega)]
    exact R.rechts _ _ _

theorem alleAnzeigen (v : Nat → A) (t : Nat) (h : t<n) :
    lese R n (lesen R v) t = v t := by
  exact nachAussen R n v 0 t (by omega)

/-- Zwei Belegungen, die erst im letzten Messwert verschieden aussehen. -/
theorem letztesBild (a b : A) (ab : a ≠ b) (hn : 0<n) :
    let f := fun _ : Nat => a
    let g := fun i : Nat => if i = n-1 then b else a
    (∀ t, t<n-1 → lese R n f t = lese R n g t) ∧
    lese R n f (n-1) ≠ lese R n g (n-1) := by
  intro f g
  have eq : ∀ t, t<n-1 → lese R n f t = lese R n g t := by
    apply (praefix R n f g (n-1) (by omega)).mpr
    intro i hi
    exact (if_neg (Nat.ne_of_lt hi)).symm
  refine ⟨eq, ?_⟩
  intro last
  have all : ∀ t, t<n → lese R n f t = lese R n g t := by
    intro t ht
    by_cases h : t=n-1
    · exact h.symm ▸ last
    · exact eq t (by omega)
  have he := (praefix R n f g n (Nat.le_refl n)).mp all (n-1) (by omega)
  exact ab (he.trans (if_pos rfl))

theorem minimal (a b : A) (ab : a ≠ b) (k : Nat) :
    (∀ f g, (∀ t, t<k → lese R n f t = lese R n g t) → ∀ i, i<n → f i = g i) ↔
      n ≤ k := by
  constructor
  · intro h
    by_cases q : n ≤ k
    · exact q
    · have hlast := letztesBild R n a b ab (by omega)
      have e := h (fun _ => a) (fun i => if i=n-1 then b else a)
        (fun t ht => hlast.1 t (by omega)) (n-1) (by omega)
      exact (ab (e.trans (if_pos rfl))).elim
  · intro hk f g h
    exact (praefix R n f g n (Nat.le_refl n)).mp
      (fun t ht => h t (Nat.lt_of_lt_of_le ht hk))

theorem xorRueck (p q : Bool) : Bool.xor p (Bool.xor p q) = q := by
  cases p <;> cases q <;> rfl

/-- Jede bekannte Schichtfunktion B ist erlaubt. -/
def xorRegel {I : Type} (B : (I → Bool) → I → Bool) : Regel (I → Bool) where
  rand := fun _ => false
  vor := fun l c r x => Bool.xor (Bool.xor (l x) (B c x)) (r x)
  innen := fun l c y x => Bool.xor (Bool.xor (l x) (B c x)) (y x)
  links := by intro l c r; funext x; exact xorRueck _ _
  rechts := by intro l c y; funext x; exact xorRueck _ _

def punkt {p q : Nat} (c : Fin p × Fin q → Bool) (x y : Nat) :=
  if h : x<p ∧ y<q then c (⟨x,h.1⟩,⟨y,h.2⟩) else false

def quer (p q : Nat) (c : Fin p × Fin q → Bool) (i : Fin p × Fin q) : Bool :=
  let x := i.1.val
  let y := i.2.val
  let links := if x=0 then false else punkt c (x-1) y
  let unten := if y=0 then false else punkt c x (y-1)
  Bool.xor (Bool.xor links (punkt c (x+1) y)) (Bool.xor unten (punkt c x (y+1)))

def m48 (p q : Nat) := xorRegel (quer p q)

theorem offen (p q : Nat) (hp : 0<p) (hq : 0<q) (k : Nat) :
    (∀ f g, (∀ t, t<k → lese (m48 p q) n f t = lese (m48 p q) n g t) →
      ∀ i, i<n → f i = g i) ↔ n ≤ k := by
  apply minimal (m48 p q) n (fun _ => false) (fun _ => true) _ k
  intro h
  have h' := congrFun h (⟨0,hp⟩,⟨0,hq⟩)
  exact Bool.noConfusion h'

end Flaeche

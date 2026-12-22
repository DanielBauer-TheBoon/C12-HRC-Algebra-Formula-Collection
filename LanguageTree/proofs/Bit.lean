import Std

/- Bezugswerte liegen vor der gemeinsamen Störung vor. Ein Feld ist
   hier die vollständige Ausgabe der fehlerfrei rücklesbaren Wege.
   Index 0 ist die erste Position von links. -/
namespace Bit

/-- Injective finite encodings have enough states. -/
theorem kapazitaet {n m : Nat} (f : Fin n → Fin m)
    (inj : ∀ i j, f i = f j → i = j) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      have anders (i : Fin n) : (f i.succ).val ≠ (f 0).val := by
        intro h
        have h' := congrArg Fin.val (inj _ _ (Fin.ext h))
        rw [Fin.val_succ] at h'
        exact Nat.succ_ne_zero _ h'
      let g : Fin n → Fin m := fun i =>
        ⟨if (f i.succ).val < (f 0).val then (f i.succ).val else (f i.succ).val - 1, by
          have a := (f i.succ).isLt
          have b := (f 0).isLt
          have c := anders i
          split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih g
      intro i j e
      apply Fin.succ_inj.mp
      apply inj
      apply Fin.ext
      have u := congrArg Fin.val e
      have p := anders i
      have q := anders j
      dsimp only [g] at u
      split at u <;> split at u <;> omega

/-- A fixed observation has n possible originals. They all need distinct references. -/
theorem mindestzahl {X : Type} {n b : Nat} (k : Fin n → X)
    (verschieden : ∀ i j, k i = k j → i = j)
    (bezug : X → Fin (2^b)) (lesen : Fin (2^b) → X)
    (rueck : ∀ i, lesen (bezug (k i)) = k i) : n ≤ 2^b := by
  apply kapazitaet (fun i => bezug (k i))
  intro i j h
  apply verschieden
  rw [← rueck i, ← rueck j]
  exact congrArg lesen h

abbrev Feld := Fin 16 → Bool
abbrev Fall := Fin 17
/-- Fall 16 ist der ungestörte Fall. -/
def trifft (i : Fall) (j : Fin 16) := i.val == j.val
def stoere (x : Feld) (i : Fall) : Feld := fun j => xor (x j) (trifft i j)

theorem ohne (x : Feld) : stoere x 16 = x := by
  have t : ∀ j, trifft 16 j = false := by decide
  funext j
  change xor (x j) (trifft 16 j) = _
  rw [t]
  cases x j <;> rfl

theorem umkehr (x : Feld) (i : Fall) : stoere (stoere x i) i = x := by
  funext j
  change xor (xor (x j) (trifft i j)) (trifft i j) = _
  cases x j <;> cases trifft i j <;> rfl

theorem verschieden (x : Feld) (i j : Fall) (h : stoere x i = stoere x j) : i = j := by
  have trennung : ∀ a b : Fall, (∀ k : Fin 16, trifft a k = trifft b k) → a = b := by decide
  apply trennung i j
  intro k
  have e := congrFun h k
  change xor (x k) (trifft i k) = xor (x k) (trifft j k) at e
  have cancel : ∀ a b c : Bool, xor a b = xor a c → b = c := by decide
  exact cancel _ _ _ e

theorem fuenfNoetig {b : Nat} (bezug : Feld → Fin (2^b))
    (lesen : Feld → Fin (2^b) → Feld) (rueck : ∀ x i, lesen (stoere x i) (bezug x) = x) :
    5 ≤ b := by
  let y : Feld := fun _ => false
  have h : 17 ≤ 2^b := by
    apply mindestzahl (stoere y) (verschieden y) bezug (lesen y)
    intro i
    have e := rueck (stoere y i) i
    rw [umkehr] at e
    exact e
  by_cases a : b ≤ 4
  · have c : 2^b ≤ 16 := Nat.pow_le_pow_right (by decide) a
    exact False.elim ((by decide : ¬17 ≤ 16) (Nat.le_trans h c))
  · omega

def orte : List (Fin 16) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def summe (x : Feld) : List (Fin 16) → Nat
  | [] => 0
  | j :: js => (if x j then 16 + j.val else 0) ^^^ summe x js

theorem begrenzt (x : Feld) (js : List (Fin 16)) : summe x js < 2^5 := by
  induction js with
  | nil => exact Nat.two_pow_pos _
  | cons j js ih =>
    rw [summe]
    apply Nat.xor_lt_two_pow _ ih
    change _ < 32
    have hj := j.isLt
    split <;> omega

def anker (x : Feld) : Fin (2^5) := ⟨summe x orte, begrenzt _ _⟩

theorem verteilung (x y : Feld) (js : List (Fin 16)) :
    summe (fun j => xor (x j) (y j)) js = summe x js ^^^ summe y js := by
  have tausch (a b c d : Nat) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl
  induction js with
  | nil => rw [summe,summe,summe]; decide
  | cons j js ih =>
    rw [summe,summe,summe,ih,tausch]
    apply congrArg (fun z => z ^^^ (summe x js ^^^ summe y js))
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases x j <;> cases y j <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, Nat.zero_testBit]
      <;> cases Nat.testBit (16+j.val) i <;> rfl

def marke (i : Fall) : Nat := if i.val = 16 then 0 else 16 + i.val
def differenz (y : Feld) (a : Fin (2^5)) : Nat := a.val ^^^ (anker y).val

theorem signatur (x : Feld) (i : Fall) :
    differenz (stoere x i) (anker x) = marke i := by
  have table : ∀ j : Fall, summe (trifft j) orte = marke j := by decide
  change summe x orte ^^^ summe (stoere x i) orte = _
  rw [← verteilung]
  have h : (fun j => xor (x j) (stoere x i j)) = trifft i := by
    funext j
    change xor (x j) (xor (x j) (trifft i j)) = _
    cases x j <;> cases trifft i j <;> rfl
  rw [h, table]

def paritaet (x : Feld) := (anker x).val.testBit 4

theorem einzelAlarm (x : Feld) (i : Fall) :
    paritaet x = paritaet (stoere x i) ↔ i = 16 := by
  have h := congrArg (fun n : Nat => n.testBit 4) (signatur x i)
  have m : ∀ j : Fall, (marke j).testBit 4 = false ↔ j = 16 := by decide
  change ((anker x).val ^^^ (anker (stoere x i)).val).testBit 4 = (marke i).testBit 4 at h
  rw [Nat.testBit_xor] at h
  rw [← m i, ← h]
  change paritaet x = paritaet (stoere x i) ↔ xor (paritaet x) (paritaet (stoere x i)) = false
  cases paritaet x <;> cases paritaet (stoere x i) <;> decide

def index (s : Nat) : Fall :=
  if h : 16 ≤ s ∧ s < 32 then ⟨s-16, by omega⟩ else 16

def rueck (y : Feld) (a : Fin (2^5)) : Feld := stoere y (index (differenz y a))

theorem fuenfGenuegen (x : Feld) (i : Fall) : rueck (stoere x i) (anker x) = x := by
  have t : ∀ j : Fall, index (marke j) = j := by decide
  rw [rueck,signatur,t,umkehr]

theorem einsNoetig {b : Nat} (bezug : Feld → Fin (2^b))
    (alarm : ∀ x i, i ≠ (16 : Fall) → bezug x ≠ bezug (stoere x i)) : 1 ≤ b := by
  cases b with
  | succ n => exact Nat.succ_pos _
  | zero =>
    let x : Feld := fun _ => false
    apply False.elim
    apply alarm x 0 (by decide)
    apply Fin.ext
    have e : (bezug x).val < 1 := (bezug x).isLt
    have d : (bezug (stoere x 0)).val < 1 := (bezug (stoere x 0)).isLt
    omega

/-- All originals can lead to any fixed observation under arbitrary replacement. -/
theorem vollerErsatz {b : Nat} (bezug : Fin 65536 → Fin (2^b))
    (trennt : ∀ x y, bezug x = bezug y → x = y) : 16 ≤ b := by
  have h := kapazitaet bezug trennt
  by_cases a : b ≤ 15
  · have c : 2^b ≤ 32768 := Nat.pow_le_pow_right (by decide) a
    exact False.elim ((by decide : ¬65536 ≤ 32768) (Nat.le_trans h c))
  · omega

theorem beliebigerAlarm {b : Nat} (bezug : Fin 65536 → Fin (2^b))
    (alarm : Fin 65536 → Fin (2^b) → Bool)
    (test : ∀ x y, alarm y (bezug x) = false ↔ x = y) : 16 ≤ b := by
  apply vollerErsatz bezug
  intro x y h
  apply (test x y).mp
  rw [h]
  exact (test y y).mpr rfl

theorem beliebigeRueckkehr {b : Nat} (bezug : Fin 65536 → Fin (2^b))
    (lesen : Fin 65536 → Fin (2^b) → Fin 65536)
    (test : ∀ x y, lesen y (bezug x) = x) : 16 ≤ b := by
  apply vollerErsatz bezug
  intro x y h
  rw [← test x 0, ← test y 0]
  exact congrArg (lesen 0) h

/-- The measured difference toggles the positional signature after each flip. -/
theorem fortsetzen (y : Feld) (a : Fin (2^5)) (i : Fall) :
    differenz (stoere y i) a = differenz y a ^^^ marke i := by
  rw [← signatur y i]
  unfold differenz
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor]
  cases a.val.testBit k <;> cases (anker y).val.testBit k <;>
    cases (anker (stoere y i)).val.testBit k <;> rfl

def sichtbar (d : Nat) : Bool := d == 0 || (16 ≤ d && d < 32)

/-- Refuse the output when the syndrome is inconsistent with at most one error. -/
def pruefrueck (y : Feld) (a : Fin (2^5)) : Option Feld :=
  if sichtbar (differenz y a) then some (rueck y a) else none

theorem sicher (x : Feld) (i : Fall) :
    pruefrueck (stoere x i) (anker x) = some x := by
  have t : ∀ j : Fall, sichtbar (marke j) = true := by decide
  rw [pruefrueck,fuenfGenuegen,signatur,t,if_pos rfl]

theorem doppelAlarm (x : Feld) (i j : Fall) (p : i ≠ 16) (q : j ≠ 16) (r : i ≠ j) :
    pruefrueck (stoere (stoere x i) j) (anker x) = none := by
  have t : ∀ u v : Fall, u ≠ 16 → v ≠ 16 → u ≠ v → sichtbar (marke u ^^^ marke v) = false := by decide
  rw [pruefrueck,fortsetzen,signatur,t i j p q r,if_neg (by decide)]

theorem dreiAlarm (x : Feld) (i j k : Fall) (p : i ≠ 16) (q : j ≠ 16) (r : k ≠ 16) :
    paritaet (stoere (stoere (stoere x i) j) k) ≠ paritaet x := by
  have a := mt (einzelAlarm x i).mp p
  have b := mt (einzelAlarm (stoere x i) j).mp q
  have c := mt (einzelAlarm (stoere (stoere x i) j) k).mp r
  have bools : ∀ u v w z : Bool, u ≠ v → v ≠ w → w ≠ z → z ≠ u := by decide
  exact bools _ _ _ _ a b c

/-- Three flips have the same syndrome as a single other flip. -/
theorem dreiScheinsicher (x : Feld) :
    pruefrueck (stoere (stoere (stoere x 0) 1) 2) (anker x) =
      some (stoere (stoere (stoere (stoere x 0) 1) 2) 3) := by
  rw [pruefrueck,rueck,fortsetzen,fortsetzen,signatur]
  have h : sichtbar (marke 0 ^^^ marke 1 ^^^ marke 2) = true := by decide
  have g : index (marke 0 ^^^ marke 1 ^^^ marke 2) = 3 := by decide
  rw [h,if_pos rfl,g]

theorem vierAbweichungen (x : Feld) :
    stoere (stoere (stoere (stoere x 0) 1) 2) 3 ≠ x := by
  intro h
  have e := congrFun h 0
  unfold stoere at e
  generalize x 0 = y at e
  revert e
  cases y <;> decide

theorem vierUnbemerkt (x : Feld) :
    differenz (stoere (stoere (stoere (stoere x 0) 1) 2) 3) (anker x) = 0 := by
  rw [fortsetzen,fortsetzen,fortsetzen,signatur]
  decide






















end Bit

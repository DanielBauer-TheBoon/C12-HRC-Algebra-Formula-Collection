import Wege

/- Endliche, typisierte Schaltungen mit beliebiger serieller und
   paralleler Schachtelung. Jeder mitgeführte Seitenwert ist Teil
   des jeweiligen Ausgabetyps. -/
namespace Nest
open Wege
variable {A B C D E F I T K : Type}

def verbinden (x : Option A) (y : Option B) : Option (A × B) :=
  x.bind (fun a => y.map (fun b => (a,b)))

/-- Ein Fehler in einem Arm verhindert die Rückgabe des Gesamtpaares. -/
def parallel (p : Stufe A B) (q : Stufe C D) : Stufe (A × C) (B × D) where
  hin x := (p.hin x.1, q.hin x.2)
  lies z := verbinden (p.lies z.1) (q.lies z.2)
  korrekt := by
    rintro ⟨x,y⟩
    change verbinden (p.lies (p.hin x)) (q.lies (q.hin y)) = some (x,y)
    rw [p.korrekt,q.korrekt]
    rfl

theorem beideArme (p : Stufe A B) (q : Stufe C D) (u : B) (v : D) (x : A) (y : C) :
    (parallel p q).lies (u,v) = some (x,y) ↔ p.lies u = some x ∧ q.lies v = some y := by
  change verbinden (p.lies u) (q.lies v) = some (x,y) ↔ _
  constructor
  · intro h
    cases a : p.lies u with
    | none => rw [a] at h; cases h
    | some w =>
      cases b : q.lies v with
      | none => rw [a,b] at h; cases h
      | some z =>
        rw [a,b] at h
        have eq : (w,z) = (x,y) := Option.some.inj h
        cases eq
        exact ⟨rfl,rfl⟩
  · rintro ⟨a,b⟩
    rw [a,b]
    rfl

/-- Der Eingabetyp jedes Schritts muss zum vorausgehenden Ausgang passen.
    Die beiden Arme dürfen unterschiedliche Typen und Tiefen haben. -/
inductive Plan : Type → Type → Type 1 where
  | draht (A : Type) : Plan A A
  | schritt {A B : Type} : Stufe A B → Plan A B
  | reihe {A B C : Type} : Plan A B → Plan B C → Plan A C
  | arme {A B C D : Type} : Plan A B → Plan C D → Plan (A × C) (B × D)

def bau : {U V : Type} → Plan U V → Stufe U V
  | _,_,.draht _ => ident _
  | _,_,.schritt s => s
  | _,_,.reihe p q => nach (bau p) (bau q)
  | _,_,.arme p q => parallel (bau p) (bau q)

theorem rueckweg (p : Plan A B) (x : A) :
    (bau p).lies ((bau p).hin x) = some x := (bau p).korrekt x

theorem eindeutigkeit (p : Plan A B) (x y : A) :
    (bau p).hin x = (bau p).hin y ↔ x = y :=
  ⟨trennt (bau p),congrArg (bau p).hin⟩

theorem reihenklammer (p : Plan A B) (q : Plan B C) (r : Plan C D) (x : A) (z : D) :
    (bau (.reihe (.reihe p q) r)).hin x = (bau (.reihe p (.reihe q r))).hin x ∧
    (bau (.reihe (.reihe p q) r)).lies z = (bau (.reihe p (.reihe q r))).lies z :=
  klammern (bau p) (bau q) (bau r) x z

def rechts (x : (A × B) × C) : A × (B × C) := (x.1.1,x.1.2,x.2)

theorem armklammer (p : Plan A B) (q : Plan C D) (r : Plan E F)
    (x : (A × C) × E) (z : (B × D) × F) :
    rechts ((bau (.arme (.arme p q) r)).hin x) =
      (bau (.arme p (.arme q r))).hin (rechts x) ∧
    ((bau (.arme (.arme p q) r)).lies z).map rechts =
      (bau (.arme p (.arme q r))).lies (rechts z) := by
  refine ⟨rfl,?_⟩
  change (verbinden (verbinden ((bau p).lies z.1.1) ((bau q).lies z.1.2))
    ((bau r).lies z.2)).map rechts =
    verbinden ((bau p).lies z.1.1)
      (verbinden ((bau q).lies z.1.2) ((bau r).lies z.2))
  cases (bau p).lies z.1.1 <;> cases (bau q).lies z.1.2 <;> cases (bau r).lies z.2 <;> rfl

/-- Eine gemeinsame Schranke zwischen unabhängigen Stufen kann entfernt
    werden, sofern jeder Arm seine eigene Reihenfolge wahrt. -/
theorem austausch (p : Plan A B) (q : Plan B C) (r : Plan D E) (s : Plan E F)
    (x : A × D) (z : C × F) :
    (bau (.reihe (.arme p r) (.arme q s))).hin x =
      (bau (.arme (.reihe p q) (.reihe r s))).hin x ∧
    (bau (.reihe (.arme p r) (.arme q s))).lies z =
      (bau (.arme (.reihe p q) (.reihe r s))).lies z := by
  refine ⟨rfl,?_⟩
  change (verbinden ((bau q).lies z.1) ((bau s).lies z.2)).bind
      (fun u => verbinden ((bau p).lies u.1) ((bau r).lies u.2)) =
    verbinden (((bau q).lies z.1).bind (bau p).lies) (((bau s).lies z.2).bind (bau r).lies)
  cases (bau q).lies z.1 <;> cases (bau s).lies z.2
  · rfl
  · rfl
  · rename_i b
    change none = verbinden ((bau p).lies b) none
    cases (bau p).lies b <;> rfl
  · rfl

/-- Die Tiefe misst lokale Einzelschritte bei gleichzeitiger Ausführung
    unabhängiger Arme. Eine Reihe wartet auf den gesamten ersten Block. -/
def tiefe : {U V : Type} → Plan U V → Nat
  | _,_,.draht _ => 0
  | _,_,.schritt _ => 1
  | _,_,.reihe p q => tiefe p + tiefe q
  | _,_,.arme p q => max (tiefe p) (tiefe q)

/-- Unabhängige Spezifikation über Aufteilung des verfügbaren Budgets. -/
def passt : {U V : Type} → Plan U V → Nat → Prop
  | _,_,.draht _, _ => True
  | _,_,.schritt _, k => 1 ≤ k
  | _,_,.reihe p q, k => ∃ j l, passt p j ∧ passt q l ∧ j + l ≤ k
  | _,_,.arme p q, k => passt p k ∧ passt q k

theorem langsamer (x y k : Nat) : max x y ≤ k ↔ x ≤ k ∧ y ≤ k := by
  rw [Nat.max_def]
  by_cases e : x ≤ y
  · rw [if_pos e]
    exact ⟨fun h => ⟨Nat.le_trans e h,h⟩,fun h => h.2⟩
  · rw [if_neg e]
    exact ⟨fun h => ⟨h,Nat.le_trans (Nat.le_of_not_le e) h⟩,fun h => h.1⟩

theorem schranke (p : Plan A B) (k : Nat) : passt p k ↔ tiefe p ≤ k := by
  induction p generalizing k with
  | draht _ => exact ⟨fun _ => Nat.zero_le _,fun _ => True.intro⟩
  | schritt _ => exact Iff.rfl
  | reihe p q ih jh =>
    constructor
    · rintro ⟨j,l,a,b,h⟩
      exact Nat.le_trans (Nat.add_le_add ((ih j).mp a) ((jh l).mp b)) h
    · intro h
      exact ⟨tiefe p,tiefe q,(ih _).mpr (Nat.le_refl _),(jh _).mpr (Nat.le_refl _),h⟩
  | arme p q ih jh =>
    constructor
    · rintro ⟨a,b⟩
      exact (langsamer _ _ k).mpr ⟨(ih k).mp a,(jh k).mp b⟩
    · intro h
      obtain ⟨a,b⟩ := (langsamer (tiefe p) (tiefe q) k).mp h
      exact ⟨(ih k).mpr a,(jh k).mpr b⟩

def senden (p : Plan A B) (k : Nat) (x : A) : Option B :=
  if tiefe p ≤ k then some ((bau p).hin x) else none

theorem ausfuehrbar (p : Plan A B) (k : Nat) (x : A) :
    (senden p k x).bind (bau p).lies = some x ↔ passt p k := by
  unfold senden
  by_cases ok : tiefe p ≤ k
  · rw [if_pos ok]
    exact ⟨fun _ => (schranke p k).mpr ok,fun _ => rueckweg p x⟩
  · rw [if_neg ok]
    constructor
    · intro h; cases h
    · intro h; exact (ok ((schranke p k).mp h)).elim

theorem keinMehraufwand (p : Plan A B) (q : Plan B C) (r : Plan D E) (s : Plan E F) :
    tiefe (.arme (.reihe p q) (.reihe r s)) ≤
      tiefe (.reihe (.arme p r) (.arme q s)) := by
  have a := (langsamer (tiefe p) (tiefe r) _).mp (Nat.le_refl _)
  have b := (langsamer (tiefe q) (tiefe s) _).mp (Nat.le_refl _)
  exact (langsamer _ _ _).mpr ⟨Nat.add_le_add a.1 b.1,Nat.add_le_add a.2 b.2⟩

theorem strikteErsparnis (p : Stufe A B) (q : Stufe C D) :
    tiefe (.arme (.reihe (.schritt p) (.draht B)) (.reihe (.draht C) (.schritt q))) = 1 ∧
    tiefe (.reihe (.arme (.schritt p) (.draht C)) (.arme (.draht B) (.schritt q))) = 2 :=
  ⟨rfl,rfl⟩

/-- Die gleiche Normalform beschreibt genau einen Ursprung, wenn die
    vereinbarte Darstellung des Ursprungs verschiedene Eingaben trennt. -/
theorem normal (p : Plan A B) (q : Plan A C)
    (s : A → K) (l : B → K) (r : C → K)
    (hl : ∀ x, l ((bau p).hin x) = s x) (hr : ∀ x, r ((bau q).hin x) = s x) :
    (∀ x y, l ((bau p).hin x) = r ((bau q).hin y) ↔ x = y) ↔
    (∀ x y, s x = s y → x = y) :=
  normalform (bau p) (bau q) s l r hl hr

/-- Eine richtig übertragene Zusatzmarke kann vom jeweiligen
    Eingabewert abhängen. Ihre Konsistenz prüft die Suche durch Neuschreiben. -/
def ergaenzt (p : Plan A B) (t : A → T) : Stufe A (B × T) where
  hin x := ((bau p).hin x,t x)
  lies z := (bau p).lies z.1
  korrekt x := rueckweg p x

/-- Bei vereinbarter trennender Normalform braucht die Marke nur die
    tatsächlich zusammenfallenden Ausgaben beim selben Ursprung zu trennen. -/
theorem markeGenau [DecidableEq B] [DecidableEq T]
    (p : I → Plan A B) (ids : List I) (t : I → A → T)
    (n : B → K) (s : A → K)
    (passtZusammen : ∀ i ∈ ids, ∀ x, n ((bau (p i)).hin x) = s x)
    (trenntQuelle : ∀ x y, s x = s y → x = y) :
    (∃ lesen : B × T → Option (I × A), ∀ i ∈ ids, ∀ x,
      lesen ((bau (p i)).hin x,t i x) = some (i,x)) ↔
    (∀ i ∈ ids, ∀ j ∈ ids, ∀ x, (bau (p i)).hin x = (bau (p j)).hin x →
      t i x = t j x → i = j) := by
  refine (verlauf (fun i => ergaenzt (p i) (t i)) ids).trans ?_
  constructor
  · intro h i hi j hj x eq e
    exact h i hi j hj x x (Prod.ext eq e)
  · intro h i hi j hj x y eq
    have e : (bau (p i)).hin x = (bau (p j)).hin y := congrArg Prod.fst eq
    have g := trenntQuelle x y ((passtZusammen i hi x).symm.trans
      ((congrArg n e).trans (passtZusammen j hj y)))
    subst y
    exact h i hi j hj x e (congrArg Prod.snd eq)

/-- Bei Ausgabe nur des kanonischen Werts und der Marke bleibt vom
    Weg selbst sonst keine Unterscheidung übrig. -/
theorem nurNormalform [DecidableEq K] [DecidableEq T]
    (s : Stufe A K) (ids : List I) (t : I → A → T) :
    (∃ lesen : K × T → Option (I × A), ∀ i ∈ ids, ∀ x,
      lesen (s.hin x,t i x) = some (i,x)) ↔
    (∀ i ∈ ids, ∀ j ∈ ids, ∀ x, t i x = t j x → i = j) := by
  refine (markeGenau (fun _ => Plan.schritt s) ids t id s.hin
    (fun _ _ _ => rfl) (fun _ _ => trennt s)).trans ?_
  exact ⟨fun h i hi j hj x => h i hi j hj x rfl,
    fun h i hi j hj x _ => h i hi j hj x⟩

/-- Ein Zusammenfluss aus zwei Bits speichert die Summe modulo zwei
    und den rechten Arm getrennt. -/
def fluss : Stufe (Bool × Bool) (Bool × Bool) where
  hin v := (Bool.xor v.1 v.2,v.2)
  lies z := some (Bool.xor z.1 z.2,z.2)
  korrekt := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;> rfl

theorem seiteNoetig :
    (∀ v, fluss.lies (fluss.hin v) = some v) ∧
    ¬ ∃ lesen : Bool → Option (Bool × Bool),
      ∀ v, lesen (fluss.hin v).1 = some v := by
  refine ⟨fluss.korrekt,?_⟩
  rintro ⟨lesen,h⟩
  have eq := Option.some.inj ((h (false,false)).symm.trans (h (true,true)))
  cases eq

/-- Zwei unterschiedlich angeordnete Stufen ergeben auf jedem Eingang
    dieselbe Umkehrung. Das Ergebnis bestimmt das Bit, aber nicht die Reihenfolge. -/
def reihenfolge : Bool → Plan Bool Bool
  | false => .reihe (.schritt (bitweg false)) (.schritt (bitweg true))
  | true => .reihe (.schritt (bitweg true)) (.schritt (bitweg false))

theorem ordnungVerloren :
    (∃ lesen : Bool → Option Bool,
      ∀ i x, lesen ((bau (reihenfolge i)).hin x) = some x) ∧
    ¬ ∃ lesen : Bool → Option Bool,
      ∀ i x, lesen ((bau (reihenfolge i)).hin x) = some i := by
  constructor
  · refine ⟨fun y => some (!y),?_⟩
    intro i x
    cases i <;> cases x <;> rfl
  · rintro ⟨lesen,h⟩
    have eq := Option.some.inj ((h false false).symm.trans (h true false))
    cases eq

/-- Ein Datenbit invertieren und den Zusammenfluss bilden sind
    einzeln umkehrbar. Ihre Reihenfolge verändert hier das Ergebnis. -/
theorem nichtVertauschbar :
    let k := Plan.arme (.draht Bool) (.schritt (bitweg true))
    let g := Plan.schritt fluss
    (bau (.reihe k g)).hin (false,false) = (true,true) ∧
    (bau (.reihe g k)).hin (false,false) = (false,true) :=
  ⟨rfl,rfl⟩

end Nest

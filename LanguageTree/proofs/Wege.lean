/- Rücklesbare Schritte, Normalformen und die Identität eines Wegs.
   Alle Aussagen gelten für beliebige Typen. Die Kennung kann auch einen
   ganzen Ableitungsbaum samt Namen und Klammern bezeichnen. -/
namespace Wege

variable {A B C D I K : Type}

/-- Auf erzeugten Werten gilt der Rückweg. Für fremde Eingaben ist zunächst
    kein Verhalten vorausgesetzt. -/
structure Stufe (A B : Type) where
  hin : A → B
  lies : B → Option A
  korrekt : ∀ x, lies (hin x) = some x

def ident (A : Type) : Stufe A A := ⟨id, some, fun _ => rfl⟩

def nach (p : Stufe A B) (q : Stufe B C) : Stufe A C where
  hin x := q.hin (p.hin x)
  lies z := (q.lies z).bind p.lies
  korrekt x := by
    change (q.lies (q.hin (p.hin x))).bind p.lies = some x
    rw [q.korrekt]
    exact p.korrekt x

theorem trennt (p : Stufe A B) {x y : A} (h : p.hin x = p.hin y) : x = y :=
  Option.some.inj ((p.korrekt x).symm.trans ((congrArg p.lies h).trans (p.korrekt y)))

theorem klammern (p : Stufe A B) (q : Stufe B C) (r : Stufe C D) (x : A) (z : D) :
    (nach (nach p q) r).hin x = (nach p (nach q r)).hin x ∧
    (nach (nach p q) r).lies z = (nach p (nach q r)).lies z := by
  refine ⟨rfl, ?_⟩
  change (r.lies z).bind (fun c => (q.lies c).bind p.lies) =
    ((r.lies z).bind q.lies).bind p.lies
  cases r.lies z <;> rfl

/-- Auch die Zwischenräume können von Schritt zu Schritt wechseln. -/
inductive Weg (A : Type) : Type → Type 1 where
  | start : Weg A A
  | weiter {B C : Type} : Weg A B → Stufe B C → Weg A C

def falten : {Z : Type} → Weg A Z → Stufe A Z
  | _, .start => ident _
  | _, .weiter w q => nach (falten w) q

theorem ganzeKette (w : Weg A B) (x : A) :
    (falten w).lies ((falten w).hin x) = some x :=
  (falten w).korrekt x

/-- Noch einmal schreiben und exakt vergleichen. So werden auch Leser
    sicher benutzt, die fremde Eingaben auf einen gültigen Wert abbilden. -/
def pruefen [DecidableEq B] (p : Stufe A B) (b : B) : Option A :=
  match p.lies b with
  | none => none
  | some x => if p.hin x = b then some x else none

theorem treu [DecidableEq B] (p : Stufe A B) (x : A) :
    pruefen p (p.hin x) = some x := by
  unfold pruefen
  rw [p.korrekt]
  exact if_pos rfl

theorem nurBild [DecidableEq B] (p : Stufe A B) (b : B) (x : A) :
    pruefen p b = some x ↔ p.hin x = b := by
  constructor
  · unfold pruefen
    cases p.lies b with
    | none => intro h; cases h
    | some a =>
      change (if p.hin a = b then some a else none) = some x → _
      by_cases h : p.hin a = b
      · rw [if_pos h]
        intro e
        exact (congrArg p.hin (Option.some.inj e).symm).trans h
      · rw [if_neg h]
        intro e
        cases e
  · intro h
    rw [← h]
    exact treu p x

/-- Eine Anzeige in einer zweiten Sprache unmittelbar aus der geprüften
    ersten Anzeige erstellen. A ist hier der gemeinsame Bezugsraum. -/
def uebersetzen [DecidableEq B] (p : Stufe A B) (q : Stufe A C) (b : B) :
    Option C := (pruefen p b).map q.hin

theorem wechseln [DecidableEq B] (p : Stufe A B) (q : Stufe A C) (x : A) :
    uebersetzen p q (p.hin x) = some (q.hin x) := by
  unfold uebersetzen
  rw [treu]
  rfl

theorem umweg [DecidableEq B] [DecidableEq C]
    (p : Stufe A B) (q : Stufe A C) (r : Stufe A D) (b : B) :
    (uebersetzen p q b).bind (uebersetzen q r) = uebersetzen p r b := by
  change ((pruefen p b).map q.hin).bind (uebersetzen q r) =
    (pruefen p b).map r.hin
  cases pruefen p b with
  | none => rfl
  | some x => exact wechseln q r x

theorem beideRichtungen [DecidableEq B] [DecidableEq C]
    (p : Stufe A B) (q : Stufe A C) (b : B) :
    (uebersetzen p q b).bind (uebersetzen q p) = some b ↔ ∃ x, p.hin x = b := by
  rw [umweg]
  constructor
  · unfold uebersetzen
    cases pruefen p b with
    | none => intro h; cases h
    | some x => intro h; exact ⟨x,Option.some.inj h⟩
  · rintro ⟨x,rfl⟩
    exact wechseln p p x

/-- Die Semantik darf für die beiden Darstellungen unterschiedlich
    gelesen werden. Sie muss auf ihren Bildern denselben Bezugswert liefern. -/
theorem normalform (p : Stufe A B) (q : Stufe A C)
    (s : A → K) (l : B → K) (r : C → K)
    (hl : ∀ x, l (p.hin x) = s x) (hr : ∀ y, r (q.hin y) = s y) :
    (∀ x y, l (p.hin x) = r (q.hin y) ↔ x = y) ↔
    (∀ x y, s x = s y → x = y) := by
  constructor
  · intro h x y eq
    exact (h x y).mp ((hl x).trans (eq.trans (hr y).symm))
  · intro h x y
    rw [hl,hr]
    exact ⟨h x y,congrArg s⟩

/-- Die erste gültige Lesart in einer endlichen Liste. Eine vorangestellte
    unpassende Kennung soll kein zusätzliches Wissen vortäuschen. -/
def suche [DecidableEq B] (p : I → Stufe A B) (b : B) : List I → Option (I × A)
  | [] => none
  | i :: is =>
    match pruefen (p i) b with
    | some x => some (i,x)
    | none => suche p b is

theorem fund [DecidableEq B] (p : I → Stufe A B) (b : B) (ids : List I)
    {i : I} {x : A} (h : suche p b ids = some (i,x)) :
    i ∈ ids ∧ (p i).hin x = b := by
  induction ids with
  | nil => cases h
  | cons j js ih =>
    rw [suche] at h
    cases e : pruefen (p j) b with
    | none =>
      rw [e] at h
      exact ⟨List.Mem.tail _ (ih h).1,(ih h).2⟩
    | some y =>
      rw [e] at h
      have eq : (j,y) = (i,x) := Option.some.inj h
      cases eq
      exact ⟨List.Mem.head _,(nurBild _ _ _).mp e⟩

theorem vorhanden [DecidableEq B] (p : I → Stufe A B)
    (i : I) (x : A) (ids : List I) (hi : i ∈ ids) :
    ∃ j y, suche p ((p i).hin x) ids = some (j,y) := by
  induction ids with
  | nil => exact (List.not_mem_nil i hi).elim
  | cons j js ih =>
    rw [suche]
    cases e : pruefen (p j) ((p i).hin x) with
    | some y => exact ⟨j,y,rfl⟩
    | none =>
      cases hi with
      | head =>
        rw [treu] at e
        cases e
      | tail _ rest => exact ih rest

/-- Ohne die Wegkennung genügt für den Ursprung, dass sich bei jeder
    Überschneidung die ursprünglichen Objekte gleichen. -/
theorem ursprung [DecidableEq B] (p : I → Stufe A B) (ids : List I) :
    (∃ lesen : B → Option A, ∀ i ∈ ids, ∀ x, lesen ((p i).hin x) = some x) ↔
    (∀ i ∈ ids, ∀ j ∈ ids, ∀ x y, (p i).hin x = (p j).hin y → x = y) := by
  constructor
  · rintro ⟨lesen,h⟩ i hi j hj x y eq
    exact Option.some.inj ((h i hi x).symm.trans
      ((congrArg lesen eq).trans (h j hj y)))
  · intro h
    refine ⟨fun b => (suche p b ids).map Prod.snd, ?_⟩
    intro i hi x
    obtain ⟨j,y,e⟩ := vorhanden p i x ids hi
    have f := fund p _ ids e
    have g := h j f.1 i hi y x f.2
    change (suche p ((p i).hin x) ids).map Prod.snd = some x
    rw [e]
    exact congrArg some g

/-- Die gesamte Geschichte braucht bei unmarkierten Anzeigen paarweise
    disjunkte Bilder der tatsächlich verschiedenen Wegkennungen. -/
theorem verlauf [DecidableEq B] (p : I → Stufe A B) (ids : List I) :
    (∃ lesen : B → Option (I × A), ∀ i ∈ ids, ∀ x, lesen ((p i).hin x) = some (i,x)) ↔
    (∀ i ∈ ids, ∀ j ∈ ids, ∀ x y, (p i).hin x = (p j).hin y → i = j) := by
  constructor
  · rintro ⟨lesen,h⟩ i hi j hj x y eq
    exact congrArg Prod.fst (Option.some.inj ((h i hi x).symm.trans
      ((congrArg lesen eq).trans (h j hj y))))
  · intro h
    refine ⟨fun b => suche p b ids, ?_⟩
    intro i hi x
    obtain ⟨j,y,e⟩ := vorhanden p i x ids hi
    have f := fund p _ ids e
    have eq := h j f.1 i hi y x f.2
    subst j
    rw [trennt (p i) f.2] at e
    exact e

theorem gleicherAusgang (p : I → Stufe A B) {i j : I} (ne : i ≠ j)
    (x : A) (eq : (p i).hin x = (p j).hin x) (lesen : B → Option I) :
    ¬ (lesen ((p i).hin x) = some i ∧ lesen ((p j).hin x) = some j) := by
  rintro ⟨hi,hj⟩
  exact ne (Option.some.inj (hi.symm.trans ((congrArg lesen eq).trans hj)))

/-- Eine intakte Kennung wählt den richtigen Leser vor jeder Auswertung. -/
def markiert (p : I → Stufe A B) : Stufe (I × A) (I × B) where
  hin t := (t.1,(p t.1).hin t.2)
  lies t := ((p t.1).lies t.2).map (fun x => (t.1,x))
  korrekt := by
    rintro ⟨i,x⟩
    change ((p i).lies ((p i).hin x)).map (fun y => (i,y)) = some (i,x)
    rw [(p i).korrekt]
    rfl

theorem mitKennung (p : I → Stufe A B) (i : I) (x : A) :
    (markiert p).lies (i,(p i).hin x) = some (i,x) :=
  (markiert p).korrekt (i,x)

/-- Ein Bit wird je nach Weg unverändert oder invertiert weitergereicht.
    Beide Kodierungen haben für sich einen exakten Rückweg. -/
def bitweg : Bool → Stufe Bool Bool
  | false => ident Bool
  | true => ⟨Bool.not, fun b => some (!b), by intro b; cases b <;> rfl⟩

theorem zweiLeser :
    (¬ ∃ lesen : Bool → Option Bool,
      ∀ i ∈ [false,true], ∀ x, lesen ((bitweg i).hin x) = some x) := by
  intro h
  have wider := (ursprung bitweg [false,true]).mp h false (List.Mem.head _)
    true (List.Mem.tail _ (List.Mem.head _)) false true rfl
  cases wider

/-- Zwei gleich arbeitende Wege erhalten den Wert und verlieren
    ihre eigene Unterscheidbarkeit. -/
theorem gleicheWege :
    (∃ lesen : Bool → Option Bool, ∀ _i ∈ [false,true], ∀ x, lesen x = some x) ∧
    (¬ ∃ lesen : Bool → Option (Bool × Bool),
      ∀ i ∈ [false,true], ∀ x, lesen x = some (i,x)) := by
  refine ⟨⟨some,fun _ _ _ => rfl⟩, ?_⟩
  intro h
  have wider := (verlauf (A:=Bool) (B:=Bool) (fun _ => ident Bool) [false,true]).mp h
    false (List.Mem.head _) true (List.Mem.tail _ (List.Mem.head _)) false false rfl
  cases wider

end Wege

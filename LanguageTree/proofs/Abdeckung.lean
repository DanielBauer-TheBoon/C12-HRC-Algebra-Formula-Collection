/- Positive und negative Zertifikate für Beobachtergruppen.
   Eine Auswahl ist eine boolesche Mitgliedsfunktion. Es sind weder
   Aufzählung aller Auswahlen noch Obergrenzen für ihre Anzahl nötig. -/
namespace Abdeckung

variable {I J X K L : Type}

abbrev Auswahl (I : Type) := I → Bool
abbrev Tafel (I : Type) := Auswahl I → Prop
def teil (a b : Auswahl I) : Prop := ∀ i, a i → b i
def verein (a b : Auswahl I) : Auswahl I := fun i => a i || b i
def ohne (a b : Auswahl I) : Auswahl I := fun i => a i && !(b i)

def voll (f : I → X → K) (a : Auswahl I) : Prop :=
  ∀ x y, (∀ i, a i → f i x = f i y) → x = y
def zeuge (f : I → X → K) (a : Auswahl I) : Prop :=
  ∃ x y, x ≠ y ∧ ∀ i, a i → f i x = f i y

theorem transitiv {a b c : Auswahl I} (h : teil a b) (t : teil b c) :
    teil a c := fun i hi => t i (h i hi)

theorem aufwaerts {f : I → X → K} {a b : Auswahl I}
    (h : teil a b) (ok : voll f a) : voll f b :=
  fun x y e => ok x y (fun i hi => e i (h i hi))

theorem abwaerts {f : I → X → K} {a b : Auswahl I}
    (h : teil a b) (bad : zeuge f b) : zeuge f a := by
  obtain ⟨x,y,n,e⟩ := bad
  exact ⟨x,y,n,fun i hi => e i (h i hi)⟩

theorem widerspruch {f : I → X → K} {a : Auswahl I} (bad : zeuge f a) :
    ¬ voll f a := by
  obtain ⟨x,y,n,e⟩ := bad
  exact fun ok => n (ok x y e)

/-- Eine Vertreterliste darf eine Kennung durch jede andere mit derselben
    Gleichheitsrelation ersetzen. Konstante Anzeigen dürfen entfallen. -/
theorem vertreter (f : I → X → K) (g : J → X → L)
    (a : Auswahl I) (b : Auswahl J)
    (hin : ∀ i, a i → (∀ x y, f i x = f i y) ∨
      ∃ j, b j ∧ ∀ x y, g j x = g j y → f i x = f i y)
    (her : ∀ j, b j → ∃ i, a i ∧ ∀ x y, f i x = f i y → g j x = g j y) :
    voll f a ↔ voll g b := by
  constructor
  · intro ok x y e
    apply ok x y
    intro i hi
    rcases hin i hi with konst | ⟨j,hj,h⟩
    · exact konst x y
    · exact h x y (e j hj)
  · intro ok x y e
    apply ok x y
    intro j hj
    obtain ⟨i,hi,h⟩ := her j hj
    exact h x y (e i hi)

def positiv (P : Tafel I) (a : Auswahl I) : Prop :=
  ∃ p, P p ∧ teil p a
def negativ (N : Tafel I) (a : Auswahl I) : Prop :=
  ∃ n, N n ∧ teil a n
def deckt (P N : Tafel I) : Prop :=
  ∀ a, positiv P a ∨ negativ N a

/-- Ein Zweig deckt alle Auswahlen zwischen seiner unteren und oberen
    Schranke. Ein positives Blatt prüft die untere, ein negatives die obere.
    Eine Teilung entscheidet genau eine bislang freie Kennung. -/
inductive Baum [DecidableEq I] (P N : Tafel I) : Auswahl I → Auswahl I → Prop where
  | gut {u o} (h : positiv P u) : Baum P N u o
  | schlecht {u o} (h : negativ N o) : Baum P N u o
  | teilen {u o} (i : I) (frei : u i = false) (da : o i = true)
      (ja : Baum P N (fun j => if j = i then true else u j) o)
      (nein : Baum P N u (fun j => if j = i then false else o j)) :
      Baum P N u o

theorem bereich [DecidableEq I] {P N : Tafel I} {u o : Auswahl I}
    (baum : Baum P N u o) (a : Auswahl I) (lo : teil u a) (hi : teil a o) :
    positiv P a ∨ negativ N a := by
  induction baum with
  | gut h =>
    obtain ⟨p,hp,e⟩ := h
    exact .inl ⟨p,hp,transitiv e lo⟩
  | schlecht h =>
    obtain ⟨n,hn,e⟩ := h
    exact .inr ⟨n,hn,transitiv hi e⟩
  | teilen i _ _ _ _ ja nein =>
    cases m : a i with
    | true =>
      apply ja _ hi
      intro j hj
      by_cases eq : j = i
      · exact eq.symm ▸ m
      · dsimp only at hj
        rw [if_neg eq] at hj
        exact lo j hj
    | false =>
      apply nein lo
      intro j hj
      by_cases eq : j = i
      · subst j
        rw [m] at hj
        cases hj
      · dsimp only
        rw [if_neg eq]
        exact hi j hj

theorem wurzel [DecidableEq I] {P N : Tafel I}
    (baum : Baum P N (fun _ => false) (fun _ => true)) : deckt P N := by
  intro a
  exact bereich baum a (fun _ h => nomatch h) (fun _ _ => rfl)

/-- Die Vollständigkeit des Baums und die Prüfung seiner Blätter
    bilden getrennte Voraussetzungen. -/
structure Nachweis (f : I → X → K) (P N : Tafel I) : Prop where
  gut : ∀ p, P p → voll f p
  schlecht : ∀ n, N n → zeuge f n
  abgedeckt : deckt P N

variable {f : I → X → K} {P N : Tafel I}

theorem positivGenau (h : Nachweis f P N) (a : Auswahl I) :
    voll f a ↔ positiv P a := by
  constructor
  · intro ok
    rcases h.abgedeckt a with gut | ⟨n,hn,e⟩
    · exact gut
    · exact (widerspruch (abwaerts e (h.schlecht n hn)) ok).elim
  · rintro ⟨p,hp,e⟩
    exact aufwaerts e (h.gut p hp)

theorem negativGenau (h : Nachweis f P N) (a : Auswahl I) :
    (¬ voll f a) ↔ negativ N a := by
  constructor
  · intro fehlt
    rcases h.abgedeckt a with gut | schlecht
    · exact (fehlt ((positivGenau h a).mpr gut)).elim
    · exact schlecht
  · rintro ⟨n,hn,e⟩
    exact widerspruch (abwaerts e (h.schlecht n hn))

theorem gegenpaar (h : Nachweis f P N) (a : Auswahl I) :
    (¬ voll f a) ↔ zeuge f a := by
  constructor
  · intro fehlt
    obtain ⟨n,hn,e⟩ := (negativGenau h a).mp fehlt
    exact abwaerts e (h.schlecht n hn)
  · exact widerspruch

/-- Kennungen außerhalb jeder negativen Grenze sind die jeweils
    trennenden Kennungen für das dort hinterlegte Gegenpaar, sofern
    die negative Grenze alle nichttrennenden Kennungen enthält. -/
theorem schnitte (h : Nachweis f P N) (a : Auswahl I) :
    voll f a ↔ ∀ n, N n → ¬ teil a n := by
  constructor
  · intro ok n hn e
    exact (negativGenau h a).mpr ⟨n,hn,e⟩ ok
  · intro alle
    rcases h.abgedeckt a with gut | ⟨n,hn,e⟩
    · exact (positivGenau h a).mpr gut
    · exact (alle n hn e).elim

def antikette (T : Tafel I) : Prop :=
  ∀ a b, T a → T b → teil a b → teil b a

theorem minimale (h : Nachweis f P N) (anti : antikette P) (a : Auswahl I) :
    (voll f a ∧ ∀ b, teil b a → voll f b → teil a b) ↔
    ∃ p, P p ∧ teil p a ∧ teil a p := by
  constructor
  · rintro ⟨ok,min⟩
    obtain ⟨p,hp,e⟩ := (positivGenau h a).mp ok
    exact ⟨p,hp,e,min p e (h.gut p hp)⟩
  · rintro ⟨p,hp,e,t⟩
    refine ⟨aufwaerts e (h.gut p hp), ?_⟩
    intro b ba ok
    obtain ⟨q,hq,qb⟩ := (positivGenau h b).mp ok
    exact transitiv t (transitiv (anti q p hq hp (transitiv qb (transitiv ba t))) qb)

theorem maximale (h : Nachweis f P N) (anti : antikette N) (a : Auswahl I) :
    ((¬ voll f a) ∧ ∀ b, teil a b → (¬ voll f b) → teil b a) ↔
    ∃ n, N n ∧ teil a n ∧ teil n a := by
  constructor
  · rintro ⟨bad,max⟩
    obtain ⟨n,hn,e⟩ := (negativGenau h a).mp bad
    exact ⟨n,hn,e,max n e (widerspruch (h.schlecht n hn))⟩
  · rintro ⟨n,hn,e,t⟩
    refine ⟨widerspruch (abwaerts e (h.schlecht n hn)), ?_⟩
    intro b ab bad
    obtain ⟨m,hm,bm⟩ := (negativGenau h b).mp bad
    exact transitiv bm (transitiv (anti n m hn hm (transitiv t (transitiv ab bm))) t)

/-- Zu jeder verwendeten Kennung gibt es zwei verschiedene Startwörter,
    die beim Weglassen dieser Kennung zusammenfallen. Damit ist jede
    verwendete Kennung für die Eindeutigkeit innerhalb der Gruppe nötig. -/
theorem noetig (a : Auswahl I)
    (entfernen : ∀ i, a i → ∃ x y, x ≠ y ∧
      ∀ j, a j → j ≠ i → f j x = f j y)
    (b : Auswahl I) (ba : teil b a) (ok : voll f b) : teil a b := by
  intro i hi
  obtain ⟨x,y,n,e⟩ := entfernen i hi
  cases t : b i with
  | true => rfl
  | false =>
    apply False.elim
    apply n
    apply ok
    intro j hj
    apply e j (ba j hj)
    intro eq
    subst j
    rw [t] at hj
    cases hj

/-- Für jede fehlende Kennung wird eine vollständige Gruppe angegeben,
    die durch genau diese Ergänzung verfügbar wird. -/
theorem maximalitaet (a : Auswahl I)
    (zufuegen : ∀ i, a i = false → ∃ p, voll f p ∧
      ∀ j, p j → j = i ∨ a j = true)
    (b : Auswahl I) (ab : teil a b) (bad : ¬ voll f b) : teil b a := by
  intro i hi
  cases t : a i with
  | true => rfl
  | false =>
    obtain ⟨p,ok,e⟩ := zufuegen i t
    apply False.elim
    apply bad
    apply aufwaerts _ ok
    intro j hj
    rcases e j hj with eq | ha
    · exact eq.symm ▸ hi
    · exact ab j ha

theorem ergaenzen (h : Nachweis f P N) (a z : Auswahl I) :
    voll f (verein a z) ↔ ∃ p, P p ∧ teil (ohne p a) z := by
  have lokal : ∀ x y w : Bool, (w → (x || y) = true) ↔ ((w && !x) = true → y) := by decide
  refine (positivGenau h _).trans ?_
  constructor
  · rintro ⟨p,hp,e⟩
    refine ⟨p,hp,?_⟩
    exact fun i => (lokal (a i) (z i) (p i)).mp (e i)
  · rintro ⟨p,hp,e⟩
    refine ⟨p,hp,?_⟩
    exact fun i => (lokal (a i) (z i) (p i)).mpr (e i)

/-- Jede monotone Zusatzkostenfunktion lässt sich auf die Differenzen
    zu den positiven Gruppen beschränken. -/
theorem budget (h : Nachweis f P N) (a : Auswahl I) (kosten : Auswahl I → Nat)
    (mono : ∀ u v, teil u v → kosten u ≤ kosten v) (k : Nat) :
    (∃ z, voll f (verein a z) ∧ kosten z ≤ k) ↔
    ∃ p, P p ∧ kosten (ohne p a) ≤ k := by
  constructor
  · rintro ⟨z,ok,preis⟩
    obtain ⟨p,hp,e⟩ := (ergaenzen h a z).mp ok
    exact ⟨p,hp,Nat.le_trans (mono _ _ e) preis⟩
  · rintro ⟨p,hp,preis⟩
    exact ⟨ohne p a,(ergaenzen h _ _).mpr ⟨p,hp,fun _ hi => hi⟩,preis⟩

end Abdeckung

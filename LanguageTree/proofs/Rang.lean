import Bit

/- Endabhängige Ranglisten. Ein Eintrag beschreibt genau eine der zu
   unterscheidenden Entstehungsgeschichten. Der gesicherte Rang wird
   vor dem Zusammenfassen ermittelt und bleibt separat verfügbar. -/
namespace Rang

variable {H Y Z : Type} {n m q b : Nat} {xs : List H} {x y : H}

/-- Ist der Endwert gleich, bleibt auch jede Funktion dieses Werts gleich. -/
theorem nachlesen (ende : H → Y) (gleich : ende x = ende y) (g : Y → Z) :
    g (ende x) = g (ende y) :=
  congrArg g gleich

theorem keinRueckweg (ende : H → Y) (gleich : ende x = ende y) (anders : x ≠ y)
    (lesen : Y → Option H) :
    ¬ (lesen (ende x) = some x ∧ lesen (ende y) = some y) := by
  intro h
  exact anders (Option.some.inj (h.1.symm.trans ((nachlesen ende gleich lesen).trans h.2)))

/-- Ein b-Bit-Rang außerhalb der aktuellen Liste wird zurückgewiesen. -/
def lesen (xs : List H) (r : Fin (2^b)) := xs.get? r.val

theorem verwerfen (r : Fin (2^b)) : lesen xs r = none ↔ xs.length ≤ r.val :=
  List.get?_eq_none

theorem gueltig {r : Fin (2^b)} (h : lesen xs r = some x) : x ∈ xs :=
  List.get?_mem h

section Liste
variable [DecidableEq H]

/-- Index ab null. Für ein nicht enthaltenes Objekt ist das Ergebnis
    die Listenlänge. Die sichere Schnittstelle prüft die Mitgliedschaft. -/
def stelle (x : H) : List H → Nat
  | [] => 0
  | a :: l => if x = a then 0 else (stelle x l).succ

theorem eintragen (h : x ∈ xs) : xs.get? (stelle x xs) = some x := by
  induction xs with
  | nil => exact (List.not_mem_nil x h).elim
  | cons a l ih =>
    rw [stelle]
    by_cases eq : x = a
    · rw [if_pos eq,eq]
      exact List.get?_cons_zero
    · rw [if_neg eq,List.get?_cons_succ]
      exact ih ((List.mem_cons.mp h).resolve_left eq)

theorem bereich (h : x ∈ xs) : stelle x xs < xs.length := by
  obtain ⟨le,_⟩ := List.get?_eq_some.mp (eintragen h)
  exact le

theorem auslesen (einmal : xs.Nodup) {i : Nat} (h : xs.get? i = some x) :
    stelle x xs = i := by
  induction xs generalizing i with
  | nil => rw [List.get?_nil] at h; contradiction
  | cons a l ih =>
    obtain ⟨fehlt,ok⟩ := List.nodup_cons.mp einmal
    rw [stelle]
    cases i with
    | zero =>
      rw [List.get?_cons_zero] at h
      exact if_pos (Option.some.inj h).symm
    | succ i =>
      rw [List.get?_cons_succ] at h
      have ne : x ≠ a := fun e => fehlt (e ▸ List.get?_mem h)
      rw [if_neg ne,ih ok h]

/-- Eine freie Eingabe kann an einer fremden Geschichte oder zu
    geringer Breite scheitern. -/
def kodieren (b : Nat) (xs : List H) (x : H) : Option (Fin (2^b)) :=
  if _ : x ∈ xs then
    if h : stelle x xs < 2^b then some ⟨stelle x xs,h⟩ else none
  else none

theorem fremd (h : x ∉ xs) : kodieren b xs x = none := by
  rw [kodieren,dif_neg h]

theorem zuSchmal (h : 2^b ≤ stelle x xs) : kodieren b xs x = none := by
  unfold kodieren
  split
  · exact dif_neg (Nat.not_lt_of_ge h)
  · rfl

def marke (passt : xs.length ≤ 2^b) (h : x ∈ xs) : Fin (2^b) :=
  ⟨stelle x xs,Nat.lt_of_lt_of_le (bereich h) passt⟩

theorem schreiben (passt : xs.length ≤ 2^b) (h : x ∈ xs) :
    kodieren b xs x = some (marke passt h) := by
  have lt : stelle x xs < 2^b := (marke passt h).isLt
  rw [kodieren,dif_pos h,dif_pos lt]
  rfl

theorem links (passt : xs.length ≤ 2^b) (h : x ∈ xs) :
    lesen xs (marke passt h) = some x :=
  eintragen h

theorem rechts (einmal : xs.Nodup) (r : Fin (2^b)) (h : lesen xs r = some x) :
    kodieren b xs x = some r := by
  have eq := auslesen einmal h
  have lt : stelle x xs < 2^b := eq.symm ▸ r.isLt
  rw [kodieren,dif_pos (gueltig h),dif_pos lt]
  exact congrArg some (Fin.ext eq)

/-- Die Untergrenze gilt auch für eine frei gewählte Rangtabelle. -/
theorem noetig (einmal : xs.Nodup) (code : H → Fin (2^b))
    (zurueck : Fin (2^b) → Option H)
    (ok : ∀ u ∈ xs, zurueck (code u) = some u) : xs.length ≤ 2^b := by
  apply Bit.kapazitaet (fun i => code (xs.get i))
  intro i j eq
  have e := (ok _ (List.get_mem xs i.val i.isLt)).symm.trans
    ((congrArg zurueck eq).trans (ok _ (List.get_mem xs j.val j.isLt)))
  have a : stelle (xs.get i) xs = i.val := auslesen einmal (List.get?_eq_get i.isLt)
  have d : stelle (xs.get j) xs = j.val := auslesen einmal (List.get?_eq_get j.isLt)
  exact Fin.ext (a.symm.trans ((congrArg (fun w => stelle w xs) (Option.some.inj e)).trans d))

/-- Die Ausweichmarke 0 gilt nur außerhalb der zulässigen Eingabemenge.
    Dort liefert die geprüfte Schnittstelle kodieren stattdessen none. -/
def intern (b : Nat) (xs : List H) (x : H) : Fin (2^b) :=
  (kodieren b xs x).getD ⟨0,Nat.two_pow_pos b⟩

theorem rueck (passt : xs.length ≤ 2^b) (h : x ∈ xs) :
    lesen xs (intern b xs x) = some x := by
  rw [intern,schreiben passt h]
  exact links passt h

theorem listeGenau (einmal : xs.Nodup) :
    (∃ code : H → Fin (2^b), ∃ zurueck : Fin (2^b) → Option H,
      ∀ u ∈ xs, zurueck (code u) = some u) ↔ xs.length ≤ 2^b := by
  constructor
  · rintro ⟨k,z,ok⟩
    exact noetig einmal k z ok
  · intro passt
    exact ⟨intern b xs,lesen xs,fun _ h => rueck passt h⟩

/-- Der gleiche Vorrat von Rängen darf für unterschiedliche Endwerte
    wiederverwendet werden. Es genügt die größte Liste. -/
theorem proEndwert (ende : H → Y) (listen : Y → List H)
    (einmal : ∀ z, (listen z).Nodup)
    (stimmig : ∀ z u, u ∈ listen z → ende u = z) :
    (∃ code : H → Fin (2^b), ∃ zurueck : Y → Fin (2^b) → Option H,
      ∀ z, ∀ u ∈ listen z, zurueck (ende u) (code u) = some u) ↔
    ∀ z, (listen z).length ≤ 2^b := by
  constructor
  · rintro ⟨k,r,ok⟩ z
    apply noetig (einmal z) k (r z)
    intro u hu
    have e := ok z u hu
    rw [stimmig z u hu] at e
    exact e
  · intro passt
    refine ⟨fun u => intern b (listen (ende u)) u,fun z => lesen (listen z),?_⟩
    intro z u hu
    dsimp only
    rw [stimmig z u hu]
    exact rueck (passt z) hu

end Liste

/-- Die zweite Ziffer läuft im zusammengesetzten Rang am schnellsten. -/
def verbinden (i : Fin n) (j : Fin m) : Fin (n*m) :=
  ⟨j.val + i.val*m,by
    rw [Nat.add_comm]
    have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at h
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) h⟩

theorem radixPositiv (r : Fin (n*m)) : 0 < m := by
  apply Nat.pos_of_ne_zero
  intro h
  have u := r.isLt
  have hn : n*m = 0 := (congrArg (n * ·) h).trans (Nat.mul_zero n)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq hn) (Nat.zero_le _)) u


def trennen (r : Fin (n*m)) : Fin n × Fin m :=
  (⟨r.val / m,(Nat.div_lt_iff_lt_mul (radixPositiv r)).mpr r.isLt⟩,
   ⟨r.val % m,Nat.mod_lt _ (radixPositiv r)⟩)

theorem ziffern (i : Fin n) (j : Fin m) : trennen (verbinden i j) = (i,j) := by
  have h : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  apply Prod.ext
  · apply Fin.ext
    change (j.val + i.val*m) / m = i.val
    rw [Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  · apply Fin.ext
    change (j.val + i.val*m) % m = j.val
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]

theorem gesamt (r : Fin (n*m)) : verbinden (trennen r).1 (trennen r).2 = r := by
  apply Fin.ext
  change r.val%m + r.val/m*m = r.val
  rw [Nat.mul_comm (r.val/m) m,Nat.mod_add_div]

theorem klammern (i : Fin n) (j : Fin m) (k : Fin q) :
    (verbinden (verbinden i j) k).val = (verbinden i (verbinden j k)).val := by
  change k.val + (j.val+i.val*m)*q = (k.val+j.val*q)+i.val*(m*q)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem produktGenau :
    (∃ code : Fin n → Fin m → Fin (2^b), ∃ zurueck : Fin (2^b) → Option (Fin n × Fin m),
      ∀ i j, zurueck (code i j) = some (i,j)) ↔ n*m ≤ 2^b := by
  constructor
  · rintro ⟨k,z,ok⟩
    apply Bit.kapazitaet (fun r : Fin (n*m) => k (trennen r).1 (trennen r).2)
    intro u v eq
    have h := (ok (trennen u).1 (trennen u).2).symm.trans
      ((congrArg z eq).trans (ok (trennen v).1 (trennen v).2))
    have same : trennen u = trennen v := Option.some.inj h
    exact (gesamt u).symm.trans ((congrArg (fun t : Fin n × Fin m => verbinden t.1 t.2) same).trans (gesamt v))
  · intro passt
    refine ⟨fun i j => ⟨(verbinden i j).val,Nat.lt_of_lt_of_le (verbinden i j).isLt passt⟩,
      fun r => if h : r.val < n*m then some (trennen (n:=n) (m:=m) ⟨r.val,h⟩) else none,?_⟩
    intro i j
    dsimp only
    rw [dif_pos (verbinden i j).isLt]
    exact congrArg some (ziffern i j)






















end Rang

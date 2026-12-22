import Schutz

/- K is one fallible symbol. Each reader contributes one further symbol.
   A start may have several admissible K values. Recovery refers to the
   start, not to the hidden choice of plan or to the original K value. -/
namespace KSchutz
open Schutz

variable {K A X : Type} [DecidableEq K] [DecidableEq A]
  {w z : List A} {k l : K} {d a b s : Nat}

def paket (k : K) (w : List A) : List (Sum K A) := Sum.inl k :: w.map Sum.inr

theorem zeilen (K : Type) [DecidableEq K] (w z : List A) :
    abstand (w.map (Sum.inr (α:=K))) (z.map Sum.inr) = abstand w z := by
  induction w generalizing z with
  | nil => rfl
  | cons u us ih =>
    cases z with
    | nil => rfl
    | cons v vs => simp only [List.map_cons,abstand,ih,anders,Sum.inr.injEq]

theorem zerlegung (k l : K) (w z : List A) :
    abstand (paket k w) (paket l z) = anders k l + abstand w z := by
  simp only [paket,abstand,zeilen,anders,Sum.inl.injEq]

theorem loeschen (h : d ≤ abstand (paket k w) (paket l z)) :
    d-1 ≤ abstand w z := by
  rw [zerlegung,anders] at h
  split at h <;> omega

theorem loeschregel {P Q : K → Prop} (hp : ∃ k, P k) (hq : ∃ l, Q l) :
    (∀ k l, P k → Q l → d ≤ abstand (paket k w) (paket l z)) ↔
      d-1 ≤ abstand w z ∧ ((∃ t, P t ∧ Q t) → d ≤ abstand w z) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hq
    refine ⟨loeschen (h i j hi hj),?_⟩
    rintro ⟨t,pt,qt⟩
    simpa only [zerlegung,gleichNull,Nat.zero_add] using h t t pt qt
  · rintro ⟨h,hh⟩ i j pi qj
    rw [zerlegung,anders]
    by_cases e : i = j
    · subst j
      rw [if_pos rfl,Nat.zero_add]
      exact hh ⟨i,pi,qj⟩
    · rw [if_neg e]
      omega

def stufe (P Q : K → Prop) (w z : List A) (d rest : Nat) : Prop :=
  (∀ i j, P i → Q j → d ≤ abstand (paket i w) (paket j z)) ↔
    rest ≤ abstand w z ∧ ((∃ t, P t ∧ Q t) → d ≤ abstand w z)

theorem staffel {P Q : K → Prop} (hp : ∃ k, P k) (hq : ∃ l, Q l) :
    stufe P Q w z 1 0 ∧ stufe P Q w z 2 1 ∧ stufe P Q w z 3 2 ∧ stufe P Q w z 4 3 :=
  ⟨loeschregel (d:=1) hp hq,loeschregel (d:=2) hp hq,
   loeschregel (d:=3) hp hq,loeschregel (d:=4) hp hq⟩

theorem vier {P Q : K → Prop} (pk : P k) (ql : Q l)
    (grund : 3 ≤ abstand w z) (zusatz : (∃ t, P t ∧ Q t) → 4 ≤ abstand w z) :
    4 ≤ abstand (paket k w) (paket l z) :=
  (loeschregel (P:=P) (Q:=Q) ⟨k,pk⟩ ⟨l,ql⟩).mpr ⟨grund,zusatz⟩ k l pk ql

theorem getrennteStarts {r : List (Option (Sum K A))}
    (h : d ≤ abstand (paket k w) (paket l z)) (budget : a+b+s < d)
    (hu : passt (paket k w) r a s) (hv : passt (paket l z) r b s) : False :=
  Nat.not_lt_of_ge (Nat.le_trans h (notwendig ⟨r,hu,hv⟩)) budget

theorem fuenfLeser [DecidableEq X] (g : X → List A) (ok : X → K → Prop)
    (fuenf : ∀ x, (g x).length = 5)
    (grund : ∀ x y, x ≠ y → 3 ≤ abstand (g x) (g y))
    (zusatz : ∀ x y, x ≠ y → (∃ t, ok x t ∧ ok y t) → 4 ≤ abstand (g x) (g y))
    {x y : X} {r : List (Option (Sum K A))}
    (hx : ok x k) (hy : ok y l) (px : passt (paket k (g x)) r 1 1)
    (py : passt (paket l (g y)) r 1 1) : x = y ∧ r.length = 6 := by
  have len := px.1.symm
  simp only [paket,List.length_cons,List.length_map,fuenf] at len
  refine ⟨?_,len⟩
  by_cases same : x = y
  · exact same
  · exact (getrennteStarts (vier (P:=ok x) (Q:=ok y) hx hy
      (grund x y same) (zusatz x y same)) (by decide) px py).elim

end KSchutz

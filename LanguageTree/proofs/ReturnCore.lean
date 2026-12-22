import Std

/- Three return questions on finite sets of candidates.
   Each row carries the word, the construction and the route in that order.
   Equal identifiers must denote equal objects within the chosen catalogue.
   A construction identifier is global, not merely a rank local to a word.
   The caller supplies the rows satisfying all accepted observations. -/
namespace ReturnCore

inductive Status where
  | incompatible
  | unique
  | ambiguous
  deriving Repr, DecidableEq, BEq

/-- Count distinct possibilities only up to the second distinct value. -/
def classify {α : Type} [DecidableEq α] (xs : List α) : Status :=
  match xs with
  | [] => .incompatible
  | a :: rest => if ∃ b ∈ rest, b ≠ a then .ambiguous else .unique

abbrev Case := Nat × Nat × Nat
abbrev Report := Status × Status × Status

/-- Form the three projections of the same surviving rows. -/
def report (xs : List Case) : Report :=
  (classify (xs.map Prod.fst),
   classify (xs.map fun p => p.2.1),
   classify (xs.map fun p => p.2.2))

section Classification
variable {α : Type} [DecidableEq α] {xs ys : List α}

theorem incompatible_iff : classify xs = .incompatible ↔ xs = [] := by
  cases xs with
  | nil => simp [classify]
  | cons a rest =>
    simp only [classify]
    split <;> simp

theorem unique_iff :
    classify xs = .unique ↔ ∃ x ∈ xs, ∀ y ∈ xs, y = x := by
  cases xs with
  | nil => simp [classify]
  | cons a rest =>
    constructor
    · intro h
      refine ⟨a, List.mem_cons_self _ _, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · by_cases eq : y = a
        · exact eq
        · have two : ∃ b ∈ rest, b ≠ a := ⟨y,hy,eq⟩
          simp [classify,two] at h
    · rintro ⟨x,_,hx⟩
      have one : ¬ ∃ b ∈ rest, b ≠ a := by
        rintro ⟨b,hb,ne⟩
        exact ne ((hx b (List.mem_cons_of_mem _ hb)).trans
          (hx a (List.mem_cons_self _ _)).symm)
      unfold classify
      exact if_neg one

theorem ambiguous_iff :
    classify xs = .ambiguous ↔ ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y := by
  constructor
  · intro h
    cases xs with
    | nil => contradiction
    | cons a rest =>
      by_cases two : ∃ b ∈ rest, b ≠ a
      · obtain ⟨b,hb,ne⟩ := two
        exact ⟨b,List.mem_cons_of_mem _ hb,a,List.mem_cons_self _ _,ne⟩
      · simp only [classify] at h
        rw [if_neg two] at h
        contradiction
  · rintro ⟨x,hx,y,hy,ne⟩
    cases e : classify xs with
    | incompatible =>
      rw [incompatible_iff.mp e] at hx
      contradiction
    | unique =>
      obtain ⟨z,_,hz⟩ := unique_iff.mp e
      exact False.elim (ne ((hz x hx).trans (hz y hy).symm))
    | ambiguous => rfl

/-- Equivalent membership suffices even if multiplicities or order change. -/
theorem classify_congr (same : ∀ x, x ∈ xs ↔ x ∈ ys) : classify xs = classify ys := by
  cases h : classify xs with
  | incompatible =>
    symm
    apply incompatible_iff.mpr
    rw [incompatible_iff.mp h] at same
    cases ys with
    | nil => rfl
    | cons b bs =>
      have bad := (same b).mpr (List.mem_cons_self _ _)
      contradiction
  | unique =>
    obtain ⟨x,hx,agree⟩ := unique_iff.mp h
    exact (unique_iff.mpr
      ⟨x,(same x).mp hx,fun y hy => agree y ((same y).mpr hy)⟩).symm
  | ambiguous =>
    obtain ⟨x,hx,y,hy,ne⟩ := ambiguous_iff.mp h
    exact (ambiguous_iff.mpr
      ⟨x,(same x).mp hx,y,(same y).mp hy,ne⟩).symm

/-- Two distinct survivors were already candidates before restriction. -/
theorem ambiguous_before (subset : ∀ x, x ∈ ys → x ∈ xs)
    (h : classify ys = .ambiguous) : classify xs = .ambiguous := by
  obtain ⟨x,hx,y,hy,ne⟩ := ambiguous_iff.mp h
  exact ambiguous_iff.mpr ⟨x,subset x hx,y,subset y hy,ne⟩

theorem unique_after (subset : ∀ x, x ∈ ys → x ∈ xs) (nonempty : ys ≠ [])
    (h : classify xs = .unique) : classify ys = .unique := by
  cases e : classify ys with
  | incompatible => exact False.elim (nonempty (incompatible_iff.mp e))
  | ambiguous =>
    have bad := ambiguous_before subset e
    rw [h] at bad
    contradiction
  | unique => rfl

end Classification

section Projections
variable {cs ds : List Case}

theorem projection_incompatible_iff (f : Case → Nat) :
    classify (cs.map f) = .incompatible ↔ cs = [] := by
  rw [incompatible_iff]
  cases cs <;> simp

theorem projection_unique_iff (f : Case → Nat) :
    classify (cs.map f) = .unique ↔ ∃ x ∈ cs, ∀ y ∈ cs, f y = f x := by
  rw [unique_iff]
  constructor
  · rintro ⟨u,hu,agree⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact ⟨x,hx,fun y hy => agree _ (List.mem_map.mpr ⟨y,hy,rfl⟩)⟩
  · rintro ⟨x,hx,agree⟩
    refine ⟨f x,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    intro u hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
    exact agree y hy

theorem projection_ambiguous_iff (f : Case → Nat) :
    classify (cs.map f) = .ambiguous ↔ ∃ x ∈ cs, ∃ y ∈ cs, f x ≠ f y := by
  rw [ambiguous_iff]
  constructor
  · rintro ⟨u,hu,v,hv,ne⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    exact ⟨x,hx,y,hy,ne⟩
  · rintro ⟨x,hx,y,hy,ne⟩
    exact ⟨f x,List.mem_map.mpr ⟨x,hx,rfl⟩,f y,List.mem_map.mpr ⟨y,hy,rfl⟩,ne⟩

theorem projection_congr (f : Case → Nat) (same : ∀ x, x ∈ cs ↔ x ∈ ds) :
    classify (cs.map f) = classify (ds.map f) := by
  apply classify_congr
  intro u
  rw [List.mem_map,List.mem_map]
  exact exists_congr fun x => and_congr (same x) Iff.rfl

theorem filter_unique (f : Case → Nat) (accept : Case → Bool)
    (h : classify (cs.map f) = .unique) (survives : cs.filter accept ≠ []) :
    classify ((cs.filter accept).map f) = .unique := by
  apply unique_after _ _ h
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact List.mem_map.mpr ⟨x,(List.mem_filter.mp hx).1,rfl⟩
  · cases e : cs.filter accept with
    | nil => exact False.elim (survives e)
    | cons => simp

theorem report_congr (same : ∀ x, x ∈ cs ↔ x ∈ ds) : report cs = report ds := by
  unfold report
  rw [projection_congr Prod.fst same,projection_congr (fun p => p.2.1) same,
      projection_congr (fun p => p.2.2) same]

theorem report_reverse : report cs.reverse = report cs :=
  report_congr (fun _ => List.mem_reverse)

theorem report_duplicate (x : Case) (h : x ∈ cs) : report (x :: cs) = report cs := by
  apply report_congr
  intro y
  rw [List.mem_cons]
  exact ⟨fun hy => hy.elim (fun e => e.symm ▸ h) id, Or.inr⟩

/-- Empty evidence after a joint test disqualifies every projection.
    For independent partial diagnoses, run report before each new filter. -/
theorem any_incompatible_iff :
    ((report cs).1 = .incompatible ∨ (report cs).2.1 = .incompatible ∨
      (report cs).2.2 = .incompatible) ↔ cs = [] := by
  simp only [report,projection_incompatible_iff,or_self]

theorem all_incompatible_iff :
    report cs = (.incompatible,.incompatible,.incompatible) ↔ cs = [] := by
  constructor
  · intro h
    apply any_incompatible_iff.mp
    exact Or.inl (congrArg Prod.fst h)
  · intro h
    rw [h]
    rfl

/-- A global construction identity must determine its evaluated word.
    Nothing here assumes that a route fixes the word or conversely. -/
def ConstructionFunctional (xs : List Case) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, x.2.1 = y.2.1 → x.1 = y.1

theorem construction_word (functional : ConstructionFunctional cs)
    (h : (report cs).2.1 = .unique) : (report cs).1 = .unique := by
  obtain ⟨x,hx,agree⟩ := (projection_unique_iff (fun q => q.2.1)).mp h
  exact (projection_unique_iff Prod.fst).mpr
    ⟨x,hx,fun y hy => functional y hy x hx (agree y hy)⟩

end Projections
end ReturnCore

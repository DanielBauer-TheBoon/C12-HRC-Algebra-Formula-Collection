import Std

/- HRC-Q, Kompendium 002, README "Die drei Zählungen".
   The first four functions reproduce Bruecke.zaehler, Bruecke.teile,
   Zaehlkreis.platz and Zaehlkreis.station. The twelve-position counter
   and the four stations are archived conventions. The mapping to six
   phases below is a new, explicit interface agreement. Its labels say
   nothing about elapsed time or about the state period of a specific word. -/
namespace CounterOrigin

def counter (r k : Nat) := 12*r+k
def splitCounter (n : Nat) := (n/12,n%12)
def place (n : Nat) := n%12
def station (n : Nat) := n%4

/-- Count completed K1, W1, K2, W2 passes from counter zero, modulo three. -/
def passTag (n : Nat) := n/4%3

/-- Interface convention. One counted station transition advances one
    phase. The phase at the first observation is supplied separately. -/
def phased (initial steps : Nat) := (initial + steps)%6
def phase (n : Nat) := n%6

def OneStep (read : Nat → Nat) (initial : Nat) : Prop :=
  read 0 = initial % 6 ∧ ∀ k, read (k+1) = (read k + 1)%6

theorem oneStep_iff (read : Nat → Nat) (initial : Nat) :
    OneStep read initial ↔ ∀ k, read k = phased initial k := by
  constructor
  · intro h k
    induction k with
    | zero => exact h.1
    | succ k ih =>
      rw [h.2 k, ih]
      unfold phased
      omega
  · intro h
    refine ⟨h 0,?_⟩
    intro k
    rw [h (k+1),h k]
    unfold phased
    omega

theorem fullCounter (n : Nat) :
    counter (splitCounter n).1 (splitCounter n).2 = n ∧
    station n = place n % 4 ∧ phase n = place n % 6 := by
  unfold counter splitCounter station place phase
  exact ⟨by omega,by omega,by omega⟩

theorem counterParts (r k : Nat) (hk : k < 12) :
    splitCounter (counter r k) = (r,k) ∧ phase (counter r k) = k%6 := by
  unfold splitCounter counter phase
  rw [Prod.mk.injEq]
  exact ⟨⟨by omega,by omega⟩,by omega⟩

/-- Knowing the initial full counter and its phase recovers the phase at
    any later full counter. Earlier values must be rejected before subtraction. -/
theorem knownStart (read : Nat → Nat) (initial start finish : Nat)
    (step : OneStep read initial) (ok : start ≤ finish) :
    read (finish - start) = phased initial (finish - start) ∧
    start + (finish - start) = finish ∧
    ∀ k, start + k = finish → k = finish - start := by
  exact ⟨(oneStep_iff _ _).mp step _, by omega, by intro k hk; omega⟩

def recoverAt (start finish initial : Nat) : Option Nat :=
  if start ≤ finish then some (phased initial (finish-start)) else none

theorem recoverAt_iff (start finish initial p : Nat) :
    recoverAt start finish initial = some p ↔
      ∃ k, start+k = finish ∧ phased initial k = p := by
  constructor
  · intro h
    unfold recoverAt at h
    split at h
    · exact ⟨finish-start,by omega,Option.some.inj h⟩
    · contradiction
  · rintro ⟨k,rfl,rfl⟩
    unfold recoverAt
    rw [if_pos (by omega),Nat.add_sub_cancel_left]

theorem calibrated (start finish : Nat) (h : start ≤ finish) :
    recoverAt start finish (phase start) = some (phase finish) := by
  apply (recoverAt_iff _ _ _ _).mpr
  exact ⟨finish-start,by omega,by unfold phased phase; omega⟩

theorem arbitraryOffset (n p : Nat) (hp : p < 6) :
    ∃ initial < 6, phased initial n = p := by
  refine ⟨(p+6-n%6)%6,by omega,?_⟩
  unfold phased
  omega

theorem sameStationAndPhase (n m : Nat) :
    (station n = station m ∧ phase n = phase m) ↔ place n = place m := by
  unfold station phase place
  constructor
  · rintro ⟨a,b⟩
    omega
  · intro h
    exact ⟨by omega,by omega⟩

theorem firstJointReturn (n k : Nat) :
    (station (n+k) = station n ∧ phase (n+k) = phase n) ↔ 12 ∣ k := by
  rw [sameStationAndPhase,Nat.dvd_iff_mod_eq_zero]
  unfold place
  constructor <;> intro h <;> omega

theorem sameLabelsDifferentCounters (n : Nat) :
    station (n+12) = station n ∧ phase (n+12) = phase n ∧
    splitCounter (n+12) ≠ splitCounter n := by
  unfold station phase splitCounter
  rw [Ne,Prod.mk.injEq]
  refine ⟨by omega,by omega,?_⟩
  rintro ⟨h,_⟩
  omega

/-- At offset zero, only 12 of the 24 formal pairs occur.
    Each station admits exactly three phases, each phase two stations. -/
def grid : List (Nat × Nat) :=
  (List.range 12).map (fun n => (station n,phase n))

theorem gridExact :
    grid = [(0,0),(1,1),(2,2),(3,3),(0,4),(1,5),(2,0),(3,1),
            (0,2),(1,3),(2,4),(3,5)] ∧ grid.Nodup ∧ grid.length = 12 := by decide

theorem fibres :
    (List.range 4).map (fun s => (grid.filter (fun v => v.1 == s)).length)
      = [3,3,3,3] ∧
    (List.range 6).map (fun p => (grid.filter (fun v => v.2 == p)).length)
      = [2,2,2,2,2,2] := by decide

theorem compatible (s p : Nat) :
    (∃ n < 12, station n = s ∧ phase n = p) ↔
      s < 4 ∧ p < 6 ∧ s%2 = p%2 := by
  constructor
  · rintro ⟨n,_,rfl,rfl⟩
    unfold station phase
    exact ⟨by omega,by omega,by omega⟩
  · rintro ⟨hs,hp,h⟩
    by_cases small : p%4 = s
    · exact ⟨p,by omega,small,by unfold phase; omega⟩
    · exact ⟨p+6,by omega,by unfold station; omega,by unfold phase; omega⟩

/-- Three possible tags reconstruct the local place, hence any phase
    under a known offset. The full round number still has to be retained. -/
theorem stationTag (initial n : Nat) :
    passTag n < 3 ∧ station n + 4*passTag n = place n ∧
    phased initial (station n + 4*passTag n) = phased initial n := by
  unfold passTag station place phased
  exact ⟨by omega,by omega,by omega⟩

theorem phaseTag (n : Nat) :
    n/6%2 < 2 ∧ phase n + 6*(n/6%2) = place n ∧
    station (phase n + 6*(n/6%2)) = station n := by
  unfold phase station place
  exact ⟨by omega,by omega,by omega⟩

theorem fromStationMinimum (initial width : Nat) (tag : Nat → Nat)
    (read : Nat → Nat → Nat)
    (fits : ∀ n, tag n < 2^width)
    (correct : ∀ n, read (station n) (tag n) = phased initial n) :
    2 ≤ width := by
  have diff : ∀ i j, station i = station j → phased initial i ≠ phased initial j →
      tag i ≠ tag j := by
    intro i j e ne h
    exact ne (by rw [← correct i,← correct j,e,h])
  have d1 := diff 0 4 rfl (by unfold phased; omega)
  have d2 := diff 0 8 rfl (by unfold phased; omega)
  have d3 := diff 4 8 rfl (by unfold phased; omega)
  by_cases h : 2 ≤ width
  · exact h
  · have small : 2^width ≤ 2 := by
      have hw : width = 0 ∨ width = 1 := by omega
      rcases hw with rfl | rfl <;> decide
    have := fits 0
    have := fits 4
    have := fits 8
    omega

theorem fromPhaseMinimum (width : Nat) (tag : Nat → Nat)
    (read : Nat → Nat → Nat)
    (fits : ∀ n, tag n < 2^width)
    (correct : ∀ n, read (phase n) (tag n) = station n) :
    1 ≤ width := by
  by_cases h : width = 0
  · subst width
    have e : tag 0 = tag 6 := by
      have h0 := fits 0
      have h6 := fits 6
      simp only [Nat.pow_zero] at h0 h6
      omega
    have bad : station 0 = station 6 := by
      rw [← correct 0,← correct 6,e]
      rfl
    contradiction
  · omega

/-- A repeated inner plan (including any fixed triple of depths)
    cannot separate left-over phase candidates at a repeated station. -/
theorem fixedPlanFails {A : Type} (profile : A) (initial : Nat)
    (read : Nat → A → Nat) :
    ¬ ∀ n, read (station n) profile = phased initial n := by
  intro h
  have e : phased initial 0 = phased initial 4 := by
    rw [← h 0,← h 4]
    rfl
  unfold phased at e
  omega

/-- Different conventions can start at zero but label the same station
    differently. Advancing once per completed pass is not the one-step rule. -/
theorem alternativeRate :
    (0/4)%6 = phase 0 ∧ (4/4)%6 ≠ phase 4 ∧
    ¬ OneStep (fun n => (n/4)%6) 0 := by
  refine ⟨rfl,by decide,?_⟩
  intro h
  have contra := (oneStep_iff _ _).mp h 4
  contradiction

theorem unknownOriginSuffices (initial n : Nat) :
    initial%6 < 2^3 ∧ phased (initial%6) n = phased initial n := by
  unfold phased
  rw [show (2:Nat)^3 = 8 by decide]
  exact ⟨by omega,by omega⟩

/-- Even a known full counter n cannot compensate an arbitrary missing
    initial phase. A fixed-width binary supplement needs three bits. -/
theorem unknownOriginMinimum (n width : Nat) (tag read : Nat → Nat)
    (fits : ∀ i < 6, tag i < 2^width)
    (correct : ∀ i < 6, read (tag i) = phased i n) :
    3 ≤ width := by
  by_cases h : 3 ≤ width
  · exact h
  · have small : 2^width ≤ 4 := by
      have hw : width = 0 ∨ width = 1 ∨ width = 2 := by omega
      rcases hw with rfl | rfl | rfl <;> decide
    have diff : ∀ i < 6, ∀ j < 6, i ≠ j → tag i ≠ tag j := by
      intro i hi j hj ne eq
      have same : phased i n = phased j n := by
        rw [← correct i hi,← correct j hj,eq]
      unfold phased at same
      omega
    have a := fits 0 (by decide)
    have b := fits 1 (by decide)
    have c := fits 2 (by decide)
    have d := fits 3 (by decide)
    have e := fits 4 (by decide)
    have ab := diff 0 (by decide) 1 (by decide) (by decide)
    have ac := diff 0 (by decide) 2 (by decide) (by decide)
    have ad := diff 0 (by decide) 3 (by decide) (by decide)
    have ae := diff 0 (by decide) 4 (by decide) (by decide)
    have bc := diff 1 (by decide) 2 (by decide) (by decide)
    have bd := diff 1 (by decide) 3 (by decide) (by decide)
    have be := diff 1 (by decide) 4 (by decide) (by decide)
    have cd := diff 2 (by decide) 3 (by decide) (by decide)
    have ce := diff 2 (by decide) 4 (by decide) (by decide)
    have de := diff 3 (by decide) 4 (by decide) (by decide)
    omega

/-- Known starting station and known starting phase, but no step count.
    A record of the final station alone is still insufficient. -/
theorem hiddenSteps (start initial : Nat) :
    station start = station (start+4) ∧
    recoverAt start start initial ≠ recoverAt start (start+4) initial := by
  unfold station recoverAt phased
  rw [if_pos (by omega),if_pos (by omega),Ne,Option.some.injEq]
  exact ⟨by omega,by omega⟩

theorem depthExample :
    station 0 = station 4 ∧ station 4 = station 8 ∧
    phase 0 = 0 ∧ phase 4 = 4 ∧ phase 8 = 2 ∧
    ¬ ∃ lookup : Nat → (Nat × Nat × Nat) → Nat,
        ∀ n, lookup (station n) (4,2,1) = phased 0 n := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  rintro ⟨lookup,h⟩
  exact fixedPlanFails (4,2,1) 0 lookup h

end CounterOrigin

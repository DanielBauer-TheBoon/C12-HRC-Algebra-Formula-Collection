import CounterOrigin
import PhaseCheck

/- The agreed forward measurement is a common left rotation of two
   six-entry rows. The rotation count is supplied by the OneStep
   convention, not inferred from a word, a signal or a depth plan.
   The original full counter and the phase at that counter are known.
   Reversing a rotation restores the rows. To restore a word one must
   also know that its unrotated rows determine it on the chosen domain. -/
namespace BindOrigin
open CounterOrigin PhaseCheck Observation
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def Six (r : Reading) : Prop := r.1.length = 6 ∧ r.2.length = 6

def receive (clock : Nat → Nat) (start finish : Nat) (r : Reading) : Reading :=
  shift r (clock (finish - start))

def undoAt (start finish initial : Nat) (r : Reading) : Option Reading :=
  (recoverAt start finish initial).map (fun p => shift r (6-p))

theorem reverseSix (r : Reading) (hr : Six r) (p : Nat) :
    shift (shift r p) (6-p) = r := by
  have inv := shiftBack r p (hr.1.trans hr.2.symm)
  rw [hr.1] at inv
  exact inv

theorem beforeStart (start finish initial : Nat) (h : finish < start) (r : Reading) :
    undoAt start finish initial r = none := by
  unfold undoAt recoverAt
  rw [if_neg (by omega)]
  rfl

theorem restore (clock : Nat → Nat) (start finish initial : Nat)
    (step : OneStep clock initial) (ok : start ≤ finish)
    (r : Reading) (hr : Six r) :
    undoAt start finish initial (receive clock start finish r) = some r := by
  have h : recoverAt start finish initial = some (clock (finish-start)) := by
    apply (recoverAt_iff _ _ _ _).mpr
    exact ⟨finish-start,by omega,((oneStep_iff _ _).mp step _).symm⟩
  unfold undoAt receive
  rw [h]
  exact congrArg some (reverseSix r hr _)

/-- The clocks can even be written differently if governed by the same
    initial phase and advance rule. Both full endpoints must agree. -/
theorem injective (clock₁ clock₂ : Nat → Nat) (start finish initial : Nat)
    (step₁ : OneStep clock₁ initial) (step₂ : OneStep clock₂ initial)
    (ok : start ≤ finish) (r s : Reading) (hr : Six r) (hs : Six s)
    (same : receive clock₁ start finish r = receive clock₂ start finish s) : r = s := by
  have h := restore clock₁ start finish initial step₁ ok r hr
  rw [same,restore clock₂ start finish initial step₂ ok s hs] at h
  exact (Option.some.inj h).symm

theorem sixProfile (w : Nat) : Six (profile w) := by
  simp [Six,profile,states]

theorem referenceStep : OneStep phase 0 := by
  apply (oneStep_iff _ _).mpr
  intro k
  unfold phase phased
  rw [Nat.zero_add]

/-- Same full start 0, same initial phase 0, same observed end station K1,
    distinct full ends 8 and 12. The two ordered records both have rank 1
    as checked in PhaseCheck.rankOne. -/
theorem collisionAtStation :
    station 8 = station 12 ∧
    receive phase 0 8 (profile 0x033F) = profile 0x3F0C ∧
    receive phase 0 12 (profile 0x3F0C) = profile 0x3F0C ∧
    undoAt 0 8 0 (profile 0x3F0C) = some (profile 0x033F) ∧
    undoAt 0 12 0 (profile 0x3F0C) = some (profile 0x3F0C) := by
  have a : receive phase 0 8 (profile 0x033F) = profile 0x3F0C := jointCollision.1
  have b : receive phase 0 12 (profile 0x3F0C) = profile 0x3F0C := by decide
  have x := restore phase 0 8 0 referenceStep (by decide) _ (sixProfile 0x033F)
  have y := restore phase 0 12 0 referenceStep (by decide) _ (sixProfile 0x3F0C)
  rw [a] at x
  rw [b] at y
  exact ⟨rfl,a,b,x,y⟩

theorem sameFullEndSeparates (clock : Nat → Nat) (start finish initial : Nat)
    (step : OneStep clock initial) (ok : start ≤ finish) :
    receive clock start finish (profile 0x033F) ≠
      receive clock start finish (profile 0x3F0C) := by
  intro h
  have bad := injective _ _ _ _ _ step step ok _ _ (sixProfile _) (sixProfile _) h
  exact (by decide : profile 0x033F ≠ profile 0x3F0C) bad

/-- The different initial phases below give the same reading and the
    same full endpoints. The calibration premise cannot simply be dropped. -/
theorem unknownInitial :
    OneStep (phased 4) 4 ∧
    receive phase 0 8 (profile 0x033F) =
      receive (phased 4) 0 8 (profile 0x3F0C) := by
  exact ⟨(oneStep_iff _ _).mpr (fun _ => rfl),by decide⟩

/-- The two-word counterexample with order rank 1 from PhaseCheck.
    The receiver sees only the common rotated rows, endpoints, phase
    calibration and rank. Its two admissible words are specified here. -/
def exampleRead (start finish initial rank : Nat) (r : Reading) : Option (Nat × Nat) := do
  let base ← undoAt start finish initial r
  let w ← [0x033F,0x3F0C].find? (fun w => profile w == base)
  (pairs015 w)[rank]?

theorem exampleReturn :
    exampleRead 0 8 0 1 (profile 0x3F0C) = some (0x0330,0x000F) ∧
    exampleRead 0 12 0 1 (profile 0x3F0C) = some (0x3C3C,0x0330) := by
  obtain ⟨_,_,_,h₈,h₁₂⟩ := collisionAtStation
  have a : [0x033F,0x3F0C].find? (fun w => profile w == profile 0x033F)
      = some 0x033F := by decide
  have b : [0x033F,0x3F0C].find? (fun w => profile w == profile 0x3F0C)
      = some 0x3F0C := by decide
  unfold exampleRead
  simp only [h₈,h₁₂,Option.bind_eq_bind,Option.bind,a,b]
  exact rankOne.2.2

/-- A word decoder specifically for the six single-term witnesses.
    It does not claim that every possible S00/M09 reading is unique. -/
def wordOfSix (r : Reading) :=
  starts.find? (fun w => profile w == r)

theorem alignedWords (w : Nat) (hw : w ∈ starts) :
    wordOfSix (profile w) = some w := by
  have cert : starts.all (fun u => wordOfSix (profile u) == some u) = true := by decide
  exact (beq_iff_eq _ _).mp (List.all_eq_true.mp cert w hw)

theorem fullWord (clock : Nat → Nat) (start finish initial : Nat)
    (step : OneStep clock initial) (ok : start ≤ finish) (w : Nat) (hw : w ∈ starts) :
    (undoAt start finish initial (receive clock start finish (profile w))).bind wordOfSix =
      some w := by
  rw [restore clock start finish initial step ok _ (sixProfile w)]
  exact alignedWords w hw

/-- If only the final station survives, store the pass number modulo
    three for the final counter. The initial counter is still available. -/
def offsetTag (start initial s tag : Nat) := (initial + (s + 4*tag) + 6 - start%6)%6

theorem correctTag (clock : Nat → Nat) (start finish initial : Nat)
    (step : OneStep clock initial) (ok : start ≤ finish) :
    offsetTag start initial (station finish) (passTag finish) =
      clock (finish-start) := by
  rw [(oneStep_iff _ _).mp step _,offsetTag,(stationTag initial finish).2.1]
  unfold place phased
  omega

def taggedWord (start initial s tag : Nat) (r : Reading) : Option Nat :=
  wordOfSix (shift r (6-offsetTag start initial s tag))

theorem twoBitsSuffice (clock : Nat → Nat) (start finish initial : Nat)
    (step : OneStep clock initial) (ok : start ≤ finish) (w : Nat) (hw : w ∈ starts) :
    passTag finish < 2^2 ∧
    taggedWord start initial (station finish) (passTag finish)
      (receive clock start finish (profile w)) = some w := by
  refine ⟨Nat.lt_trans (stationTag initial finish).1 (by decide),?_⟩
  unfold taggedWord receive
  rw [correctTag clock start finish initial step ok,reverseSix _ (sixProfile _)]
  exact alignedWords w hw

/-- The three original words give the same two rotated rows at one
    station. They are genuine vocabulary words by PhaseCheck.sixSources. -/
theorem threeAligned :
    0x000F ∈ starts ∧ 0x0F0F ∈ starts ∧ 0x0F00 ∈ starts ∧
    receive phase 0 0 (profile 0x000F) = profile 0x000F ∧
    receive phase 0 4 (profile 0x0F0F) = profile 0x000F ∧
    receive phase 0 8 (profile 0x0F00) = profile 0x000F := by decide

/-- A uniform guarantee must include start 0 and initial phase 0.
    Even a tag allowed to depend on both word and counter needs two
    fixed binary digits in the worst case on these six words. -/
theorem twoBitsNecessary (width : Nat) (tag : Nat → Nat → Nat)
    (read : Nat → Nat → Reading → Option Nat)
    (fits : ∀ n w, w ∈ starts → tag n w < 2^width)
    (correct : ∀ n w, w ∈ starts →
      read (station n) (tag n w) (receive phase 0 n (profile w)) = some w) :
    2 ≤ width := by
  obtain ⟨u,v,w,a,b,c⟩ := threeAligned
  have x := correct 0 0x000F u
  have y := correct 4 0x0F0F v
  have z := correct 8 0x0F00 w
  rw [a] at x
  rw [b,show station 4 = station 0 from rfl] at y
  rw [c,show station 8 = station 0 from rfl] at z
  have xy : tag 0 0x000F ≠ tag 4 0x0F0F := by
    intro eq
    rw [eq,y] at x
    contradiction
  have xz : tag 0 0x000F ≠ tag 8 0x0F00 := by
    intro eq
    rw [eq,z] at x
    contradiction
  have yz : tag 4 0x0F0F ≠ tag 8 0x0F00 := by
    intro eq
    rw [eq,z] at y
    contradiction
  by_cases small : width < 2
  · have upper : 2^width ≤ 2 := by
      have hw : width = 0 ∨ width = 1 := by omega
      rcases hw with rfl | rfl <;> decide
    have ax := fits 0 0x000F u
    have ay := fits 4 0x0F0F v
    have az := fits 8 0x0F00 w
    omega
  · omega

end BindOrigin

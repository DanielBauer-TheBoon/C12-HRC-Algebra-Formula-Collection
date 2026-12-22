import Tafelproben
import Replay

/- Common semantic primitives of the two finite tests. Every transformation
   below acts on proposition types. No use is made of their truth proofs. -/
namespace Bridge
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem positive (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    Tafel.E a b c d hb hd ↔ Replay.E a b c d = true := by
  unfold Tafel.E
  rw [Werk.B01]
  change a * (d : Int) = c * (b : Int) ↔ _
  have eb : 0 < (b : Int) := by omega
  have ed : 0 < (d : Int) := by omega
  simp only [Replay.E,decide_eq_true_eq,eb,ed,true_and]

theorem ring : Werk.ring = Replay.ring := rfl
private def f (k : Nat) := (Werk.ring.get! k, Replay.ring.getD k (0,0))
theorem vertex (j : Nat) : Werk.point j = Replay.vertex j := by
  have small : (List.range 12).all (fun k => (f k).1 == (f k).2) := by decide
  have h := List.all_eq_true.mp small (j%12) (List.mem_range.mpr (Nat.mod_lt j (by decide)))
  have eq := (beq_iff_eq _ _).mp h
  change ((Werk.ring.get! (j % 12)).1,(Werk.ring.get! (j % 12)).2) = _
  exact eq

theorem det (i : Nat) : Werk.detK i = Replay.detK i := by
  unfold Werk.detK Werk.cross
  rw [vertex,vertex]
  rfl

theorem edge (i : Nat) : Werk.edge2 i = Replay.edge2 i := by
  unfold Werk.edge2
  rw [vertex,vertex]
  rfl

theorem disk (a : Int) (b : Nat) (hb : 0 < b) :
    Werk.dif Werk.disc (Werk.q a b hb) = 0 ↔
      Replay.E (((List.range 12).map Replay.detK).foldl (· + ·) 0) 72 a b = true :=
  positive 208 a 72 b (by decide) hb

theorem trial (p : Nat) : Tafel.primeTrial p = Replay.primeTrial p := by
  unfold Tafel.primeTrial Replay.primeTrial
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro test n hn
    by_cases small : n < 2
    · exact Or.inl small
    · have h := test (n-2) (by omega)
      rw [show n-2+2=n by omega] at h
      exact Or.inr h
  · intro test i hi
    exact (test (i+2) (by omega)).resolve_left (by omega)

theorem nonnegative (a b c : Nat) (ok : b ≤ a) :
    (a : Int) - b = c ↔ a - b = c := by
  rw [← Int.ofNat_sub ok]
  exact Int.ofNat_inj

theorem truncation :
    (1:Nat) - 2 = 0 ∧ (1:Int) - 2 ≠ 0 := by decide

abbrev Assertion {P : Prop} (_ : P) := P
end Bridge

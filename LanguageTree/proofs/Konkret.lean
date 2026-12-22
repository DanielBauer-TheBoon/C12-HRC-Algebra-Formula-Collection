import Rang

/- Index counts are checked by the separate exhaustions in Folgen and Spur.
   These statements specialise the exact capacity theorem to those counts.
   m = 6 means the six permutations, m = 12 also retains the binary grouping. -/
namespace Konkret
def reicht (n m b : Nat) : Prop :=
  ∃ code : Fin n → Fin m → Fin (2^b), ∃ decode : Fin (2^b) → Option (Fin n × Fin m),
    ∀ i j, decode (code i j) = some (i,j)
def minimal (n m b : Nat) : Prop := reicht n m b ∧ ∀ k, k < b → ¬ reicht n m k

theorem grenze (n m b : Nat) (lo : 2^b < n*m) (hi : n*m ≤ 2^(b+1)) :
    minimal n m (b+1) := by
  refine ⟨Rang.produktGenau.mpr hi, ?_⟩
  intro k hk good
  have h : 2^k ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ hk)
  exact Nat.not_lt_of_ge (Nat.le_trans (Rang.produktGenau.mp good) h) lo

theorem paar033F : minimal 2 2 2 := grenze 2 2 1 (by decide) (by decide)
theorem menge : minimal 716 1 10 := grenze 716 1 9 (by decide) (by decide)
theorem folge : minimal 716 6 13 := grenze 716 6 12 (by decide) (by decide)
theorem baum : minimal 716 12 14 := grenze 716 12 13 (by decide) (by decide)
theorem namen : minimal 1730 1 11 := grenze 1730 1 10 (by decide) (by decide)
theorem namenFolge : minimal 1730 6 14 := grenze 1730 6 13 (by decide) (by decide)
theorem namenBaum : minimal 1730 12 15 := grenze 1730 12 14 (by decide) (by decide)
theorem s07Rest : minimal 3 1 2 := grenze 3 1 1 (by decide) (by decide)
theorem ohneRest : minimal 1 1 0 :=
  ⟨Rang.produktGenau.mpr (by decide),fun k hk => False.elim ((Nat.not_lt_zero k) hk)⟩
theorem paarBekannt : minimal 1 2 1 := grenze 1 2 0 (by decide) (by decide)
theorem dreierBekannt : minimal 1 6 3 := grenze 1 6 2 (by decide) (by decide)
theorem dreierMitKlammer : minimal 1 12 4 := grenze 1 12 3 (by decide) (by decide)
end Konkret

import Formelwerk.Kernvergleich
namespace Werk
def pref (w : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => pref w n + w (n+1)
private theorem spanLower (m D : Nat) (w : Nat → Nat)
    (bound : ∀ i, 0<i → i≤m → D≤(2*m)*w (m+i)) (j:Nat) (hj:j≤m) :
    (2*m)*pref w m + j*D ≤ (2*m)*pref w (m+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prev:=ih (by omega)
    have term:=bound (j+1) (by omega) hj
    have hp : pref w (m+(j+1)) = pref w (m+j) + w (m+(j+1)) := rfl
    calc (2*m)*pref w m+(j+1)*D = ((2*m)*pref w m+j*D)+D := by rw [Nat.succ_mul j D,Nat.add_assoc]
         _ ≤ (2*m)*pref w (m+j)+(2*m)*w (m+(j+1)) := Nat.add_le_add prev term
         _ = (2*m)*pref w (m+(j+1)) := by rw [hp, Nat.mul_add]
theorem harmonicScaled (k D:Nat) (w:Nat → Nat)
    (hw:∀ j,0<j → j≤2^k → j*w j=D) :
    (2+k)*D ≤ 2*pref w (2^k) := by
  induction k with
  | zero =>
    have h:=hw 1 (by decide) (by decide)
    simp [pref] at *
    omega
  | succ k ih =>
    let m:=2^k
    have hm:0<m := Nat.two_pow_pos k
    have hp:2^(k+1)=m+m := by simp [m,Nat.pow_succ,Nat.mul_two]
    have lower:(2+k)*D≤2*pref w m := ih (fun j hj hjm => hw j hj (by rw [hp];omega))
    have step:∀ i,0<i → i≤m → D≤(2*m)*w (m+i) := by
      intro i hi him
      calc D=(m+i)*w (m+i) := (hw (m+i) (by omega) (by rw [hp];omega)).symm
           _ ≤ (2*m)*w (m+i) := Nat.mul_le_mul_right _ (by omega)
    have block:=spanLower m D w step m (by omega)
    have combine:m*(2*pref w m+D)≤m*(2*pref w (m+m)) := by
      simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using block
    have final:=Nat.le_of_mul_le_mul_left combine hm
    rw [hp,Nat.add_succ,Nat.succ_mul]
    omega
def fac : Nat → Nat | 0=>1 | n+1=>(n+1)*fac n
private theorem facPos (n:Nat) : 0<fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih
private theorem facDvd (n j:Nat) (hj:0<j) (h:j≤n) : j∣fac n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hjn:j=n+1
    · subst j;exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)
theorem R09_03_dyadic (k:Nat) :
    let D:=fac (2^k)
    0<D ∧ (2+k)*D ≤ 2*pref (fun j => D/j) (2^k) := by
  dsimp
  exact ⟨facPos _,harmonicScaled _ _ _ (fun j hj h => Nat.mul_div_cancel' (facDvd _ _ hj h))⟩
theorem R09_02_threshold (N:Nat) : (∀ n:Nat, 0<n → N≤n → 10<n) ↔ 11≤N := by
  constructor
  · intro h
    by_cases hn : N≤10
    · have h' := h 10 (by decide) hn; omega
    · omega
  · intros;omega
/-- Each n contributes two ordered simplices, one for each order of the other coordinates. -/
theorem R06_01_cover (x y z:Nat) :
    (x≤y ∧ y≤z) ∨ (x≤z ∧ z≤y) ∨ (y≤x ∧ x≤z) ∨ (y≤z ∧ z≤x) ∨ (z≤x ∧ x≤y) ∨ (z≤y ∧ y≤x) := by
  by_cases a : x≤y
  · by_cases b : y≤z
    · exact Or.inl ⟨a,b⟩
    · have hzy := Nat.le_of_lt (Nat.lt_of_not_ge b)
      by_cases c : x≤z
      · exact Or.inr (Or.inl ⟨c,hzy⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_of_lt (Nat.lt_of_not_ge c),a⟩))))
  · have hyx := Nat.le_of_lt (Nat.lt_of_not_ge a)
    by_cases b : x≤z
    · exact Or.inr (Or.inr (Or.inl ⟨hyx,b⟩))
    · have hzx := Nat.le_of_lt (Nat.lt_of_not_ge b)
      by_cases c : y≤z
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c,hzx⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.le_of_lt (Nat.lt_of_not_ge c),hyx⟩))))
/-- Four basis-moment functionals multiplied by the common denominator 12. -/
def sim12 (a b c d:Int) :=
  2*a + (8*a+4*b+2*c+d) + 2*(a+b+c+d)
theorem R08_03_cubic (a b c d:Int) : sim12 a b c d = 12*a+6*b+4*c+3*d := by unfold sim12; omega
def OutUnique (W:Nat→Nat→Prop) (n:Nat) := ∀ j, j<n → ∃ i,i<n ∧ W j i ∧ ∀ k,k<n → W j k → k=i
def InUnique (W:Nat→Nat→Prop) (n:Nat) := ∀ i, i<n → ∃ j,j<n ∧ W j i ∧ ∀ k,k<n → W k i → k=j
theorem R12_03_wiring (f g:Nat→Nat) (n:Nat)
    (hf:∀ j,j<n→f j<n) (hg:∀ i,i<n→g i<n)
    (gf:∀ j,j<n→g (f j)=j) (fg:∀ i,i<n→f (g i)=i) :
    OutUnique (fun j i=>f j=i) n ∧ InUnique (fun j i=>f j=i) n := by
  constructor
  · intro j hj
    exact ⟨f j,hf j hj,rfl,fun _ _ h=>h.symm⟩
  · intro i hi
    refine ⟨g i,hg i hi,fg i hi,?_⟩
    intro k hk he
    rw [←he,gf k hk]
end Werk

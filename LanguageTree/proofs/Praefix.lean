import Std
namespace Praefix

abbrev Bits := List Bool

def fest : Nat → Nat → Bits
  | 0, _ => []
  | k+1, x => if x < 2^k then false :: fest k x else true :: fest k (x-2^k)

def kopf : Nat → Bits → Option (Nat × Bits)
  | 0, bs => some (0,bs)
  | _+1, [] => none
  | k+1, b :: bs => match kopf k bs with
    | none => none
    | some (r,rest) => some ((if b then 2^k else 0)+r,rest)

theorem festLaenge (k x : Nat) : (fest k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [fest]
    split <;> simp only [List.length_cons,ih]

theorem festLesen (k x : Nat) (bs : Bits) (h : x < 2^k) :
    kopf k (fest k x ++ bs) = some (x,bs) := by
  induction k generalizing x with
  | zero =>
    rw [Nat.pow_zero] at h
    obtain rfl : x = 0 := by omega
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [fest]
    split
    · next hx => simp [kopf, ih _ hx]
    · next hx =>
      have u : x-2^k < 2^k := by omega
      have v : 2^k + (x-2^k) = x := by omega
      simp [kopf, ih _ u, v]

def breite : Nat → Nat
  | 0 => 0
  | n+1 => let k := breite n; if n+1 < 2^k * 2 then k else k+1

theorem rundung (n : Nat) :
    (0 < n → 2^(breite n) ≤ n) ∧ n < 2^(breite n)*2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [breite]
    simp only
    split
    · next h =>
      cases n with
      | zero => decide
      | succ n => exact ⟨fun _ => Nat.le_succ_of_le (ih.1 (by omega)),h⟩
    · next h =>
      rw [Nat.pow_succ]
      constructor
      · intro _c; omega
      · omega

def grenze (n : Nat) := 2^(breite n) * 2 - n

theorem grenzen {n : Nat} (h : 0 < n) :
    0 < grenze n ∧ grenze n ≤ 2^(breite n) ∧ n + grenze n = 2^(breite n) * 2 := by
  have a := (rundung n).1 h
  have b := (rundung n).2
  unfold grenze
  refine ⟨?_,?_,?_⟩ <;> omega

def encode (n x : Nat) : Bits :=
  if x < grenze n then fest (breite n) x
  else fest (breite n) ((x + grenze n)/2) ++ [decide ((x+grenze n)%2 = 1)]

def parse (n : Nat) (s : Bits) : Option (Nat × Bits) :=
  match kopf (breite n) s with
  | none => none
  | some (u,r) =>
    if u < grenze n then some (u,r)
    else match r with
      | [] => none
      | b::bs => some (2*u + b.toNat - grenze n,bs)

def decode (n : Nat) (s : Bits) : Option Nat :=
  match parse n s with
  | some (u,[]) => if u < n then some u else none
  | _ => none

theorem laenge (n x : Nat) :
    (encode n x).length = if x < grenze n then (breite n) else (breite n) + 1 := by
  unfold encode
  split <;> simp [festLaenge]

theorem rest (n x : Nat) (hx : x < n) (bs : Bits) :
    parse n (encode n x ++ bs) = some (x,bs) := by
  obtain ⟨_,u,w⟩ := grenzen (n:=n) (by omega)
  unfold encode
  split
  · next h =>
    have v : x < 2^(breite n) := by omega
    simp [parse,festLesen _ _ bs v,h]
  · next h =>
    have v : (x+grenze n)/2 < 2^(breite n) := by omega
    have q : ¬ (x+grenze n)/2 < grenze n := by omega
    have r : 2*((x+grenze n)/2) + (decide ((x+grenze n)%2 = 1)).toNat - grenze n = x := by
      by_cases hb : (x+grenze n)%2 = 1
      · simp only [decide_eq_true hb,Bool.toNat_true]; omega
      · simp only [decide_eq_false hb,Bool.toNat_false]; omega
    rw [List.append_assoc]
    simp only [parse,festLesen _ _ _ v, if_neg q, List.cons_append, List.nil_append, r]

theorem rueck (n x : Nat) (hx : x < n) : decode n (encode n x) = some x := by
  have h := rest n x hx []
  rw [List.append_nil] at h
  simp [decode,h,hx]

theorem praefixfrei (n x y : Nat) (hx : x < n) (hy : y < n) (bs : Bits)
    (h : encode n x ++ bs = encode n y) : x = y ∧ bs = [] := by
  have a := rest n x hx bs
  have b := rest n y hy []
  rw [h] at a
  rw [List.append_nil,a] at b
  exact Prod.mk.inj (Option.some.inj b)

theorem restVerbot (n x : Nat) (hx : x < n) (b : Bool) (bs : Bits) :
    decode n (encode n x ++ b :: bs) = none := by
  simp [decode,rest _ _ hx]

theorem leer : encode 1 0 = [] ∧ decode 1 [] = some 0 := by decide











end Praefix

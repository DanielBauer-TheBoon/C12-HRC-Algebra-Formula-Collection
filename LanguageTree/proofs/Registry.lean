import Replay
import Std
import CounterOrigin
import Bruecke
import Zaehlkreis
import Mischtiefe
/- The identity of an entry is the pair of its versioned register and its
   local identifier. A title, display language or coinciding spelling
   is never used to infer a mathematical equivalence. -/
namespace Registry
inductive Book where
 | lk1 | tree1 | field8 | case1
 deriving DecidableEq, Repr
abbrev Key := Book × String

def accept (scope : Book) (keys : List String) (s : String) : Option Key :=
  if s ∈ keys then some (scope,s) else none

theorem membership (scope : Book) (keys : List String) (s : String) (k : Key) :
    accept scope keys s = some k ↔ s ∈ keys ∧ (scope,s) = k := by
  unfold accept
  split <;> simp_all

theorem disjoint (a b : Book) (h : a ≠ b) (x y : String) : (a,x) ≠ (b,y) :=
  fun eq => h (congrArg Prod.fst eq)

theorem reversible (a : Book) (ks : List String) (s : String) (h : s ∈ ks) :
    accept a ks s = some (a,s) := (membership a ks s (a,s)).mpr ⟨h,rfl⟩

theorem noBareKey (a b : Book) (h : a ≠ b) (s : String) (read : String → Key) :
    ¬ (read s = (a,s) ∧ read s = (b,s)) :=
  fun p => disjoint a b h s s (p.1.symm.trans p.2)

theorem m09 : (Book.lk1,"M09") ≠ (Book.tree1,"M09") := by decide
theorem t01 : (Book.lk1,"T01") ≠ (Book.case1,"T01") := by decide

theorem inherited (r k n : Nat) :
    CounterOrigin.counter r k = Bruecke.zaehler r k ∧
    CounterOrigin.splitCounter n = Bruecke.teile n ∧
    CounterOrigin.place n = Zaehlkreis.platz n ∧
    CounterOrigin.station n = Zaehlkreis.station n ∧
    Mischtiefe.P = (4,2,1) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/- G02.06. The two parallel sections differ by one unit of nominal radius,
   and their planes are three units apart. Values are scaled by 36. -/
def lengths : List Int :=
  Replay.ring.map (fun p => 9*36 + p.1^2 + p.2^2)

theorem frustum : lengths.count 360 = 4 ∧ lengths.count 358 = 8 ∧
    358*18 = 179*36 ∧ (358:Int)-360 = -2 := by decide

/-- S09. Two equally likely outcomes HH and TT. Each marginal count is
    one out of two, but the joint count violates the independence equation. -/
def coin : List (Bool × Bool) := [(true,true),(false,false)]
theorem margins :
    (coin.filter Prod.fst).length = 1 ∧ (coin.filter Prod.snd).length = 1 ∧
    (coin.filter (fun p => p.1 && p.2)).length * coin.length ≠
    (coin.filter Prod.fst).length * (coin.filter Prod.snd).length := by decide
end Registry

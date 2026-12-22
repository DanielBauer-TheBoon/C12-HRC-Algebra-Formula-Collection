import block_2_3.CubeInterface
import GEO_QFracBridge
import Lean.Data.Rat

namespace Block4_1

open GeometryGrammarV01

/-- The finite vertex carrier inherited from the verified open cubical grid. -/
abbrev GridVertex3 (m n p : Nat) := Block2_3.CubeVertex m n p

/-- Positively oriented coordinate edges inherited from Block 2. -/
abbrev XEdge3 (m n p : Nat) := Block2_3.XEdge m n p
abbrev YEdge3 (m n p : Nat) := Block2_3.YEdge m n p
abbrev ZEdge3 (m n p : Nat) := Block2_3.ZEdge m n p
abbrev OrientedEdge3 (m n p : Nat) := Block2_3.CubeEdge m n p

/-- Oriented square faces inherited from the cubical carrier. -/
abbrev XFace3 (m n p : Nat) := Block2_3.XFace m n p
abbrev YFace3 (m n p : Nat) := Block2_3.YFace m n p
abbrev ZFace3 (m n p : Nat) := Block2_3.ZFace m n p
abbrev OrientedFace3 (m n p : Nat) := Block2_3.CubeFace m n p

/-- Elementary oriented volume cells inherited from Block 2. -/
abbrev VolumeCell3 (m n p : Nat) := Block2_3.CubeCell m n p

/-- Exact rational-valued vertex, edge, face, and cell cochains.
`QFrac` is kept as its exact numerator/positive-denominator pair. -/
abbrev VertexCochain3 (m n p : Nat) := GridVertex3 m n p → QFrac
abbrev EdgeCochain3 (m n p : Nat) := OrientedEdge3 m n p → QFrac
abbrev FaceCochain3 (m n p : Nat) := OrientedFace3 m n p → QFrac
abbrev CellCochain3 (m n p : Nat) := VolumeCell3 m n p → QFrac

/-- Exact rational displacement annotations along the three internal measurement axes.
These are data attached to grid sites; no approximate metric or irrational scale is
introduced by this specification. -/
structure AxisDisplacementQ where
  dx : QFrac
  dy : QFrac
  dz : QFrac
  deriving DecidableEq, Repr

/-- A finite cubical carrier with explicit exact QFrac displacement coordinates. -/
structure RationalGrid3 (m n p : Nat) where
  axisDisplacement : GridVertex3 m n p → AxisDisplacementQ

/-- The three positively oriented axis labels. -/
inductive Axis3 where
  | x | y | z
  deriving DecidableEq, Repr

/-- Block 2 addresses each cubical edge by its positive coordinate orientation;
the corresponding negative orientation is represented by reversing its sign in a
cochain, rather than by adding a second edge address. -/
def orientationSign (positive : Bool) : Int := if positive then 1 else -1

/-- Pullback shift with fixed boundary on the open grid: advance one lattice site in
the selected coordinate at interior sites, and leave the terminal boundary value fixed. -/
def innerShiftX {m n p : Nat} (f : VertexCochain3 m n p) : VertexCochain3 m n p :=
  fun v => if h : v.1.val < m then
    f (⟨v.1.val + 1, by omega⟩, v.2.1, v.2.2) else f v

def innerShiftY {m n p : Nat} (f : VertexCochain3 m n p) : VertexCochain3 m n p :=
  fun v => if h : v.2.1.val < n then
    f (v.1, ⟨v.2.1.val + 1, by omega⟩, v.2.2) else f v

def innerShiftZ {m n p : Nat} (f : VertexCochain3 m n p) : VertexCochain3 m n p :=
  fun v => if h : v.2.2.val < p then
    f (v.1, v.2.1, ⟨v.2.2.val + 1, by omega⟩) else f v

/-- Periodic wrap is a separate operator family, using the checked cyclic address
maps from Block 2 rather than the open-grid boundary convention. -/
def periodicShiftX {m n p : Nat} (f : VertexCochain3 m n p) : VertexCochain3 m n p :=
  fun v => f (finSuccMod m v.1, v.2.1, v.2.2)

def periodicShiftY {m n p : Nat} (f : VertexCochain3 m n p) : VertexCochain3 m n p :=
  fun v => f (v.1, finSuccMod n v.2.1, v.2.2)

def periodicShiftZ {m n p : Nat} (f : VertexCochain3 m n p) : VertexCochain3 m n p :=
  fun v => f (v.1, v.2.1, finSuccMod p v.2.2)

/-- Exact zero-order-hold extension in the positive x direction: extend the vertex
cochain by its terminal boundary value to one ghost site, then sample the extension
after one step. -/
def extendX {m n p : Nat} (f : VertexCochain3 m n p) :
    Fin (m + 2) → Fin (n + 1) → Fin (p + 1) → QFrac := fun i j k =>
  if h : i.val ≤ m then f (⟨i.val, by omega⟩, j, k) else f (Fin.last m, j, k)

def extendedShiftX {m n p : Nat} (f : VertexCochain3 m n p) : VertexCochain3 m n p :=
  fun v => extendX f ⟨v.1.val + 1, by omega⟩ v.2.1 v.2.2

/-- Exact zero-order-hold extension in the positive y direction. -/
def extendY {m n p : Nat} (f : VertexCochain3 m n p) :
    Fin (m + 1) → Fin (n + 2) → Fin (p + 1) → QFrac := fun i j k =>
  if h : j.val ≤ n then f (i, ⟨j.val, by omega⟩, k) else f (i, Fin.last n, k)

def extendedShiftY {m n p : Nat} (f : VertexCochain3 m n p) : VertexCochain3 m n p :=
  fun v => extendY f v.1 ⟨v.2.1.val + 1, by omega⟩ v.2.2

/-- Exact zero-order-hold extension in the positive z direction. -/
def extendZ {m n p : Nat} (f : VertexCochain3 m n p) :
    Fin (m + 1) → Fin (n + 1) → Fin (p + 2) → QFrac := fun i j k =>
  if h : k.val ≤ p then f (i, j, ⟨k.val, by omega⟩) else f (i, j, Fin.last p)

def extendedShiftZ {m n p : Nat} (f : VertexCochain3 m n p) : VertexCochain3 m n p :=
  fun v => extendZ f v.1 v.2.1 ⟨v.2.2.val + 1, by omega⟩

/-- The inner open-grid shifts commute on the whole vertex carrier, hence also on
the interior subcarrier. -/
theorem innerShiftXY_commute {m n p : Nat} (f : VertexCochain3 m n p) :
    innerShiftX (innerShiftY f) = innerShiftY (innerShiftX f) := by
  funext v
  rcases v with ⟨i, j, k⟩
  by_cases hi : i.val < m <;> by_cases hj : j.val < n <;>
    simp [innerShiftX, innerShiftY, hi, hj]

theorem innerShiftXZ_commute {m n p : Nat} (f : VertexCochain3 m n p) :
    innerShiftX (innerShiftZ f) = innerShiftZ (innerShiftX f) := by
  funext v
  rcases v with ⟨i, j, k⟩
  by_cases hi : i.val < m <;> by_cases hk : k.val < p <;>
    simp [innerShiftX, innerShiftZ, hi, hk]

theorem innerShiftYZ_commute {m n p : Nat} (f : VertexCochain3 m n p) :
    innerShiftY (innerShiftZ f) = innerShiftZ (innerShiftY f) := by
  funext v
  rcases v with ⟨i, j, k⟩
  by_cases hj : j.val < n <;> by_cases hk : k.val < p <;>
    simp [innerShiftY, innerShiftZ, hj, hk]

/-- The periodic shifts commute pairwise on the full periodic-address carrier. -/
theorem periodicShiftXY_commute {m n p : Nat} (f : VertexCochain3 m n p) :
    periodicShiftX (periodicShiftY f) = periodicShiftY (periodicShiftX f) := by
  funext v
  rcases v with ⟨i, j, k⟩
  rfl

theorem periodicShiftXZ_commute {m n p : Nat} (f : VertexCochain3 m n p) :
    periodicShiftX (periodicShiftZ f) = periodicShiftZ (periodicShiftX f) := by
  funext v
  rcases v with ⟨i, j, k⟩
  rfl

theorem periodicShiftYZ_commute {m n p : Nat} (f : VertexCochain3 m n p) :
    periodicShiftY (periodicShiftZ f) = periodicShiftZ (periodicShiftY f) := by
  funext v
  rcases v with ⟨i, j, k⟩
  rfl

/-- Fixed-boundary exactness: at the terminal x face, the inner shift leaves the
cochain value unchanged. -/
theorem innerShiftX_terminal {m n p : Nat} (f : VertexCochain3 m n p)
    (j : Fin (n + 1)) (k : Fin (p + 1)) :
    innerShiftX f (Fin.last m, j, k) = f (Fin.last m, j, k) := by
  simp [innerShiftX]

theorem innerShiftY_terminal {m n p : Nat} (f : VertexCochain3 m n p)
    (i : Fin (m + 1)) (k : Fin (p + 1)) :
    innerShiftY f (i, Fin.last n, k) = f (i, Fin.last n, k) := by
  simp [innerShiftY]

theorem innerShiftZ_terminal {m n p : Nat} (f : VertexCochain3 m n p)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    innerShiftZ f (i, j, Fin.last p) = f (i, j, Fin.last p) := by
  simp [innerShiftZ]

/-- On every interior x site, the open shift advances to the next grid address. -/
theorem innerShiftX_interior {m n p : Nat} (f : VertexCochain3 m n p)
    (i : Fin (m + 1)) (j : Fin (n + 1)) (k : Fin (p + 1)) (hi : i.val < m) :
    innerShiftX f (i, j, k) = f (⟨i.val + 1, by omega⟩, j, k) := by
  simp [innerShiftX, hi]

theorem innerShiftY_interior {m n p : Nat} (f : VertexCochain3 m n p)
    (i : Fin (m + 1)) (j : Fin (n + 1)) (k : Fin (p + 1)) (hj : j.val < n) :
    innerShiftY f (i, j, k) = f (i, ⟨j.val + 1, by omega⟩, k) := by
  simp [innerShiftY, hj]

theorem innerShiftZ_interior {m n p : Nat} (f : VertexCochain3 m n p)
    (i : Fin (m + 1)) (j : Fin (n + 1)) (k : Fin (p + 1)) (hk : k.val < p) :
    innerShiftZ f (i, j, k) = f (i, j, ⟨k.val + 1, by omega⟩) := by
  simp [innerShiftZ, hk]

/-- Boundary extension agrees with the fixed-boundary shift on the original
carrier, since its ghost-site value is the terminal value. -/
theorem extendedShiftX_eq_innerShiftX {m n p : Nat} (f : VertexCochain3 m n p) :
    extendedShiftX f = innerShiftX f := by
  funext v
  rcases v with ⟨i, j, k⟩
  by_cases hi : i.val < m
  · have hle : i.val + 1 ≤ m := by omega
    simp [extendedShiftX, extendX, innerShiftX, hi, hle]
  · have iv : i.val = m := by have := i.isLt; omega
    have ieq : i = Fin.last m := Fin.ext (by exact iv)
    subst i
    have hfalse : ¬ (m + 1 ≤ m) := by omega
    simp [extendedShiftX, extendX, innerShiftX, hfalse]

theorem extendedShiftY_eq_innerShiftY {m n p : Nat} (f : VertexCochain3 m n p) :
    extendedShiftY f = innerShiftY f := by
  funext v
  rcases v with ⟨i, j, k⟩
  by_cases hj : j.val < n
  · have hle : j.val + 1 ≤ n := by omega
    simp [extendedShiftY, extendY, innerShiftY, hj, hle]
  · have jv : j.val = n := by have := j.isLt; omega
    have jeq : j = Fin.last n := Fin.ext jv
    subst j
    have hfalse : ¬ (n + 1 ≤ n) := by omega
    simp [extendedShiftY, extendY, innerShiftY, hfalse]

theorem extendedShiftZ_eq_innerShiftZ {m n p : Nat} (f : VertexCochain3 m n p) :
    extendedShiftZ f = innerShiftZ f := by
  funext v
  rcases v with ⟨i, j, k⟩
  by_cases hk : k.val < p
  · have hle : k.val + 1 ≤ p := by omega
    simp [extendedShiftZ, extendZ, innerShiftZ, hk, hle]
  · have kv : k.val = p := by have := k.isLt; omega
    have keq : k = Fin.last p := Fin.ext kv
    subst k
    have hfalse : ¬ (p + 1 ≤ p) := by omega
    simp [extendedShiftZ, extendZ, innerShiftZ, hfalse]

/-- The extension is exactly constant at the x ghost boundary. -/
theorem extendX_ghost_eq_terminal {m n p : Nat} (f : VertexCochain3 m n p)
    (j : Fin (n + 1)) (k : Fin (p + 1)) :
    extendX f (⟨m + 1, by omega⟩) j k = f (Fin.last m, j, k) := by
  change (if h : m + 1 ≤ m then _ else _) = _
  have hfalse : ¬ (m + 1 ≤ m) := by omega
  simp [hfalse]

theorem extendY_ghost_eq_terminal {m n p : Nat} (f : VertexCochain3 m n p)
    (i : Fin (m + 1)) (k : Fin (p + 1)) :
    extendY f i ⟨n + 1, by omega⟩ k = f (i, Fin.last n, k) := by
  change (if h : n + 1 ≤ n then _ else _) = _
  have hfalse : ¬ (n + 1 ≤ n) := by omega
  simp [hfalse]

theorem extendZ_ghost_eq_terminal {m n p : Nat} (f : VertexCochain3 m n p)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    extendZ f i j ⟨p + 1, by omega⟩ = f (i, j, Fin.last p) := by
  change (if h : p + 1 ≤ p then _ else _) = _
  have hfalse : ¬ (p + 1 ≤ p) := by omega
  simp [hfalse]

/-- The six coordinate orders used by the Kuhn/Freudenthal subdivision of a cube. -/
inductive AxisOrder3 where
  | xyz | xzy | yxz | yzx | zxy | zyx
  deriving DecidableEq, Repr

/-- A cube corner is recorded by its three lower/upper choices. -/
abbrev CubeCorner3 := Bool × Bool × Bool

/-- Oriented rational tetrahedron with its ordered vertices and orientation sign. -/
structure OrientedTetrahedron3 (m n p : Nat) where
  v0 : GridVertex3 m n p
  v1 : GridVertex3 m n p
  v2 : GridVertex3 m n p
  v3 : GridVertex3 m n p
  positiveOrientation : Bool

def cubeCorner {m n p : Nat} (cell : Block2_3.CubeCell m n p)
    (bits : CubeCorner3) : GridVertex3 m n p :=
  (if bits.1 then cell.1.succ else cell.1.castSucc,
   if bits.2.1 then cell.2.1.succ else cell.2.1.castSucc,
   if bits.2.2 then cell.2.2.succ else cell.2.2.castSucc)

/-- Each permutation gives the monotone path from the lower to upper cube corner;
its parity supplies the coherent tetrahedron orientation. -/
def kuhnTetrahedron {m n p : Nat} (cell : Block2_3.CubeCell m n p)
    (order : AxisOrder3) : OrientedTetrahedron3 m n p :=
  match order with
  | .xyz => ⟨cubeCorner cell (false,false,false), cubeCorner cell (true,false,false),
      cubeCorner cell (true,true,false), cubeCorner cell (true,true,true), true⟩
  | .xzy => ⟨cubeCorner cell (false,false,false), cubeCorner cell (true,false,false),
      cubeCorner cell (true,false,true), cubeCorner cell (true,true,true), false⟩
  | .yxz => ⟨cubeCorner cell (false,false,false), cubeCorner cell (false,true,false),
      cubeCorner cell (true,true,false), cubeCorner cell (true,true,true), false⟩
  | .yzx => ⟨cubeCorner cell (false,false,false), cubeCorner cell (false,true,false),
      cubeCorner cell (false,true,true), cubeCorner cell (true,true,true), true⟩
  | .zxy => ⟨cubeCorner cell (false,false,false), cubeCorner cell (false,false,true),
      cubeCorner cell (true,false,true), cubeCorner cell (true,true,true), true⟩
  | .zyx => ⟨cubeCorner cell (false,false,false), cubeCorner cell (false,false,true),
      cubeCorner cell (false,true,true), cubeCorner cell (true,true,true), false⟩

def kuhOrderCount : Nat := 6

/-- All six Kuhn tetrahedra are present for each cubical cell. -/
def kuhnOrders : List AxisOrder3 :=
  [.xyz, .xzy, .yxz, .yzx, .zxy, .zyx]

theorem kuhnOrders_length : kuhnOrders.length = kuhOrderCount := by rfl

theorem kuhnOrders_nodup : kuhnOrders.Nodup := by decide

def kuhnPositive : AxisOrder3 → Bool
  | .xyz => true | .xzy => false | .yxz => false
  | .yzx => true | .zxy => true | .zyx => false

def kuhnCornerAt : AxisOrder3 → Fin 4 → CubeCorner3
  | .xyz, i => if i.val = 0 then (false,false,false) else
      if i.val = 1 then (true,false,false) else
      if i.val = 2 then (true,true,false) else (true,true,true)
  | .xzy, i => if i.val = 0 then (false,false,false) else
      if i.val = 1 then (true,false,false) else
      if i.val = 2 then (true,false,true) else (true,true,true)
  | .yxz, i => if i.val = 0 then (false,false,false) else
      if i.val = 1 then (false,true,false) else
      if i.val = 2 then (true,true,false) else (true,true,true)
  | .yzx, i => if i.val = 0 then (false,false,false) else
      if i.val = 1 then (false,true,false) else
      if i.val = 2 then (false,true,true) else (true,true,true)
  | .zxy, i => if i.val = 0 then (false,false,false) else
      if i.val = 1 then (false,false,true) else
      if i.val = 2 then (true,false,true) else (true,true,true)
  | .zyx, i => if i.val = 0 then (false,false,false) else
      if i.val = 1 then (false,false,true) else
      if i.val = 2 then (false,true,true) else (true,true,true)

def kuhnCornerAtNat : AxisOrder3 → Nat → CubeCorner3
  | .xyz, 0 => (false,false,false) | .xyz, 1 => (true,false,false)
  | .xyz, 2 => (true,true,false) | .xyz, _ => (true,true,true)
  | .xzy, 0 => (false,false,false) | .xzy, 1 => (true,false,false)
  | .xzy, 2 => (true,false,true) | .xzy, _ => (true,true,true)
  | .yxz, 0 => (false,false,false) | .yxz, 1 => (false,true,false)
  | .yxz, 2 => (true,true,false) | .yxz, _ => (true,true,true)
  | .yzx, 0 => (false,false,false) | .yzx, 1 => (false,true,false)
  | .yzx, 2 => (false,true,true) | .yzx, _ => (true,true,true)
  | .zxy, 0 => (false,false,false) | .zxy, 1 => (false,false,true)
  | .zxy, 2 => (true,false,true) | .zxy, _ => (true,true,true)
  | .zyx, 0 => (false,false,false) | .zyx, 1 => (false,false,true)
  | .zyx, 2 => (false,true,true) | .zyx, _ => (true,true,true)

structure LocalTriangle3 where
  a : CubeCorner3
  b : CubeCorner3
  c : CubeCorner3
  deriving DecidableEq, Repr

structure TriangleVertices3 (α : Type) where
  a : α
  b : α
  c : α

def kuhnLocalFace (order : AxisOrder3) (removed : Fin 4) : LocalTriangle3 :=
  match removed.val with
  | 0 => ⟨kuhnCornerAt order 1, kuhnCornerAt order 2, kuhnCornerAt order 3⟩
  | 1 => ⟨kuhnCornerAt order 0, kuhnCornerAt order 2, kuhnCornerAt order 3⟩
  | 2 => ⟨kuhnCornerAt order 0, kuhnCornerAt order 1, kuhnCornerAt order 3⟩
  | _ => ⟨kuhnCornerAt order 0, kuhnCornerAt order 1, kuhnCornerAt order 2⟩

def kuhnFaceAtNat (order : AxisOrder3) (removed : Nat) : LocalTriangle3 :=
  match removed with
  | 0 => ⟨kuhnCornerAtNat order 1, kuhnCornerAtNat order 2, kuhnCornerAtNat order 3⟩
  | 1 => ⟨kuhnCornerAtNat order 0, kuhnCornerAtNat order 2, kuhnCornerAtNat order 3⟩
  | 2 => ⟨kuhnCornerAtNat order 0, kuhnCornerAtNat order 1, kuhnCornerAtNat order 3⟩
  | _ => ⟨kuhnCornerAtNat order 0, kuhnCornerAtNat order 1, kuhnCornerAtNat order 2⟩

def cornerCode (c : CubeCorner3) : Nat :=
  (if c.1 then 1 else 0) + (if c.2.1 then 2 else 0) + (if c.2.2 then 4 else 0)

/-- A permutation-invariant finite key for a three-corner face (binary corner IDs). -/
def localTriangleKey (t : LocalTriangle3) : Nat :=
  2 ^ cornerCode t.a + 2 ^ cornerCode t.b + 2 ^ cornerCode t.c

def triangleOrderSign (t : LocalTriangle3) : Int :=
  let a := cornerCode t.a
  let b := cornerCode t.b
  let c := cornerCode t.c
  if (a < b && b < c) || (b < c && c < a) || (c < a && a < b) then 1 else -1

def omissionOrientationSign (removed : Fin 4) : Int :=
  if removed.val % 2 = 0 then 1 else -1

def localFaceOrientationSign (order : AxisOrder3) (removed : Fin 4) : Int :=
  orientationSign (kuhnPositive order) * omissionOrientationSign removed *
    triangleOrderSign (kuhnLocalFace order removed)

def localFaceIsInternal (order : AxisOrder3) (removed : Fin 4) : Prop :=
  let t := kuhnLocalFace order removed
  ¬ (t.a.1 = t.b.1 ∧ t.b.1 = t.c.1) ∧
  ¬ (t.a.2.1 = t.b.2.1 ∧ t.b.2.1 = t.c.2.1) ∧
  ¬ (t.a.2.2 = t.b.2.2 ∧ t.b.2.2 = t.c.2.2)

/-- The two middle omitted-vertex faces of a Kuhn tetrahedron are its internal
faces; omissions zero and three lie on the cube boundary. -/
def middleOmission (upper : Bool) : Fin 4 :=
  if upper then ⟨2, by decide⟩ else ⟨1, by decide⟩

def kuhnMiddleFace : AxisOrder3 → Bool → LocalTriangle3
  | .xyz, false => ⟨(false,false,false), (true,true,false), (true,true,true)⟩
  | .xzy, false => ⟨(false,false,false), (true,false,true), (true,true,true)⟩
  | .yxz, false => ⟨(false,false,false), (true,true,false), (true,true,true)⟩
  | .yzx, false => ⟨(false,false,false), (false,true,true), (true,true,true)⟩
  | .zxy, false => ⟨(false,false,false), (true,false,true), (true,true,true)⟩
  | .zyx, false => ⟨(false,false,false), (false,true,true), (true,true,true)⟩
  | .xyz, true => ⟨(false,false,false), (true,false,false), (true,true,true)⟩
  | .xzy, true => ⟨(false,false,false), (true,false,false), (true,true,true)⟩
  | .yxz, true => ⟨(false,false,false), (false,true,false), (true,true,true)⟩
  | .yzx, true => ⟨(false,false,false), (false,true,false), (true,true,true)⟩
  | .zxy, true => ⟨(false,false,false), (false,false,true), (true,true,true)⟩
  | .zyx, true => ⟨(false,false,false), (false,false,true), (true,true,true)⟩

def tetraMiddleFace {m n p : Nat} (cell : Block2_3.CubeCell m n p)
    (order : AxisOrder3) (upper : Bool) : TriangleVertices3 (GridVertex3 m n p) :=
  let t := kuhnTetrahedron cell order
  if upper then ⟨t.v0, t.v1, t.v3⟩ else ⟨t.v0, t.v2, t.v3⟩

def liftLocalFace {m n p : Nat} (cell : Block2_3.CubeCell m n p)
    (face : LocalTriangle3) : TriangleVertices3 (GridVertex3 m n p) :=
  ⟨cubeCorner cell face.a, cubeCorner cell face.b, cubeCorner cell face.c⟩

theorem tetra_middle_face_matches_local {m n p : Nat}
    (cell : Block2_3.CubeCell m n p) (order : AxisOrder3) (upper : Bool) :
    tetraMiddleFace cell order upper = liftLocalFace cell (kuhnMiddleFace order upper) := by
  cases order <;> cases upper <;> rfl

def middleFaceKey (order : AxisOrder3) (upper : Bool) : Nat :=
  localTriangleKey (kuhnMiddleFace order upper)

def middleFaceOrientationSign (order : AxisOrder3) (upper : Bool) : Int :=
  orientationSign (kuhnPositive order) * (if upper then 1 else -1) *
    triangleOrderSign (kuhnMiddleFace order upper)

def middleFaceInternal (order : AxisOrder3) (upper : Bool) : Prop :=
  let t := kuhnMiddleFace order upper
  ¬ (t.a.1 = t.b.1 ∧ t.b.1 = t.c.1) ∧
  ¬ (t.a.2.1 = t.b.2.1 ∧ t.b.2.1 = t.c.2.1) ∧
  ¬ (t.a.2.2 = t.b.2.2 ∧ t.b.2.2 = t.c.2.2)

/-- Which of the two triangles on a square face is being addressed. -/
def boundaryFaceTag : Axis3 → Bool → Bool → AxisOrder3 × Nat
  | .x, true, false => (.xyz, 0) | .x, true, true => (.xzy, 0)
  | .x, false, false => (.yzx, 3) | .x, false, true => (.zyx, 3)
  | .y, true, false => (.yxz, 0) | .y, true, true => (.yzx, 0)
  | .y, false, false => (.xzy, 3) | .y, false, true => (.zxy, 3)
  | .z, true, false => (.zxy, 0) | .z, true, true => (.zyx, 0)
  | .z, false, false => (.xyz, 3) | .z, false, true => (.yxz, 3)

def boundaryFaceLocal (axis : Axis3) (upper half : Bool) : LocalTriangle3 :=
  kuhnFaceAtNat (boundaryFaceTag axis upper half).1
    (boundaryFaceTag axis upper half).2

def tetraOuterFace {m n p : Nat} (cell : Block2_3.CubeCell m n p)
    (order : AxisOrder3) (removed : Nat) : TriangleVertices3 (GridVertex3 m n p) :=
  let tet := kuhnTetrahedron cell order
  if removed = 0 then ⟨tet.v1, tet.v2, tet.v3⟩ else ⟨tet.v0, tet.v1, tet.v2⟩

theorem kuhn_outer_face_is_tetrahedron_face {m n p : Nat}
    (cell : Block2_3.CubeCell m n p) (axis : Axis3) (upper half : Bool) :
    tetraOuterFace cell (boundaryFaceTag axis upper half).1
      (boundaryFaceTag axis upper half).2 =
    liftLocalFace cell (boundaryFaceLocal axis upper half) := by
  cases axis <;> cases upper <;> cases half <;> rfl

def boundaryFaceSign (axis : Axis3) (upper half : Bool) : Int :=
  let tag := boundaryFaceTag axis upper half
  orientationSign (kuhnPositive tag.1) *
    (if tag.2 % 2 = 0 then 1 else -1) * triangleOrderSign (boundaryFaceLocal axis upper half)

theorem kuhn_shared_boundary_orientation_cancels (axis : Axis3) (half : Bool) :
    boundaryFaceSign axis true half = -boundaryFaceSign axis false half := by
  cases axis <;> cases half <;>
    decide

theorem kuhn_boundary_halves_distinct (axis : Axis3) (upper : Bool) :
    localTriangleKey (boundaryFaceLocal axis upper false) ≠
      localTriangleKey (boundaryFaceLocal axis upper true) := by
  cases axis <;> cases upper <;> decide

theorem kuhn_boundary_face_is_outer_face (axis : Axis3) (upper half : Bool) :
    let tag := boundaryFaceTag axis upper half
    boundaryFaceLocal axis upper half = kuhnFaceAtNat tag.1 tag.2 := by
  rfl

def cellNextX {m n p : Nat} (cell : Block2_3.CubeCell m n p)
    (h : cell.1.val + 1 < m) : Block2_3.CubeCell m n p :=
  (⟨cell.1.val + 1, h⟩, cell.2.1, cell.2.2)

def cellNextY {m n p : Nat} (cell : Block2_3.CubeCell m n p)
    (h : cell.2.1.val + 1 < n) : Block2_3.CubeCell m n p :=
  (cell.1, ⟨cell.2.1.val + 1, h⟩, cell.2.2)

def cellNextZ {m n p : Nat} (cell : Block2_3.CubeCell m n p)
    (h : cell.2.2.val + 1 < p) : Block2_3.CubeCell m n p :=
  (cell.1, cell.2.1, ⟨cell.2.2.val + 1, h⟩)

theorem kuhn_x_shared_boundary_vertices {m n p : Nat}
    (cell : Block2_3.CubeCell m n p) (h : cell.1.val + 1 < m) (half : Bool) :
    liftLocalFace cell (boundaryFaceLocal .x true half) =
      liftLocalFace (cellNextX cell h) (boundaryFaceLocal .x false half) := by
  cases half <;>
    simp [liftLocalFace, boundaryFaceLocal, boundaryFaceTag, kuhnFaceAtNat,
      kuhnCornerAtNat, cellNextX, cubeCorner]
    <;> congr 1 <;> apply Fin.ext <;> simp

theorem kuhn_y_shared_boundary_vertices {m n p : Nat}
    (cell : Block2_3.CubeCell m n p) (h : cell.2.1.val + 1 < n) (half : Bool) :
    liftLocalFace cell (boundaryFaceLocal .y true half) =
      liftLocalFace (cellNextY cell h) (boundaryFaceLocal .y false half) := by
  cases half <;>
    simp [liftLocalFace, boundaryFaceLocal, boundaryFaceTag, kuhnFaceAtNat,
      kuhnCornerAtNat, cellNextY, cubeCorner]
    <;> congr 1 <;> apply Fin.ext <;> simp

theorem kuhn_z_shared_boundary_vertices {m n p : Nat}
    (cell : Block2_3.CubeCell m n p) (h : cell.2.2.val + 1 < p) (half : Bool) :
    liftLocalFace cell (boundaryFaceLocal .z true half) =
      liftLocalFace (cellNextZ cell h) (boundaryFaceLocal .z false half) := by
  cases half <;>
    simp [liftLocalFace, boundaryFaceLocal, boundaryFaceTag, kuhnFaceAtNat,
      kuhnCornerAtNat, cellNextZ, cubeCorner]
    <;> congr 1 <;> apply Fin.ext <;> simp

def internalFacePartner : AxisOrder3 → Bool → AxisOrder3 × Bool
  | .xyz, false => (.yxz, false)
  | .xyz, true => (.xzy, true)
  | .xzy, false => (.zxy, false)
  | .xzy, true => (.xyz, true)
  | .yxz, false => (.xyz, false)
  | .yxz, true => (.yzx, true)
  | .yzx, false => (.zyx, false)
  | .yzx, true => (.yxz, true)
  | .zxy, false => (.xzy, false)
  | .zxy, true => (.zyx, true)
  | .zyx, false => (.yzx, false)
  | .zyx, true => (.zxy, true)

theorem kuhn_middle_faces_are_internal (order : AxisOrder3) (upper : Bool) :
    middleFaceInternal order upper := by
  cases order <;> cases upper <;>
    simp [middleFaceInternal, kuhnMiddleFace]

/-- Every internal triangular face of an individual Kuhn cube is shared by exactly
two tetrahedra from that cube. Their induced boundary orientations cancel. The
six-order/two-face incidence certificate is checked exhaustively. -/
theorem kuhn_internal_face_pairing (order : AxisOrder3) (upper : Bool) :
    let partner := internalFacePartner order upper
    partner.1 ≠ order ∧
    middleFaceInternal partner.1 partner.2 ∧
    middleFaceKey partner.1 partner.2 = middleFaceKey order upper ∧
    middleFaceOrientationSign partner.1 partner.2 = -middleFaceOrientationSign order upper := by
  cases order <;> cases upper <;>
    simp [internalFacePartner, middleFaceInternal, middleFaceKey,
      middleFaceOrientationSign, kuhnMiddleFace, localTriangleKey,
      cornerCode, triangleOrderSign, kuhnPositive, orientationSign]

/-- No third tetrahedron in the same cubical cell contains an internal face with
the same three corners, so the partner above gives exact incidence multiplicity two. -/
theorem kuhn_internal_face_has_no_third (order : AxisOrder3) (upper : Bool)
    (other : AxisOrder3) (otherUpper : Bool)
    (hkey : middleFaceKey other otherUpper = middleFaceKey order upper) :
    other = order ∨ other = (internalFacePartner order upper).1 := by
  cases order <;> cases upper <;> cases other <;> cases otherUpper <;>
    simp [middleFaceKey, kuhnMiddleFace, localTriangleKey, cornerCode,
      internalFacePartner] at hkey ⊢ <;> decide


/-- An exact point in three rational coordinates. -/
structure Point3Q where
  x : QFrac
  y : QFrac
  z : QFrac
  deriving DecidableEq, Repr

/-- Embed an integer grid index and a rational axis displacement into one exact
unreduced fraction pair. The denominator is shared across the axis coordinate. -/
def displacedIndex (delta : QFrac) (i : Nat) : QFrac :=
  ⟨Int.ofNat i * Int.ofNat delta.denominator.val + delta.numerator,
    delta.denominator⟩

def displacedPoint {m n p : Nat} (delta : AxisDisplacementQ)
    (v : GridVertex3 m n p) : Point3Q :=
  ⟨displacedIndex delta.dx v.1.val,
   displacedIndex delta.dy v.2.1.val,
   displacedIndex delta.dz v.2.2.val⟩

/-- The 3×3 determinant written without matrices or external libraries. -/
def det3Int (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- The affine 4×4 orientation determinant after clearing each coordinate's
positive common denominator. Subtracting the first homogeneous row yields this
3×3 determinant; the rational denominator is the product of the three axis
denominators. -/
def orientationDeterminantNumerator (delta : AxisDisplacementQ)
    (tet : OrientedTetrahedron3 m n p) : Int :=
  let a := (displacedPoint delta tet.v1).x.numerator - (displacedPoint delta tet.v0).x.numerator
  let b := (displacedPoint delta tet.v1).y.numerator - (displacedPoint delta tet.v0).y.numerator
  let c := (displacedPoint delta tet.v1).z.numerator - (displacedPoint delta tet.v0).z.numerator
  let d := (displacedPoint delta tet.v2).x.numerator - (displacedPoint delta tet.v0).x.numerator
  let e := (displacedPoint delta tet.v2).y.numerator - (displacedPoint delta tet.v0).y.numerator
  let f := (displacedPoint delta tet.v2).z.numerator - (displacedPoint delta tet.v0).z.numerator
  let g := (displacedPoint delta tet.v3).x.numerator - (displacedPoint delta tet.v0).x.numerator
  let h := (displacedPoint delta tet.v3).y.numerator - (displacedPoint delta tet.v0).y.numerator
  let i := (displacedPoint delta tet.v3).z.numerator - (displacedPoint delta tet.v0).z.numerator
  det3Int a b c d e f g h i

def orientationDeterminantDenominator (delta : AxisDisplacementQ) : PositiveDenominator :=
  ⟨delta.dx.denominator.val * delta.dy.denominator.val * delta.dz.denominator.val,
    Nat.mul_pos (Nat.mul_pos delta.dx.denominator.property delta.dy.denominator.property)
      delta.dz.denominator.property⟩

def orientationDeterminant (delta : AxisDisplacementQ)
    (tet : OrientedTetrahedron3 m n p) : QFrac :=
  ⟨orientationDeterminantNumerator delta tet, orientationDeterminantDenominator delta⟩

/-- Sign-corrected exact numerator for the orientation chosen by the Kuhn ordering. -/
def orientedVolumeNumerator (delta : AxisDisplacementQ)
    (tet : OrientedTetrahedron3 m n p) : Int :=
  orientationSign tet.positiveOrientation * orientationDeterminantNumerator delta tet

def orientedVolume (delta : AxisDisplacementQ)
    (tet : OrientedTetrahedron3 m n p) : QFrac :=
  ⟨orientedVolumeNumerator delta tet, orientationDeterminantDenominator delta⟩

def zeroAxisDisplacement : AxisDisplacementQ :=
  ⟨⟨0, ⟨1, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩⟩

/-- With zero rational axis displacement, every oriented Kuhn tetrahedron has
strictly positive exact rational volume (equivalently, positive numerator over a
positive denominator). -/
theorem kuhn_zero_displacement_positive_volume {m n p : Nat}
    (cell : Block2_3.CubeCell m n p) (order : AxisOrder3) :
    0 < orientedVolumeNumerator zeroAxisDisplacement (kuhnTetrahedron cell order) := by
  cases order <;>
    simp [orientedVolumeNumerator, orientationSign, orientationDeterminantNumerator,
      displacedPoint, displacedIndex, zeroAxisDisplacement, kuhnTetrahedron, cubeCorner,
      det3Int] <;> omega

theorem kuhn_zero_displacement_rational_volume_positive {m n p : Nat}
    (cell : Block2_3.CubeCell m n p) (order : AxisOrder3) :
    0 < (orientedVolume zeroAxisDisplacement (kuhnTetrahedron cell order)).numerator ∧
    0 < (orientedVolume zeroAxisDisplacement (kuhnTetrahedron cell order)).denominator.val := by
  constructor
  · exact kuhn_zero_displacement_positive_volume cell order
  · exact (orientationDeterminantDenominator zeroAxisDisplacement).property

/-- Ordered simplices used by the global simplicial incidence operators. -/
abbrev EdgeSimplex3 (m n p : Nat) := GridVertex3 m n p × GridVertex3 m n p
abbrev TriangleSimplex3 (m n p : Nat) :=
  GridVertex3 m n p × GridVertex3 m n p × GridVertex3 m n p
abbrev TetraSimplex3 (m n p : Nat) :=
  GridVertex3 m n p × GridVertex3 m n p × GridVertex3 m n p × GridVertex3 m n p

/-- QFrac cochains with one positive common denominator. This exact representation
supports finite signed incidence sums using only integer numerator arithmetic. -/
structure QFracCochainOn (α : Type) where
  denominator : PositiveDenominator
  numerator : α → Int

def qfracCochainValue {α : Type} (f : QFracCochainOn α) (x : α) : QFrac :=
  ⟨f.numerator x, f.denominator⟩

/-- Canonical semantic image of an unreduced `QFrac` pair in Lean's normalized
rational-number representation. The positive denominator in `QFrac` rules out
Lean.Rat's zero-denominator fallback. -/
def qfracToCanonicalRat (x : QFrac) : Lean.Rat :=
  Lean.mkRat x.numerator x.denominator.val

theorem leanRat_mkRat_den_positive (num : Int) (den : Nat) (hden : 0 < den) :
    0 < (Lean.mkRat num den).den := by
  simp only [Lean.mkRat]
  simp [Lean.Rat.normalize, Nat.ne_of_gt hden]
  by_cases hg : Nat.gcd num.natAbs den = 1
  · simp [hg, hden]
  · simp [hg]
    have hgpos : 0 < Nat.gcd num.natAbs den :=
      Nat.gcd_pos_of_pos_right _ hden
    have hgle : Nat.gcd num.natAbs den ≤ den :=
      Nat.le_of_dvd hden (Nat.gcd_dvd_right _ _)
    have hdiv : 1 ≤ den / Nat.gcd num.natAbs den :=
      (Nat.le_div_iff_mul_le hgpos).2 (by simpa using hgle)
    omega

theorem qfracToCanonicalRat_den_positive (x : QFrac) :
    0 < (qfracToCanonicalRat x).den := by
  exact leanRat_mkRat_den_positive x.numerator x.denominator.val
    x.denominator.property

/-! ### The integer subring of Lean.Rat

Lean 4.11 exposes arithmetic operations on `Lean.Rat` but no field or ordered
field law instances. These lemmas establish the ring laws on its canonical
integer embedding, which is a small verified base for later normalized-rational
lemmas. They do not claim the same laws for arbitrary rational values. -/

theorem leanRat_int_add (a b : Int) :
    (a : Lean.Rat) + (b : Lean.Rat) = ((a + b : Int) : Lean.Rat) := by
  change Lean.Rat.add _ _ = _
  simp [Lean.Rat.add, Lean.Rat.instCoeInt, Lean.Rat.instAdd]

theorem leanRat_int_mul (a b : Int) :
    (a : Lean.Rat) * (b : Lean.Rat) = ((a * b : Int) : Lean.Rat) := by
  change Lean.Rat.mul _ _ = _
  simp [Lean.Rat.mul, Lean.Rat.instCoeInt, Lean.Rat.instMul]

theorem leanRat_int_add_comm (a b : Int) :
    (a : Lean.Rat) + (b : Lean.Rat) = (b : Lean.Rat) + (a : Lean.Rat) := by
  simpa [leanRat_int_add] using
    congrArg (fun z : Int => (z : Lean.Rat)) (Int.add_comm a b)

theorem leanRat_int_mul_comm (a b : Int) :
    (a : Lean.Rat) * (b : Lean.Rat) = (b : Lean.Rat) * (a : Lean.Rat) := by
  simpa [leanRat_int_mul] using
    congrArg (fun z : Int => (z : Lean.Rat)) (Int.mul_comm a b)

theorem leanRat_int_add_assoc (a b c : Int) :
    ((a : Lean.Rat) + (b : Lean.Rat)) + (c : Lean.Rat) =
      (a : Lean.Rat) + ((b : Lean.Rat) + (c : Lean.Rat)) := by
  simpa [leanRat_int_add] using
    congrArg (fun z : Int => (z : Lean.Rat)) (Int.add_assoc a b c)

theorem leanRat_int_mul_assoc (a b c : Int) :
    ((a : Lean.Rat) * (b : Lean.Rat)) * (c : Lean.Rat) =
      (a : Lean.Rat) * ((b : Lean.Rat) * (c : Lean.Rat)) := by
  simpa [leanRat_int_mul] using
    congrArg (fun z : Int => (z : Lean.Rat)) (Int.mul_assoc a b c)

theorem leanRat_int_mul_add (a b c : Int) :
    (a : Lean.Rat) * ((b : Lean.Rat) + (c : Lean.Rat)) =
      (a : Lean.Rat) * (b : Lean.Rat) + (a : Lean.Rat) * (c : Lean.Rat) := by
  simpa [leanRat_int_add, leanRat_int_mul] using
    congrArg (fun z : Int => (z : Lean.Rat)) (Int.mul_add a b c)

/-- Rational equality of `QFrac` pairs is defined through their canonical Rat
images, rather than structural equality of numerator/denominator fields. -/
def qfracRationalEq (x y : QFrac) : Prop :=
  qfracToCanonicalRat x = qfracToCanonicalRat y

theorem qfracRationalEq_refl (x : QFrac) : qfracRationalEq x x := rfl

theorem qfracRationalEq_symm {x y : QFrac} (h : qfracRationalEq x y) :
    qfracRationalEq y x := h.symm

theorem qfracRationalEq_trans {x y z : QFrac}
    (hxy : qfracRationalEq x y) (hyz : qfracRationalEq y z) :
    qfracRationalEq x z := hxy.trans hyz

theorem qfracRationalEq_half_representations :
    qfracRationalEq ⟨1, ⟨2, by decide⟩⟩ ⟨2, ⟨4, by decide⟩⟩ := by
  change Lean.mkRat 1 2 = Lean.mkRat 2 4
  decide

def zeroQFracCochain {α : Type} (den : PositiveDenominator) : QFracCochainOn α :=
  ⟨den, fun _ => 0⟩

/-- Global coboundary adjoints to the oriented simplex-boundary formulas. -/
def coboundary0 {m n p : Nat} (f : QFracCochainOn (GridVertex3 m n p)) :
    QFracCochainOn (EdgeSimplex3 m n p) :=
  ⟨f.denominator, fun e => f.numerator e.2 - f.numerator e.1⟩

def coboundary1 {m n p : Nat} (f : QFracCochainOn (EdgeSimplex3 m n p)) :
    QFracCochainOn (TriangleSimplex3 m n p) :=
  ⟨f.denominator, fun t => f.numerator (t.2.1, t.2.2) -
    f.numerator (t.1, t.2.2) + f.numerator (t.1, t.2.1)⟩

def coboundary2 {m n p : Nat} (f : QFracCochainOn (TriangleSimplex3 m n p)) :
    QFracCochainOn (TetraSimplex3 m n p) :=
  ⟨f.denominator, fun t => f.numerator (t.2.1, t.2.2.1, t.2.2.2) -
    f.numerator (t.2.1, t.1, t.2.2.2) +
    f.numerator (t.2.1, t.1, t.2.2.1) -
    f.numerator (t.1, t.2.2.1, t.2.2.2)⟩

/-- Named discrete vector-analysis operators. These are the cochain adjoints of the
oriented boundary maps, represented over QFrac through a common denominator. -/
def Grad {m n p : Nat} := @coboundary0 m n p
def Rot {m n p : Nat} := @coboundary1 m n p
def Div {m n p : Nat} := @coboundary2 m n p

/-- Exact multiplication for unreduced rational pairs; positivity of both input
denominators makes the product denominator positive. -/
def qfracMul (x y : QFrac) : QFrac :=
  ⟨x.numerator * y.numerator,
   ⟨x.denominator.val * y.denominator.val,
    Nat.mul_pos x.denominator.property y.denominator.property⟩⟩

/-- Nonnegativity for the exact `QFrac` pair representation. Because its
denominator is positive, this is the usual rational sign test on the numerator. -/
def qfracNonnegative (x : QFrac) : Prop := 0 ≤ x.numerator

theorem int_square_nonnegative (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total 0 z with hz | hz
  · exact Int.mul_nonneg hz hz
  · have hneg : 0 ≤ -z := by omega
    simpa [Int.neg_mul_neg] using Int.mul_nonneg hneg hneg

theorem qfrac_square_numerator_nonnegative (x : QFrac) :
    qfracNonnegative (qfracMul x x) :=
  int_square_nonnegative x.numerator

theorem qfrac_square_numerator_zero_iff (x : QFrac) :
    (qfracMul x x).numerator = 0 ↔ x.numerator = 0 := by
  change x.numerator * x.numerator = 0 ↔ x.numerator = 0
  rw [Int.mul_eq_zero]
  simp

/-! ### Finite sums on the vertex, edge, and triangle carriers

The 0-, 1-, and 2-cochain pairings below use unit diagonal weights, matching
`hodgeVertexWeight`, `hodgeEdgeWeight`, and `hodgeFaceWeight`. A `QFracCochainOn`
stores one common positive denominator, so the exact pairing has denominator
equal to the product of the two cochain denominators and an integer dot-product
as numerator. -/

def sumVertexInt {m n p : Nat} (f : GridVertex3 m n p → Int) : Int :=
  sumFinInt (p + 1) (fun k => sumFinInt (n + 1) (fun j =>
    sumFinInt (m + 1) (fun i => f (i, j, k))))

theorem sumVertexInt_nonneg {m n p : Nat} (f : GridVertex3 m n p → Int)
    (hf : ∀ v, 0 ≤ f v) : 0 ≤ sumVertexInt f := by
  unfold sumVertexInt
  apply sumFinInt_nonneg
  intro k
  apply sumFinInt_nonneg
  intro j
  apply sumFinInt_nonneg
  intro i
  exact hf (i, j, k)

theorem sumVertexInt_nonneg_eq_zero {m n p : Nat} (f : GridVertex3 m n p → Int)
    (hf : ∀ v, 0 ≤ f v) (hs : sumVertexInt f = 0) : ∀ v, f v = 0 := by
  unfold sumVertexInt at hs
  have hk : ∀ k, sumFinInt (n + 1) (fun j => sumFinInt (m + 1)
      (fun i => f (i, j, k))) = 0 := by
    apply sumFinInt_nonneg_eq_zero
    · intro k
      apply sumFinInt_nonneg
      intro j
      apply sumFinInt_nonneg
      intro i
      exact hf (i, j, k)
    · exact hs
  have hj : ∀ k j, sumFinInt (m + 1) (fun i => f (i, j, k)) = 0 := by
    intro k j
    have hzeros := sumFinInt_nonneg_eq_zero (n + 1)
      (fun j => sumFinInt (m + 1) (fun i => f (i, j, k)))
      (by intro j; apply sumFinInt_nonneg; intro i; exact hf (i, j, k)) (hk k)
    exact hzeros j
  intro v
  rcases v with ⟨i, j, k⟩
  have hi := sumFinInt_nonneg_eq_zero (m + 1)
    (fun i => f (i, j, k)) (by intro i; exact hf (i, j, k)) (hj k j)
  exact hi i

theorem sumVertexInt_sub {m n p : Nat} (f g : GridVertex3 m n p → Int) :
    sumVertexInt (fun v => f v - g v) = sumVertexInt f - sumVertexInt g := by
  simp [sumVertexInt, sumFinInt_sub]

theorem sumVertexInt_int_mul_left {m n p : Nat} (c : Int)
    (f : GridVertex3 m n p → Int) :
    sumVertexInt (fun v => c * f v) = c * sumVertexInt f := by
  simp [sumVertexInt, sumFinInt_int_mul_left]

/-- Cardinality of the full ordered vertex carrier, as an integer. -/
def gridVertexCountInt (m n p : Nat) : Int :=
  (p + 1 : Int) * ((n + 1 : Int) * (m + 1 : Int))

theorem sumVertexInt_const {m n p : Nat} (c : Int) :
    sumVertexInt (fun _ : GridVertex3 m n p => c) = gridVertexCountInt m n p * c := by
  simp [sumVertexInt, gridVertexCountInt, sumFinInt_const]
  simp [Int.mul_assoc]

theorem gridVertexCountInt_pos (m n p : Nat) : 0 < gridVertexCountInt m n p := by
  unfold gridVertexCountInt
  apply Int.mul_pos
  · omega
  · apply Int.mul_pos <;> omega

def sumEdgeInt {m n p : Nat} (f : EdgeSimplex3 m n p → Int) : Int :=
  sumVertexInt (fun a => sumVertexInt (fun b => f (a, b)))

theorem sumEdgeInt_nonneg {m n p : Nat} (f : EdgeSimplex3 m n p → Int)
    (hf : ∀ e, 0 ≤ f e) : 0 ≤ sumEdgeInt f := by
  unfold sumEdgeInt
  apply sumVertexInt_nonneg
  intro a
  apply sumVertexInt_nonneg
  intro b
  exact hf (a, b)

theorem sumEdgeInt_nonneg_eq_zero {m n p : Nat} (f : EdgeSimplex3 m n p → Int)
    (hf : ∀ e, 0 ≤ f e) (hs : sumEdgeInt f = 0) : ∀ e, f e = 0 := by
  unfold sumEdgeInt at hs
  have ha : ∀ a, sumVertexInt (fun b => f (a, b)) = 0 := by
    apply sumVertexInt_nonneg_eq_zero
    · intro a
      apply sumVertexInt_nonneg
      intro b
      exact hf (a, b)
    · exact hs
  intro e
  rcases e with ⟨a, b⟩
  have hb := sumVertexInt_nonneg_eq_zero (fun b => f (a, b))
    (by intro b; exact hf (a, b)) (ha a)
  exact hb b

theorem sumEdgeInt_sub {m n p : Nat} (f g : EdgeSimplex3 m n p → Int) :
    sumEdgeInt (fun e => f e - g e) = sumEdgeInt f - sumEdgeInt g := by
  simp [sumEdgeInt, sumVertexInt_sub]

theorem sumEdgeInt_int_mul_left {m n p : Nat} (c : Int)
    (f : EdgeSimplex3 m n p → Int) :
    sumEdgeInt (fun e => c * f e) = c * sumEdgeInt f := by
  simp [sumEdgeInt, sumVertexInt_int_mul_left]

private theorem sumFinInt_congr {N : Nat} {f g : Fin N → Int}
    (h : ∀ i, f i = g i) : sumFinInt N f = sumFinInt N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
      simp only [sumFinInt]
      rw [h (Fin.last n)]
      congr 1
      apply ih
      intro i
      exact h i.castSucc

private theorem sumSwapPrefix1 (a m n : Nat)
    (F : Fin a → Fin m → Fin n → Int) :
    sumFinInt a (fun x => sumFinInt m (fun i => sumFinInt n (fun j => F x i j))) =
      sumFinInt a (fun x => sumFinInt n (fun j => sumFinInt m (fun i => F x i j))) := by
  apply sumFinInt_congr
  intro x
  exact sumFinInt_swap m n (F x)

private theorem sumSwapPrefix2 (a b m n : Nat)
    (F : Fin a → Fin b → Fin m → Fin n → Int) :
    sumFinInt a (fun x => sumFinInt b (fun y =>
      sumFinInt m (fun i => sumFinInt n (fun j => F x y i j)))) =
      sumFinInt a (fun x => sumFinInt b (fun y =>
        sumFinInt n (fun j => sumFinInt m (fun i => F x y i j)))) := by
  apply sumFinInt_congr
  intro x
  apply sumFinInt_congr
  intro y
  exact sumFinInt_swap m n (F x y)

private theorem sumSwapPrefix3 (a b c m n : Nat)
    (F : Fin a → Fin b → Fin c → Fin m → Fin n → Int) :
    sumFinInt a (fun x => sumFinInt b (fun y => sumFinInt c (fun z =>
      sumFinInt m (fun i => sumFinInt n (fun j => F x y z i j))))) =
      sumFinInt a (fun x => sumFinInt b (fun y => sumFinInt c (fun z =>
        sumFinInt n (fun j => sumFinInt m (fun i => F x y z i j))))) := by
  apply sumFinInt_congr
  intro x
  apply sumFinInt_congr
  intro y
  apply sumFinInt_congr
  intro z
  exact sumFinInt_swap m n (F x y z)

private theorem sumSwapPrefix4 (a b c d m n : Nat)
    (F : Fin a → Fin b → Fin c → Fin d → Fin m → Fin n → Int) :
    sumFinInt a (fun x => sumFinInt b (fun y => sumFinInt c (fun z =>
      sumFinInt d (fun w => sumFinInt m (fun i => sumFinInt n (fun j => F x y z w i j)))))) =
      sumFinInt a (fun x => sumFinInt b (fun y => sumFinInt c (fun z =>
        sumFinInt d (fun w => sumFinInt n (fun j => sumFinInt m (fun i => F x y z w i j)))))) := by
  apply sumFinInt_congr
  intro x
  apply sumFinInt_congr
  intro y
  apply sumFinInt_congr
  intro z
  apply sumFinInt_congr
  intro w
  exact sumFinInt_swap m n (F x y z w)

private def sumFin6 (a b c d e f : Nat)
    (F : Fin a → Fin b → Fin c → Fin d → Fin e → Fin f → Int) : Int :=
  sumFinInt a (fun i => sumFinInt b (fun j => sumFinInt c (fun k =>
    sumFinInt d (fun l => sumFinInt e (fun r => sumFinInt f (fun s => F i j k l r s))))))

private theorem sumFin6_swap_12 (a b c d e f : Nat)
    (F : Fin a → Fin b → Fin c → Fin d → Fin e → Fin f → Int) :
    sumFin6 a b c d e f F =
      sumFin6 b a c d e f (fun j i k l r s => F i j k l r s) := by
  unfold sumFin6
  exact sumFinInt_swap a b (fun i j => sumFinInt c (fun k => sumFinInt d (fun l =>
    sumFinInt e (fun r => sumFinInt f (fun s => F i j k l r s)))))

private theorem sumFin6_swap_23 (a b c d e f : Nat)
    (F : Fin a → Fin b → Fin c → Fin d → Fin e → Fin f → Int) :
    sumFin6 a b c d e f F =
      sumFin6 a c b d e f (fun i k j l r s => F i j k l r s) := by
  unfold sumFin6
  exact sumSwapPrefix1 a b c (fun i j k => sumFinInt d (fun l => sumFinInt e (fun r =>
    sumFinInt f (fun s => F i j k l r s))))

private theorem sumFin6_swap_34 (a b c d e f : Nat)
    (F : Fin a → Fin b → Fin c → Fin d → Fin e → Fin f → Int) :
    sumFin6 a b c d e f F =
      sumFin6 a b d c e f (fun i j l k r s => F i j k l r s) := by
  unfold sumFin6
  exact sumSwapPrefix2 a b c d (fun i j k l => sumFinInt e (fun r =>
    sumFinInt f (fun s => F i j k l r s)))

private theorem sumFin6_swap_45 (a b c d e f : Nat)
    (F : Fin a → Fin b → Fin c → Fin d → Fin e → Fin f → Int) :
    sumFin6 a b c d e f F =
      sumFin6 a b c e d f (fun i j k r l s => F i j k l r s) := by
  unfold sumFin6
  exact sumSwapPrefix3 a b c d e (fun i j k l r => sumFinInt f (fun s => F i j k l r s))

private theorem sumFin6_swap_56 (a b c d e f : Nat)
    (F : Fin a → Fin b → Fin c → Fin d → Fin e → Fin f → Int) :
    sumFin6 a b c d e f F =
      sumFin6 a b c d f e (fun i j k l s r => F i j k l r s) := by
  unfold sumFin6
  exact sumSwapPrefix4 a b c d e f F

private theorem sumFin6_pair_swap (a b c : Nat)
    (F : Fin a → Fin b → Fin c → Fin a → Fin b → Fin c → Int) :
    sumFin6 a b c a b c F =
      sumFin6 a b c a b c (fun x y z u v w => F u v w x y z) := by
  rw [sumFin6_swap_34, sumFin6_swap_23, sumFin6_swap_12,
      sumFin6_swap_45, sumFin6_swap_34, sumFin6_swap_23,
      sumFin6_swap_56, sumFin6_swap_45, sumFin6_swap_34]

theorem sumVertexInt_pair_swap {m n p : Nat}
    (f : EdgeSimplex3 m n p → Int) :
    sumEdgeInt f = sumVertexInt (fun b => sumVertexInt (fun a => f (a, b))) := by
  change sumFin6 (p + 1) (n + 1) (m + 1) (p + 1) (n + 1) (m + 1)
      (fun ak aj ai bk bj bi => f ((ai, aj, ak), (bi, bj, bk))) = _
  exact sumFin6_pair_swap (p + 1) (n + 1) (m + 1)
    (fun ak aj ai bk bj bi => f ((ai, aj, ak), (bi, bj, bk)))

theorem sumEdgeInt_target_mul {m n p : Nat}
    (phi : GridVertex3 m n p → Int) (u : EdgeSimplex3 m n p → Int) :
    sumEdgeInt (fun e => phi e.2 * u e) =
      sumVertexInt (fun b => phi b * sumVertexInt (fun a => u (a, b))) := by
  calc
    sumEdgeInt (fun e => phi e.2 * u e) =
        sumVertexInt (fun b => sumVertexInt (fun a => phi b * u (a, b))) :=
      sumVertexInt_pair_swap _
    _ = sumVertexInt (fun b => phi b * sumVertexInt (fun a => u (a, b))) := by
      simp only [sumVertexInt_int_mul_left]

theorem sumEdgeInt_source_mul {m n p : Nat}
    (phi : GridVertex3 m n p → Int) (u : EdgeSimplex3 m n p → Int) :
    sumEdgeInt (fun e => phi e.1 * u e) =
      sumVertexInt (fun a => phi a * sumVertexInt (fun b => u (a, b))) := by
  calc
    sumEdgeInt (fun e => phi e.1 * u e) =
        sumVertexInt (fun a => sumVertexInt (fun b => phi a * u (a, b))) := rfl
    _ = sumVertexInt (fun a => phi a * sumVertexInt (fun b => u (a, b))) := by
      simp only [sumVertexInt_int_mul_left]

def sumTriangleInt {m n p : Nat} (f : TriangleSimplex3 m n p → Int) : Int :=
  sumEdgeInt (m := m) (n := n) (p := p)
    (fun e : EdgeSimplex3 m n p => sumVertexInt (fun c => f (e.1, e.2, c)))

theorem sumTriangleInt_nonneg {m n p : Nat} (f : TriangleSimplex3 m n p → Int)
    (hf : ∀ t, 0 ≤ f t) : 0 ≤ sumTriangleInt f := by
  unfold sumTriangleInt
  apply sumEdgeInt_nonneg
  intro e
  apply sumVertexInt_nonneg
  intro c
  exact hf (e.1, e.2, c)

theorem sumTriangleInt_nonneg_eq_zero {m n p : Nat}
    (f : TriangleSimplex3 m n p → Int) (hf : ∀ t, 0 ≤ f t)
    (hs : sumTriangleInt f = 0) : ∀ t, f t = 0 := by
  unfold sumTriangleInt at hs
  have he : ∀ e : EdgeSimplex3 m n p,
      sumVertexInt (fun c => f (e.1, e.2, c)) = 0 := by
    apply sumEdgeInt_nonneg_eq_zero
    · intro e
      apply sumVertexInt_nonneg
      intro c
      exact hf (e.1, e.2, c)
    · exact hs
  intro t
  rcases t with ⟨a, b, c⟩
  have hc := sumVertexInt_nonneg_eq_zero (fun c => f (a, b, c))
    (by intro c; exact hf (a, b, c)) (he (a, b))
  exact hc c

private theorem sumVertexInt_congr {m n p : Nat} {f g : GridVertex3 m n p → Int}
    (h : ∀ v, f v = g v) : sumVertexInt f = sumVertexInt g := by
  unfold sumVertexInt
  apply sumFinInt_congr
  intro k
  apply sumFinInt_congr
  intro j
  apply sumFinInt_congr
  intro i
  exact h (i, j, k)

private theorem sumVertexInt_swap_prefix0 {m n p : Nat}
    (F : GridVertex3 m n p → GridVertex3 m n p → Int) :
    sumVertexInt (fun a => sumVertexInt (fun b => F a b)) =
      sumVertexInt (fun b => sumVertexInt (fun a => F a b)) := by
  change sumEdgeInt (fun e => F e.1 e.2) = _
  exact sumVertexInt_pair_swap _

private theorem sumVertexInt_swap_prefix1 {m n p : Nat}
    (F : GridVertex3 m n p → GridVertex3 m n p → GridVertex3 m n p → Int) :
    sumVertexInt (fun x => sumVertexInt (fun a => sumVertexInt (fun b => F x a b))) =
      sumVertexInt (fun x => sumVertexInt (fun b => sumVertexInt (fun a => F x a b))) := by
  apply sumVertexInt_congr
  intro x
  exact sumVertexInt_swap_prefix0 (fun a b => F x a b)

private theorem sumVertexInt_swap_prefix2 {m n p : Nat}
    (F : GridVertex3 m n p → GridVertex3 m n p → GridVertex3 m n p →
      GridVertex3 m n p → Int) :
    sumVertexInt (fun x => sumVertexInt (fun y =>
      sumVertexInt (fun a => sumVertexInt (fun b => F x y a b)))) =
      sumVertexInt (fun x => sumVertexInt (fun y =>
        sumVertexInt (fun b => sumVertexInt (fun a => F x y a b)))) := by
  apply sumVertexInt_congr
  intro x
  apply sumVertexInt_congr
  intro y
  exact sumVertexInt_swap_prefix0 (fun a b => F x y a b)

private theorem sumVertexInt_swap_prefix3 {m n p : Nat}
    (F : GridVertex3 m n p → GridVertex3 m n p → GridVertex3 m n p →
      GridVertex3 m n p → GridVertex3 m n p → Int) :
    sumVertexInt (fun x => sumVertexInt (fun y => sumVertexInt (fun z =>
      sumVertexInt (fun a => sumVertexInt (fun b => F x y z a b))))) =
      sumVertexInt (fun x => sumVertexInt (fun y => sumVertexInt (fun z =>
        sumVertexInt (fun b => sumVertexInt (fun a => F x y z a b))))) := by
  apply sumVertexInt_congr
  intro x
  apply sumVertexInt_congr
  intro y
  apply sumVertexInt_congr
  intro z
  exact sumVertexInt_swap_prefix0 (fun a b => F x y z a b)

set_option maxHeartbeats 1000000 in
theorem sumTriangleEdge_pair_swap {m n p : Nat}
    (F : EdgeSimplex3 m n p → TriangleSimplex3 m n p → Int) :
    sumTriangleInt (fun t => sumEdgeInt (fun e => F e t)) =
      sumEdgeInt (fun e => sumTriangleInt (fun t => F e t)) := by
  change sumVertexInt (fun a => sumVertexInt (fun b => sumVertexInt (fun c =>
      sumVertexInt (fun x => sumVertexInt (fun y => F (x, y) (a, b, c)))))) =
    sumVertexInt (fun x => sumVertexInt (fun y => sumVertexInt (fun a =>
      sumVertexInt (fun b => sumVertexInt (fun c => F (x, y) (a, b, c))))))
  calc
    _ = sumVertexInt (fun a => sumVertexInt (fun b => sumVertexInt (fun x =>
          sumVertexInt (fun c => sumVertexInt (fun y => F (x, y) (a, b, c)))))) :=
      sumVertexInt_swap_prefix2 (fun a b c x =>
        sumVertexInt (fun y => F (x, y) (a, b, c)))
    _ = sumVertexInt (fun a => sumVertexInt (fun x => sumVertexInt (fun b =>
          sumVertexInt (fun c => sumVertexInt (fun y => F (x, y) (a, b, c)))))) :=
      sumVertexInt_swap_prefix1 (fun a b x =>
        sumVertexInt (fun c => sumVertexInt (fun y => F (x, y) (a, b, c))))
    _ = sumVertexInt (fun x => sumVertexInt (fun a => sumVertexInt (fun b =>
          sumVertexInt (fun c => sumVertexInt (fun y => F (x, y) (a, b, c)))))) :=
      sumVertexInt_swap_prefix0 (fun a x =>
        sumVertexInt (fun b => sumVertexInt (fun c =>
          sumVertexInt (fun y => F (x, y) (a, b, c)))))
    _ = sumVertexInt (fun x => sumVertexInt (fun a => sumVertexInt (fun b =>
          sumVertexInt (fun y => sumVertexInt (fun c => F (x, y) (a, b, c)))))) :=
      sumVertexInt_swap_prefix3 (fun x a b c y => F (x, y) (a, b, c))
    _ = sumVertexInt (fun x => sumVertexInt (fun a => sumVertexInt (fun y =>
          sumVertexInt (fun b => sumVertexInt (fun c => F (x, y) (a, b, c)))))) :=
      sumVertexInt_swap_prefix2 (fun x a b y =>
        sumVertexInt (fun c => F (x, y) (a, b, c)))
    _ = sumVertexInt (fun x => sumVertexInt (fun y => sumVertexInt (fun a =>
          sumVertexInt (fun b => sumVertexInt (fun c => F (x, y) (a, b, c)))))) :=
      sumVertexInt_swap_prefix1 (fun x a y =>
        sumVertexInt (fun b => sumVertexInt (fun c => F (x, y) (a, b, c))))

private theorem sumTriangleInt_sub {m n p : Nat}
    (f g : TriangleSimplex3 m n p → Int) :
    sumTriangleInt (fun t => f t - g t) = sumTriangleInt f - sumTriangleInt g := by
  simp [sumTriangleInt, sumEdgeInt, sumVertexInt_sub]

private theorem sumTriangleInt_add {m n p : Nat}
    (f g : TriangleSimplex3 m n p → Int) :
    sumTriangleInt (fun t => f t + g t) = sumTriangleInt f + sumTriangleInt g := by
  simp [sumTriangleInt, sumEdgeInt, sumVertexInt, sumFinInt_add]

theorem sumTriangleInt_slot23 {m n p : Nat}
    (u : EdgeSimplex3 m n p → Int) (psi : TriangleSimplex3 m n p → Int) :
    sumTriangleInt (fun t => u (t.2.1, t.2.2) * psi t) =
      sumEdgeInt (fun e => u e * sumVertexInt (fun a => psi (a, e.1, e.2))) := by
  change sumVertexInt (fun a => sumVertexInt (fun b => sumVertexInt (fun c =>
      u (b, c) * psi (a, b, c)))) =
    sumVertexInt (fun b => sumVertexInt (fun c =>
      u (b, c) * sumVertexInt (fun a => psi (a, b, c))))
  calc
    _ = sumVertexInt (fun b => sumVertexInt (fun a => sumVertexInt (fun c =>
          u (b, c) * psi (a, b, c)))) :=
      sumVertexInt_swap_prefix0 (fun a b =>
        sumVertexInt (fun c => u (b, c) * psi (a, b, c)))
    _ = sumVertexInt (fun b => sumVertexInt (fun c => sumVertexInt (fun a =>
          u (b, c) * psi (a, b, c)))) :=
      sumVertexInt_swap_prefix1 (fun b a c => u (b, c) * psi (a, b, c))
    _ = sumVertexInt (fun b => sumVertexInt (fun c =>
          u (b, c) * sumVertexInt (fun a => psi (a, b, c)))) := by
      congr 1
      funext b
      congr 1
      funext c
      exact sumVertexInt_int_mul_left (u (b, c)) (fun a => psi (a, b, c))

theorem sumTriangleInt_slot13 {m n p : Nat}
    (u : EdgeSimplex3 m n p → Int) (psi : TriangleSimplex3 m n p → Int) :
    sumTriangleInt (fun t => u (t.1, t.2.2) * psi t) =
      sumEdgeInt (fun e => u e * sumVertexInt (fun b => psi (e.1, b, e.2))) := by
  change sumVertexInt (fun a => sumVertexInt (fun b => sumVertexInt (fun c =>
      u (a, c) * psi (a, b, c)))) =
    sumVertexInt (fun a => sumVertexInt (fun c =>
      u (a, c) * sumVertexInt (fun b => psi (a, b, c))))
  calc
    _ = sumVertexInt (fun a => sumVertexInt (fun c => sumVertexInt (fun b =>
          u (a, c) * psi (a, b, c)))) :=
      sumVertexInt_swap_prefix1 (fun a b c => u (a, c) * psi (a, b, c))
    _ = sumVertexInt (fun a => sumVertexInt (fun c =>
          u (a, c) * sumVertexInt (fun b => psi (a, b, c)))) := by
      congr 1
      funext a
      congr 1
      funext c
      exact sumVertexInt_int_mul_left (u (a, c)) (fun b => psi (a, b, c))

theorem sumTriangleInt_slot12 {m n p : Nat}
    (u : EdgeSimplex3 m n p → Int) (psi : TriangleSimplex3 m n p → Int) :
    sumTriangleInt (fun t => u (t.1, t.2.1) * psi t) =
      sumEdgeInt (fun e => u e * sumVertexInt (fun c => psi (e.1, e.2, c))) := by
  change sumVertexInt (fun a => sumVertexInt (fun b => sumVertexInt (fun c =>
      u (a, b) * psi (a, b, c)))) =
    sumVertexInt (fun a => sumVertexInt (fun b =>
      u (a, b) * sumVertexInt (fun c => psi (a, b, c))))
  calc
    _ = sumVertexInt (fun a => sumVertexInt (fun b =>
          u (a, b) * sumVertexInt (fun c => psi (a, b, c)))) := by
      congr 1
      funext a
      congr 1
      funext b
      exact sumVertexInt_int_mul_left (u (a, b)) (fun c => psi (a, b, c))

def qfracInner0 {m n p : Nat} (f g : QFracCochainOn (GridVertex3 m n p)) : QFrac :=
  ⟨sumVertexInt (fun v => f.numerator v * g.numerator v),
   ⟨f.denominator.val * g.denominator.val,
    Nat.mul_pos f.denominator.property g.denominator.property⟩⟩

def qfracInner1 {m n p : Nat} (f g : QFracCochainOn (EdgeSimplex3 m n p)) : QFrac :=
  ⟨sumEdgeInt (fun e => f.numerator e * g.numerator e),
   ⟨f.denominator.val * g.denominator.val,
    Nat.mul_pos f.denominator.property g.denominator.property⟩⟩

def qfracInner2 {m n p : Nat} (f g : QFracCochainOn (TriangleSimplex3 m n p)) : QFrac :=
  ⟨sumTriangleInt (fun t => f.numerator t * g.numerator t),
   ⟨f.denominator.val * g.denominator.val,
    Nat.mul_pos f.denominator.property g.denominator.property⟩⟩

/-! ### Finite transposed coboundaries

Boundary convention for these candidate adjoints: use the full finite ordered
simplex carriers already declared above, with no zero-boundary restriction. Thus
the transpose includes every ordered vertex, edge, or triangle address in the
carrier. The formulas below are the coefficientwise transposes of the registered
incidence formulas; the finite-sum adjointness identities are separate theorems
and remain proof obligations. -/

/-- Candidate transpose of `Grad`: incoming edge coefficients minus outgoing
edge coefficients at a vertex. The denominator is inherited from the edge cochain. -/
def GradStar {m n p : Nat} (u : QFracCochainOn (EdgeSimplex3 m n p)) :
    QFracCochainOn (GridVertex3 m n p) :=
  ⟨u.denominator, fun v =>
    sumVertexInt (fun a => u.numerator (a, v)) -
      sumVertexInt (fun b => u.numerator (v, b))⟩

/-- Candidate transpose of `Rot`: signed triangle coefficients incident to an
ordered edge, with the three slots matching `coboundary1`. -/
def RotStar {m n p : Nat} (psi : QFracCochainOn (TriangleSimplex3 m n p)) :
    QFracCochainOn (EdgeSimplex3 m n p) :=
  ⟨psi.denominator, fun e =>
    sumVertexInt (fun a => psi.numerator (a, e.1, e.2)) -
      sumVertexInt (fun b => psi.numerator (e.1, b, e.2)) +
        sumVertexInt (fun c => psi.numerator (e.1, e.2, c))⟩

theorem qfracInner_GradStar_denominator {m n p : Nat}
    (phi : QFracCochainOn (GridVertex3 m n p))
    (u : QFracCochainOn (EdgeSimplex3 m n p)) :
    (qfracInner1 (Grad phi) u).denominator =
      (qfracInner0 phi (GradStar u)).denominator := rfl

theorem qfracInner_GradStar_numerator {m n p : Nat}
    (phi : QFracCochainOn (GridVertex3 m n p))
    (u : QFracCochainOn (EdgeSimplex3 m n p)) :
    (qfracInner1 (Grad phi) u).numerator =
      (qfracInner0 phi (GradStar u)).numerator := by
  change sumEdgeInt (fun e =>
      (phi.numerator e.2 - phi.numerator e.1) * u.numerator e) =
    sumVertexInt (fun v => phi.numerator v *
      (sumVertexInt (fun a => u.numerator (a, v)) -
        sumVertexInt (fun b => u.numerator (v, b))))
  calc
    sumEdgeInt (fun e =>
        (phi.numerator e.2 - phi.numerator e.1) * u.numerator e) =
      sumEdgeInt (fun e => phi.numerator e.2 * u.numerator e -
        phi.numerator e.1 * u.numerator e) := by
      congr 1
      funext e
      exact Int.sub_mul (phi.numerator e.2) (phi.numerator e.1) (u.numerator e)
    _ = sumEdgeInt (fun e => phi.numerator e.2 * u.numerator e) -
        sumEdgeInt (fun e => phi.numerator e.1 * u.numerator e) := sumEdgeInt_sub _ _
    _ = sumVertexInt (fun v => phi.numerator v *
          sumVertexInt (fun a => u.numerator (a, v))) -
        sumVertexInt (fun v => phi.numerator v *
          sumVertexInt (fun b => u.numerator (v, b))) := by
      rw [sumEdgeInt_target_mul, sumEdgeInt_source_mul]
    _ = sumVertexInt (fun v => phi.numerator v *
          (sumVertexInt (fun a => u.numerator (a, v)) -
            sumVertexInt (fun b => u.numerator (v, b)))) := by
      calc
        _ = sumVertexInt (fun v => phi.numerator v *
              sumVertexInt (fun a => u.numerator (a, v)) -
              phi.numerator v * sumVertexInt (fun b => u.numerator (v, b))) :=
          (sumVertexInt_sub _ _).symm
        _ = sumVertexInt (fun v => phi.numerator v *
              (sumVertexInt (fun a => u.numerator (a, v)) -
                sumVertexInt (fun b => u.numerator (v, b)))) := by
          congr 1
          funext v
          exact (Int.mul_sub (phi.numerator v)
            (sumVertexInt (fun a => u.numerator (a, v)))
            (sumVertexInt (fun b => u.numerator (v, b)))).symm

theorem qfracInner_GradStar_adjoint {m n p : Nat}
    (phi : QFracCochainOn (GridVertex3 m n p))
    (u : QFracCochainOn (EdgeSimplex3 m n p)) :
    qfracInner1 (Grad phi) u = qfracInner0 phi (GradStar u) := by
  rw [GeometryGrammarV01.QFrac.mk.injEq]
  constructor
  · exact qfracInner_GradStar_numerator phi u
  · exact qfracInner_GradStar_denominator phi u

theorem qfracInner_RotStar_denominator {m n p : Nat}
    (u : QFracCochainOn (EdgeSimplex3 m n p))
    (psi : QFracCochainOn (TriangleSimplex3 m n p)) :
    (qfracInner2 (Rot u) psi).denominator =
      (qfracInner1 u (RotStar psi)).denominator := rfl

private theorem sumEdgeInt_add {m n p : Nat}
    (f g : EdgeSimplex3 m n p → Int) :
    sumEdgeInt (fun e => f e + g e) = sumEdgeInt f + sumEdgeInt g := by
  simp [sumEdgeInt, sumVertexInt, sumFinInt_add]

theorem qfracInner_RotStar_numerator {m n p : Nat}
    (u : QFracCochainOn (EdgeSimplex3 m n p))
    (psi : QFracCochainOn (TriangleSimplex3 m n p)) :
    (qfracInner2 (Rot u) psi).numerator =
      (qfracInner1 u (RotStar psi)).numerator := by
  change sumTriangleInt (fun t =>
      (u.numerator (t.2.1, t.2.2) - u.numerator (t.1, t.2.2) +
        u.numerator (t.1, t.2.1)) * psi.numerator t) =
    sumEdgeInt (fun e => u.numerator e *
      (sumVertexInt (fun a => psi.numerator (a, e.1, e.2)) -
        sumVertexInt (fun b => psi.numerator (e.1, b, e.2)) +
          sumVertexInt (fun c => psi.numerator (e.1, e.2, c))))
  calc
    _ = sumTriangleInt (fun t =>
          u.numerator (t.2.1, t.2.2) * psi.numerator t -
            u.numerator (t.1, t.2.2) * psi.numerator t +
              u.numerator (t.1, t.2.1) * psi.numerator t) := by
      congr 1
      funext t
      simp only [Int.add_mul, Int.sub_mul]
    _ = (sumTriangleInt (fun t =>
          u.numerator (t.2.1, t.2.2) * psi.numerator t) -
        sumTriangleInt (fun t =>
          u.numerator (t.1, t.2.2) * psi.numerator t)) +
        sumTriangleInt (fun t =>
          u.numerator (t.1, t.2.1) * psi.numerator t) := by
      rw [sumTriangleInt_add, sumTriangleInt_sub]
    _ = (sumEdgeInt (fun e => u.numerator e *
          sumVertexInt (fun a => psi.numerator (a, e.1, e.2))) -
        sumEdgeInt (fun e => u.numerator e *
          sumVertexInt (fun b => psi.numerator (e.1, b, e.2))) +
        sumEdgeInt (fun e => u.numerator e *
          sumVertexInt (fun c => psi.numerator (e.1, e.2, c)))) := by
      rw [sumTriangleInt_slot23, sumTriangleInt_slot13, sumTriangleInt_slot12]
    _ = sumEdgeInt (fun e => u.numerator e *
          (sumVertexInt (fun a => psi.numerator (a, e.1, e.2)) -
            sumVertexInt (fun b => psi.numerator (e.1, b, e.2)) +
              sumVertexInt (fun c => psi.numerator (e.1, e.2, c)))) := by
      rw [← sumEdgeInt_sub, ← sumEdgeInt_add]
      congr 1
      funext e
      simp only [Int.mul_add, Int.mul_sub]

theorem qfracInner_RotStar_adjoint {m n p : Nat}
    (u : QFracCochainOn (EdgeSimplex3 m n p))
    (psi : QFracCochainOn (TriangleSimplex3 m n p)) :
    qfracInner2 (Rot u) psi = qfracInner1 u (RotStar psi) := by
  rw [GeometryGrammarV01.QFrac.mk.injEq]
  constructor
  · exact qfracInner_RotStar_numerator u psi
  · exact qfracInner_RotStar_denominator u psi

/-- A 1-cochain is harmonic when its finite transpose divergence and its curl
both vanish coefficientwise on the integer numerators. -/
def Harmonic1 {m n p : Nat} (h : QFracCochainOn (EdgeSimplex3 m n p)) : Prop :=
  (∀ v, (GradStar h).numerator v = 0) ∧
  (∀ t, (Rot h).numerator t = 0)

/-- Addition of common-denominator cochains; the equality witness prevents a
coefficientwise numerator sum from being mistaken for addition at unequal scales. -/
def qfracCochainAddSameDen {α : Type} (f g : QFracCochainOn α)
    (_hden : f.denominator = g.denominator) : QFracCochainOn α :=
  ⟨f.denominator, fun x => f.numerator x + g.numerator x⟩

/-- Coefficientwise subtraction with a certified shared positive denominator. -/
def qfracCochainSubSameDen {α : Type} (f g : QFracCochainOn α)
    (_hden : f.denominator = g.denominator) : QFracCochainOn α :=
  ⟨f.denominator, fun x => f.numerator x - g.numerator x⟩

private theorem sumVertexInt_add {m n p : Nat}
    (f g : GridVertex3 m n p → Int) :
    sumVertexInt (fun v => f v + g v) = sumVertexInt f + sumVertexInt g := by
  simp [sumVertexInt, sumFinInt_add]

theorem Grad_add_numerator {m n p : Nat}
    (f g : QFracCochainOn (GridVertex3 m n p))
    (hden : f.denominator = g.denominator) (e : EdgeSimplex3 m n p) :
    (Grad (qfracCochainAddSameDen f g hden)).numerator e =
      (Grad f).numerator e + (Grad g).numerator e := by
  simp [Grad, coboundary0, qfracCochainAddSameDen]
  omega

theorem Grad_sub_numerator {m n p : Nat}
    (f g : QFracCochainOn (GridVertex3 m n p))
    (hden : f.denominator = g.denominator) (e : EdgeSimplex3 m n p) :
    (Grad (qfracCochainSubSameDen f g hden)).numerator e =
      (Grad f).numerator e - (Grad g).numerator e := by
  simp [Grad, coboundary0, qfracCochainSubSameDen]
  omega

theorem Rot_add_numerator {m n p : Nat}
    (f g : QFracCochainOn (EdgeSimplex3 m n p))
    (hden : f.denominator = g.denominator) (t : TriangleSimplex3 m n p) :
    (Rot (qfracCochainAddSameDen f g hden)).numerator t =
      (Rot f).numerator t + (Rot g).numerator t := by
  simp [Rot, coboundary1, qfracCochainAddSameDen]
  omega

theorem Rot_sub_numerator {m n p : Nat}
    (f g : QFracCochainOn (EdgeSimplex3 m n p))
    (hden : f.denominator = g.denominator) (t : TriangleSimplex3 m n p) :
    (Rot (qfracCochainSubSameDen f g hden)).numerator t =
      (Rot f).numerator t - (Rot g).numerator t := by
  simp [Rot, coboundary1, qfracCochainSubSameDen]
  omega

theorem GradStar_add_numerator {m n p : Nat}
    (f g : QFracCochainOn (EdgeSimplex3 m n p))
    (hden : f.denominator = g.denominator) (v : GridVertex3 m n p) :
    (GradStar (qfracCochainAddSameDen f g hden)).numerator v =
      (GradStar f).numerator v + (GradStar g).numerator v := by
  simp [GradStar, qfracCochainAddSameDen, sumVertexInt_add]
  omega

theorem GradStar_sub_numerator {m n p : Nat}
    (f g : QFracCochainOn (EdgeSimplex3 m n p))
    (hden : f.denominator = g.denominator) (v : GridVertex3 m n p) :
    (GradStar (qfracCochainSubSameDen f g hden)).numerator v =
      (GradStar f).numerator v - (GradStar g).numerator v := by
  simp [GradStar, qfracCochainSubSameDen, sumVertexInt_sub]
  omega

theorem RotStar_add_numerator {m n p : Nat}
    (f g : QFracCochainOn (TriangleSimplex3 m n p))
    (hden : f.denominator = g.denominator) (e : EdgeSimplex3 m n p) :
    (RotStar (qfracCochainAddSameDen f g hden)).numerator e =
      (RotStar f).numerator e + (RotStar g).numerator e := by
  simp [RotStar, qfracCochainAddSameDen, sumVertexInt_add]
  omega

theorem RotStar_sub_numerator {m n p : Nat}
    (f g : QFracCochainOn (TriangleSimplex3 m n p))
    (hden : f.denominator = g.denominator) (e : EdgeSimplex3 m n p) :
    (RotStar (qfracCochainSubSameDen f g hden)).numerator e =
      (RotStar f).numerator e - (RotStar g).numerator e := by
  simp [RotStar, qfracCochainSubSameDen, sumVertexInt_sub]
  omega

theorem qfracInner0_numerator_add_left {m n p : Nat}
    (f g h : QFracCochainOn (GridVertex3 m n p)) (hden : f.denominator = g.denominator) :
    (qfracInner0 (qfracCochainAddSameDen f g hden) h).numerator =
      (qfracInner0 f h).numerator + (qfracInner0 g h).numerator := by
  simp [qfracInner0, qfracCochainAddSameDen, sumVertexInt,
    Int.add_mul, sumFinInt_add]

theorem qfracInner1_numerator_add_left {m n p : Nat}
    (f g h : QFracCochainOn (EdgeSimplex3 m n p)) (hden : f.denominator = g.denominator) :
    (qfracInner1 (qfracCochainAddSameDen f g hden) h).numerator =
      (qfracInner1 f h).numerator + (qfracInner1 g h).numerator := by
  simp [qfracInner1, qfracCochainAddSameDen, sumEdgeInt, sumVertexInt,
    Int.add_mul, sumFinInt_add]

theorem qfracInner2_numerator_add_left {m n p : Nat}
    (f g h : QFracCochainOn (TriangleSimplex3 m n p))
    (hden : f.denominator = g.denominator) :
    (qfracInner2 (qfracCochainAddSameDen f g hden) h).numerator =
      (qfracInner2 f h).numerator + (qfracInner2 g h).numerator := by
  simp [qfracInner2, qfracCochainAddSameDen, sumTriangleInt, sumEdgeInt, sumVertexInt,
    Int.add_mul, sumFinInt_add]

theorem qfracInner0_comm {m n p : Nat}
    (f g : QFracCochainOn (GridVertex3 m n p)) : qfracInner0 f g = qfracInner0 g f := by
  simp [qfracInner0, sumVertexInt, Int.mul_comm, Nat.mul_comm]

theorem qfracInner1_comm {m n p : Nat}
    (f g : QFracCochainOn (EdgeSimplex3 m n p)) : qfracInner1 f g = qfracInner1 g f := by
  simp [qfracInner1, sumEdgeInt, sumVertexInt, Int.mul_comm, Nat.mul_comm]

theorem qfracInner2_comm {m n p : Nat}
    (f g : QFracCochainOn (TriangleSimplex3 m n p)) : qfracInner2 f g = qfracInner2 g f := by
  simp [qfracInner2, sumTriangleInt, sumEdgeInt, sumVertexInt,
    Int.mul_comm, Nat.mul_comm]

theorem qfracInner0_self_nonnegative {m n p : Nat}
    (f : QFracCochainOn (GridVertex3 m n p)) : qfracNonnegative (qfracInner0 f f) := by
  change 0 ≤ sumVertexInt (fun v => f.numerator v * f.numerator v)
  apply sumVertexInt_nonneg
  intro v
  exact int_square_nonnegative (f.numerator v)

theorem qfracInner0_self_zero_iff {m n p : Nat}
    (f : QFracCochainOn (GridVertex3 m n p)) :
    (qfracInner0 f f).numerator = 0 ↔ ∀ v, f.numerator v = 0 := by
  unfold qfracInner0
  constructor
  · intro hs
    have hz := sumVertexInt_nonneg_eq_zero
      (fun v => f.numerator v * f.numerator v)
      (by intro v; exact int_square_nonnegative _) hs
    intro v
    rcases Int.mul_eq_zero.mp (hz v) with h | h
    · exact h
    · exact h
  · intro h
    simp [sumVertexInt, h, sumFinInt_zero]

theorem qfracInner1_self_nonnegative {m n p : Nat}
    (f : QFracCochainOn (EdgeSimplex3 m n p)) : qfracNonnegative (qfracInner1 f f) := by
  change 0 ≤ sumEdgeInt (fun e => f.numerator e * f.numerator e)
  apply sumEdgeInt_nonneg
  intro e
  exact int_square_nonnegative (f.numerator e)

theorem qfracInner1_self_zero_iff {m n p : Nat}
    (f : QFracCochainOn (EdgeSimplex3 m n p)) :
    (qfracInner1 f f).numerator = 0 ↔ ∀ e, f.numerator e = 0 := by
  unfold qfracInner1
  constructor
  · intro hs
    have hz := sumEdgeInt_nonneg_eq_zero
      (fun e => f.numerator e * f.numerator e)
      (by intro e; exact int_square_nonnegative _) hs
    intro e
    rcases Int.mul_eq_zero.mp (hz e) with h | h
    · exact h
    · exact h
  · intro h
    simp [sumEdgeInt, sumVertexInt, h, sumFinInt_zero]

theorem qfracInner2_self_nonnegative {m n p : Nat}
    (f : QFracCochainOn (TriangleSimplex3 m n p)) : qfracNonnegative (qfracInner2 f f) := by
  change 0 ≤ sumTriangleInt (fun t => f.numerator t * f.numerator t)
  apply sumTriangleInt_nonneg
  intro t
  exact int_square_nonnegative (f.numerator t)

theorem qfracInner2_self_zero_iff {m n p : Nat}
    (f : QFracCochainOn (TriangleSimplex3 m n p)) :
    (qfracInner2 f f).numerator = 0 ↔ ∀ t, f.numerator t = 0 := by
  unfold qfracInner2
  constructor
  · intro hs
    have hz := sumTriangleInt_nonneg_eq_zero
      (fun t => f.numerator t * f.numerator t)
      (by intro t; exact int_square_nonnegative _) hs
    intro t
    rcases Int.mul_eq_zero.mp (hz t) with h | h
    · exact h
    · exact h
  · intro h
    simp [sumTriangleInt, sumEdgeInt, sumVertexInt, h, sumFinInt_zero]

def oneQFrac : QFrac := ⟨1, ⟨1, by decide⟩⟩

/-- A cochain represented directly by an exact QFrac value at each simplex. -/
abbrev QFracFieldCochain (α : Type) := α → QFrac

/-- Diagonal rational metric scaling used by the discrete Hodge star. It keeps
unreduced fraction pairs exact and performs no floating-point operation. -/
def hodgeMetricScale {α : Type} (weight : α → QFrac)
    (f : QFracFieldCochain α) : QFracFieldCochain α :=
  fun simplex => qfracMul (weight simplex) (f simplex)

def hodgeVertexWeight {m n p : Nat} (_v : GridVertex3 m n p) : QFrac := oneQFrac
def hodgeEdgeWeight {m n p : Nat} (_e : EdgeSimplex3 m n p) : QFrac := oneQFrac
def hodgeFaceWeight {m n p : Nat} (_f : TriangleSimplex3 m n p) : QFrac := oneQFrac

/-- The top-dimensional Hodge metric weight is the exact positively oriented
tetrahedral volume from the rational displaced-coordinate determinant. -/
def hodgeTetrahedronWeight {m n p : Nat} (delta : AxisDisplacementQ)
    (address : Block2_3.CubeCell m n p × AxisOrder3) : QFrac :=
  orientedVolume delta (kuhnTetrahedron address.1 address.2)

def hodgeStar0 {m n p : Nat} (f : QFracFieldCochain (GridVertex3 m n p)) :=
  hodgeMetricScale hodgeVertexWeight f

def hodgeStar1 {m n p : Nat} (f : QFracFieldCochain (EdgeSimplex3 m n p)) :=
  hodgeMetricScale hodgeEdgeWeight f

def hodgeStar2 {m n p : Nat} (f : QFracFieldCochain (TriangleSimplex3 m n p)) :=
  hodgeMetricScale hodgeFaceWeight f

def hodgeStar3 {m n p : Nat} (delta : AxisDisplacementQ)
    (f : QFracFieldCochain (Block2_3.CubeCell m n p × AxisOrder3)) :=
  hodgeMetricScale (hodgeTetrahedronWeight delta) f

theorem hodgeTetrahedronWeight_zero_positive {m n p : Nat}
    (address : Block2_3.CubeCell m n p × AxisOrder3) :
    0 < (hodgeTetrahedronWeight zeroAxisDisplacement address).numerator ∧
    0 < (hodgeTetrahedronWeight zeroAxisDisplacement address).denominator.val := by
  exact kuhn_zero_displacement_rational_volume_positive address.1 address.2

theorem hodgeTetrahedronWeight_denominator_positive {m n p : Nat}
    (delta : AxisDisplacementQ) (address : Block2_3.CubeCell m n p × AxisOrder3) :
    0 < (hodgeTetrahedronWeight delta address).denominator.val := by
  exact (orientationDeterminantDenominator delta).property

/-- Pointwise Stokes incidence formulas for the named operators. The common
denominator is preserved, so these are exact QFrac numerator identities. -/
theorem Grad_edge_stokes {m n p : Nat}
    (f : QFracCochainOn (GridVertex3 m n p)) (e : EdgeSimplex3 m n p) :
    (Grad f).numerator e = f.numerator e.2 - f.numerator e.1 := rfl

theorem Rot_triangle_stokes {m n p : Nat}
    (f : QFracCochainOn (EdgeSimplex3 m n p)) (t : TriangleSimplex3 m n p) :
    (Rot f).numerator t = f.numerator (t.2.1, t.2.2) -
      f.numerator (t.1, t.2.2) + f.numerator (t.1, t.2.1) := rfl

theorem Div_tetrahedron_stokes {m n p : Nat}
    (f : QFracCochainOn (TriangleSimplex3 m n p)) (t : TetraSimplex3 m n p) :
    (Div f).numerator t = f.numerator (t.2.1, t.2.2.1, t.2.2.2) -
      f.numerator (t.2.1, t.1, t.2.2.2) +
      f.numerator (t.2.1, t.1, t.2.2.1) -
      f.numerator (t.1, t.2.2.1, t.2.2.2) := rfl

theorem Grad_edge_stokes_qfrac {m n p : Nat}
    (f : QFracCochainOn (GridVertex3 m n p)) (e : EdgeSimplex3 m n p) :
    qfracCochainValue (Grad f) e =
      ⟨f.numerator e.2 - f.numerator e.1, f.denominator⟩ := rfl

theorem Rot_triangle_stokes_qfrac {m n p : Nat}
    (f : QFracCochainOn (EdgeSimplex3 m n p)) (t : TriangleSimplex3 m n p) :
    qfracCochainValue (Rot f) t =
      ⟨f.numerator (t.2.1, t.2.2) - f.numerator (t.1, t.2.2) +
        f.numerator (t.1, t.2.1), f.denominator⟩ := rfl

theorem Div_tetrahedron_stokes_qfrac {m n p : Nat}
    (f : QFracCochainOn (TriangleSimplex3 m n p)) (t : TetraSimplex3 m n p) :
    qfracCochainValue (Div f) t =
      ⟨f.numerator (t.2.1, t.2.2.1, t.2.2.2) -
        f.numerator (t.2.1, t.1, t.2.2.2) +
        f.numerator (t.2.1, t.1, t.2.2.1) -
        f.numerator (t.1, t.2.2.1, t.2.2.2), f.denominator⟩ := rfl

/-- The first cochain identity, expressed on the common-denominator numerator. -/
theorem coboundary1_coboundary0_zero {m n p : Nat}
    (f : QFracCochainOn (GridVertex3 m n p)) (t : TriangleSimplex3 m n p) :
    (coboundary1 (coboundary0 f)).numerator t = 0 := by
  rcases t with ⟨a, b, c⟩
  simp [coboundary1, coboundary0]
  omega

/-- The second cochain identity, expressed on the common-denominator numerator. -/
theorem coboundary2_coboundary1_zero {m n p : Nat}
    (f : QFracCochainOn (EdgeSimplex3 m n p)) (t : TetraSimplex3 m n p) :
    (coboundary2 (coboundary1 f)).numerator t = 0 := by
  rcases t with ⟨a, b, c, d⟩
  simp [coboundary2, coboundary1]
  omega

/-- The same identities hold as exact QFrac zero values because coboundaries retain
the input's shared positive denominator. -/
theorem coboundary1_coboundary0_qfrac_zero {m n p : Nat}
    (f : QFracCochainOn (GridVertex3 m n p)) (t : TriangleSimplex3 m n p) :
    qfracCochainValue (coboundary1 (coboundary0 f)) t =
      qfracCochainValue (zeroQFracCochain f.denominator) t := by
  apply congrArg (fun z : Int => (⟨z, f.denominator⟩ : QFrac))
  exact coboundary1_coboundary0_zero f t

theorem coboundary2_coboundary1_qfrac_zero {m n p : Nat}
    (f : QFracCochainOn (EdgeSimplex3 m n p)) (t : TetraSimplex3 m n p) :
    qfracCochainValue (coboundary2 (coboundary1 f)) t =
      qfracCochainValue (zeroQFracCochain f.denominator) t := by
  apply congrArg (fun z : Int => (⟨z, f.denominator⟩ : QFrac))
  exact coboundary2_coboundary1_zero f t

/-- Exactness of the discrete vector calculus: curl of a gradient vanishes. -/
theorem Rot_Grad_zero {m n p : Nat}
    (f : QFracCochainOn (GridVertex3 m n p)) (t : TriangleSimplex3 m n p) :
    qfracCochainValue (Rot (Grad f)) t =
      qfracCochainValue (zeroQFracCochain f.denominator) t := by
  exact coboundary1_coboundary0_qfrac_zero f t

/-- Exactness of the discrete vector calculus: divergence of a curl vanishes. -/
theorem Div_Rot_zero {m n p : Nat}
    (f : QFracCochainOn (EdgeSimplex3 m n p)) (t : TetraSimplex3 m n p) :
    qfracCochainValue (Div (Rot f)) t =
      qfracCochainValue (zeroQFracCochain f.denominator) t := by
  exact coboundary2_coboundary1_qfrac_zero f t

theorem qfracInner1_Grad_RotStar_numerator_zero {m n p : Nat}
    (phi : QFracCochainOn (GridVertex3 m n p))
    (psi : QFracCochainOn (TriangleSimplex3 m n p)) :
    (qfracInner1 (Grad phi) (RotStar psi)).numerator = 0 := by
  have hrot : ∀ t, (Rot (Grad phi)).numerator t = 0 := by
    intro t
    have h := congrArg QFrac.numerator (Rot_Grad_zero phi t)
    simpa [qfracCochainValue, zeroQFracCochain] using h
  have hzero : (qfracInner2 (Rot (Grad phi)) psi).numerator = 0 := by
    simp [qfracInner2, sumTriangleInt, sumEdgeInt, sumVertexInt, hrot,
      sumFinInt_zero]
  have hadj := congrArg QFrac.numerator
    (qfracInner_RotStar_adjoint (Grad phi) psi)
  exact hadj.symm.trans hzero

theorem qfracInner1_Grad_harmonic_numerator_zero {m n p : Nat}
    (phi : QFracCochainOn (GridVertex3 m n p))
    (h : QFracCochainOn (EdgeSimplex3 m n p)) (hh : Harmonic1 h) :
    (qfracInner1 (Grad phi) h).numerator = 0 := by
  have hadj := congrArg QFrac.numerator (qfracInner_GradStar_adjoint phi h)
  have hzero : (qfracInner0 phi (GradStar h)).numerator = 0 := by
    simp [qfracInner0, sumVertexInt, hh.1, sumFinInt_zero]
  exact hadj.trans hzero

theorem qfracInner1_RotStar_harmonic_numerator_zero {m n p : Nat}
    (psi : QFracCochainOn (TriangleSimplex3 m n p))
    (h : QFracCochainOn (EdgeSimplex3 m n p)) (hh : Harmonic1 h) :
    (qfracInner1 (RotStar psi) h).numerator = 0 := by
  have hcomm := congrArg QFrac.numerator (qfracInner1_comm (RotStar psi) h)
  have hadj := congrArg QFrac.numerator (qfracInner_RotStar_adjoint h psi)
  have hzero : (qfracInner2 (Rot h) psi).numerator = 0 := by
    simp [qfracInner2, sumTriangleInt, sumEdgeInt, sumVertexInt, hh.2,
      sumFinInt_zero]
  exact hcomm.trans (hadj.symm.trans hzero)

theorem qfracInner1_pairwise_orthogonal {m n p : Nat}
    (phi : QFracCochainOn (GridVertex3 m n p))
    (psi : QFracCochainOn (TriangleSimplex3 m n p))
    (h : QFracCochainOn (EdgeSimplex3 m n p)) (hh : Harmonic1 h) :
    (qfracInner1 (Grad phi) (RotStar psi)).numerator = 0 ∧
    (qfracInner1 (Grad phi) h).numerator = 0 ∧
    (qfracInner1 (RotStar psi) h).numerator = 0 := by
  exact ⟨qfracInner1_Grad_RotStar_numerator_zero phi psi,
    qfracInner1_Grad_harmonic_numerator_zero phi h hh,
    qfracInner1_RotStar_harmonic_numerator_zero psi h hh⟩

theorem Harmonic1_sub {m n p : Nat}
    (h₁ h₂ : QFracCochainOn (EdgeSimplex3 m n p))
    (hden : h₁.denominator = h₂.denominator)
    (hh₁ : Harmonic1 h₁) (hh₂ : Harmonic1 h₂) :
    Harmonic1 (qfracCochainSubSameDen h₁ h₂ hden) := by
  constructor
  · intro v
    rw [GradStar_sub_numerator]
    simp [hh₁.1 v, hh₂.1 v]
  · intro t
    rw [Rot_sub_numerator]
    simp [hh₁.2 t, hh₂.2 t]

/-- Positivity of the finite edge pairing makes an orthogonal three-term
numerator decomposition unique. The premise states equality at the common
integer-numerator level and orthogonality of the three differences. -/
theorem orthogonal_three_sum_numerator_unique {m n p : Nat}
    (x y z x' y' z' : QFracCochainOn (EdgeSimplex3 m n p))
    (hxyDen : x.denominator = y.denominator)
    (hxzDen : x.denominator = z.denominator)
    (hxxDen : x.denominator = x'.denominator)
    (hyyDen : y.denominator = y'.denominator)
    (hzzDen : z.denominator = z'.denominator)
    (hsum : ∀ e, x.numerator e + y.numerator e + z.numerator e =
      x'.numerator e + y'.numerator e + z'.numerator e)
    (hxy : (qfracInner1 (qfracCochainSubSameDen x x' hxxDen)
      (qfracCochainSubSameDen y y' hyyDen)).numerator = 0)
    (hxz : (qfracInner1 (qfracCochainSubSameDen x x' hxxDen)
      (qfracCochainSubSameDen z z' hzzDen)).numerator = 0)
    (hyz : (qfracInner1 (qfracCochainSubSameDen y y' hyyDen)
      (qfracCochainSubSameDen z z' hzzDen)).numerator = 0) :
    (∀ e, x.numerator e = x'.numerator e) ∧
    (∀ e, y.numerator e = y'.numerator e) ∧
    (∀ e, z.numerator e = z'.numerator e) := by
  let dx := qfracCochainSubSameDen x x' hxxDen
  let dy := qfracCochainSubSameDen y y' hyyDen
  let dz := qfracCochainSubSameDen z z' hzzDen
  have hxyDiff : dx.denominator = dy.denominator := by
    change x.denominator = y.denominator
    exact hxyDen
  have hxzDiff : dx.denominator = dz.denominator := by
    change x.denominator = z.denominator
    exact hxzDen
  have hsumDiff : ∀ e, dx.numerator e + dy.numerator e + dz.numerator e = 0 := by
    intro e
    change (x.numerator e - x'.numerator e) +
      (y.numerator e - y'.numerator e) + (z.numerator e - z'.numerator e) = 0
    have h := hsum e
    omega
  let dxy := qfracCochainAddSameDen dx dy hxyDiff
  let dxyz := qfracCochainAddSameDen dxy dz hxzDiff
  have hdxDot : (qfracInner1 dxyz dx).numerator = 0 := by
    change sumEdgeInt (fun e =>
      (dx.numerator e + dy.numerator e + dz.numerator e) * dx.numerator e) = 0
    simp [sumEdgeInt, sumVertexInt, hsumDiff, sumFinInt_zero]
  have hdyDot : (qfracInner1 dxyz dy).numerator = 0 := by
    change sumEdgeInt (fun e =>
      (dx.numerator e + dy.numerator e + dz.numerator e) * dy.numerator e) = 0
    simp [sumEdgeInt, sumVertexInt, hsumDiff, sumFinInt_zero]
  have hdzDot : (qfracInner1 dxyz dz).numerator = 0 := by
    change sumEdgeInt (fun e =>
      (dx.numerator e + dy.numerator e + dz.numerator e) * dz.numerator e) = 0
    simp [sumEdgeInt, sumVertexInt, hsumDiff, sumFinInt_zero]
  have hdyx : (qfracInner1 dy dx).numerator = 0 := by
    have h := congrArg QFrac.numerator (qfracInner1_comm dy dx)
    exact h.trans hxy
  have hdzx : (qfracInner1 dz dx).numerator = 0 := by
    have h := congrArg QFrac.numerator (qfracInner1_comm dz dx)
    exact h.trans hxz
  have hdzy : (qfracInner1 dz dy).numerator = 0 := by
    have h := congrArg QFrac.numerator (qfracInner1_comm dz dy)
    exact h.trans hyz
  have hxx : (qfracInner1 dx dx).numerator = 0 := by
    have h₁ := qfracInner1_numerator_add_left dxy dz dx hxzDiff
    have h₂ := qfracInner1_numerator_add_left dx dy dx hxyDiff
    have h := h₁.symm.trans hdxDot
    rw [h₂] at h
    simp [hxy, hdyx, hdzx] at h
    exact h
  have hyy : (qfracInner1 dy dy).numerator = 0 := by
    have h₁ := qfracInner1_numerator_add_left dxy dz dy hxzDiff
    have h₂ := qfracInner1_numerator_add_left dx dy dy hxyDiff
    have h := h₁.symm.trans hdyDot
    rw [h₂] at h
    simp [hxy, hxz, hdzy] at h
    exact h
  have hzz : (qfracInner1 dz dz).numerator = 0 := by
    have h₁ := qfracInner1_numerator_add_left dxy dz dz hxzDiff
    have h₂ := qfracInner1_numerator_add_left dx dy dz hxyDiff
    have h := h₁.symm.trans hdzDot
    rw [h₂] at h
    simp [hxz, hyz] at h
    exact h
  have hdxZero := (qfracInner1_self_zero_iff dx).mp hxx
  have hdyZero := (qfracInner1_self_zero_iff dy).mp hyy
  have hdzZero := (qfracInner1_self_zero_iff dz).mp hzz
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro e
    exact Int.sub_eq_zero.mp (hdxZero e)
  · intro e
    exact Int.sub_eq_zero.mp (hdyZero e)
  · intro e
    exact Int.sub_eq_zero.mp (hdzZero e)

theorem qfracCochainOn_ext {α : Type} {f g : QFracCochainOn α}
    (hden : f.denominator = g.denominator)
    (hnum : ∀ x, f.numerator x = g.numerator x) : f = g := by
  cases f with
  | mk df nf =>
    cases g with
    | mk dg ng =>
      dsimp at hden
      cases hden
      simp only at hnum
      congr 1
      funext x
      exact hnum x

theorem Grad_sub_cochain {m n p : Nat}
    (f g : QFracCochainOn (GridVertex3 m n p))
    (hden : f.denominator = g.denominator) :
    Grad (qfracCochainSubSameDen f g hden) =
      qfracCochainSubSameDen (Grad f) (Grad g) hden := by
  apply qfracCochainOn_ext
  · rfl
  · intro e
    exact Grad_sub_numerator f g hden e

theorem RotStar_sub_cochain {m n p : Nat}
    (f g : QFracCochainOn (TriangleSimplex3 m n p))
    (hden : f.denominator = g.denominator) :
    RotStar (qfracCochainSubSameDen f g hden) =
      qfracCochainSubSameDen (RotStar f) (RotStar g) hden := by
  apply qfracCochainOn_ext
  · rfl
  · intro e
    exact RotStar_sub_numerator f g hden e

/-- A normalized, shared-denominator numerator representation of a discrete
Hodge--Helmholtz decomposition into gradient, coexact, and harmonic parts. -/
def HodgeDecomposition1 {m n p : Nat}
    (u : QFracCochainOn (EdgeSimplex3 m n p))
    (phi : QFracCochainOn (GridVertex3 m n p))
    (psi : QFracCochainOn (TriangleSimplex3 m n p))
    (h : QFracCochainOn (EdgeSimplex3 m n p)) : Prop :=
  phi.denominator = u.denominator ∧
  psi.denominator = u.denominator ∧
  h.denominator = u.denominator ∧
  Harmonic1 h ∧
  ∀ e, u.numerator e = (Grad phi).numerator e + (RotStar psi).numerator e + h.numerator e

/-- For the fixed common-denominator convention, two decompositions into the
gradient image, coexact image, and harmonic kernel have identical three
cochain summands. Potentials themselves need not be unique. -/
theorem hodgeDecomposition1_unique {m n p : Nat}
    (u : QFracCochainOn (EdgeSimplex3 m n p))
    (phi₁ phi₂ : QFracCochainOn (GridVertex3 m n p))
    (psi₁ psi₂ : QFracCochainOn (TriangleSimplex3 m n p))
    (h₁ h₂ : QFracCochainOn (EdgeSimplex3 m n p))
    (d₁ : HodgeDecomposition1 u phi₁ psi₁ h₁)
    (d₂ : HodgeDecomposition1 u phi₂ psi₂ h₂) :
    Grad phi₁ = Grad phi₂ ∧ RotStar psi₁ = RotStar psi₂ ∧ h₁ = h₂ := by
  let hphiDen : phi₁.denominator = phi₂.denominator := d₁.1.trans d₂.1.symm
  let hpsiDen : psi₁.denominator = psi₂.denominator := d₁.2.1.trans d₂.2.1.symm
  let hhDen : h₁.denominator = h₂.denominator := d₁.2.2.1.trans d₂.2.2.1.symm
  let phiDiff := qfracCochainSubSameDen phi₁ phi₂ hphiDen
  let psiDiff := qfracCochainSubSameDen psi₁ psi₂ hpsiDen
  let hDiff := qfracCochainSubSameDen h₁ h₂ hhDen
  have hHarmonicDiff : Harmonic1 hDiff :=
    Harmonic1_sub h₁ h₂ hhDen d₁.2.2.2.1 d₂.2.2.2.1
  have hGradientDiff : Grad phiDiff =
      qfracCochainSubSameDen (Grad phi₁) (Grad phi₂) hphiDen :=
    Grad_sub_cochain phi₁ phi₂ hphiDen
  have hCoexactDiff : RotStar psiDiff =
      qfracCochainSubSameDen (RotStar psi₁) (RotStar psi₂) hpsiDen :=
    RotStar_sub_cochain psi₁ psi₂ hpsiDen
  have hxyDen : (Grad phi₁).denominator = (RotStar psi₁).denominator := by
    change phi₁.denominator = psi₁.denominator
    exact d₁.1.trans d₁.2.1.symm
  have hxzDen : (Grad phi₁).denominator = h₁.denominator := by
    change phi₁.denominator = h₁.denominator
    exact d₁.1.trans d₁.2.2.1.symm
  have hxxDen : (Grad phi₁).denominator = (Grad phi₂).denominator := by
    change phi₁.denominator = phi₂.denominator
    exact hphiDen
  have hyyDen : (RotStar psi₁).denominator = (RotStar psi₂).denominator := by
    change psi₁.denominator = psi₂.denominator
    exact hpsiDen
  have hzzDen : h₁.denominator = h₂.denominator := hhDen
  have hsum : ∀ e, (Grad phi₁).numerator e + (RotStar psi₁).numerator e +
      h₁.numerator e = (Grad phi₂).numerator e + (RotStar psi₂).numerator e +
      h₂.numerator e := by
    intro e
    have h₁e := d₁.2.2.2.2 e
    have h₂e := d₂.2.2.2.2 e
    omega
  have horth := qfracInner1_pairwise_orthogonal phiDiff psiDiff hDiff hHarmonicDiff
  have hxy : (qfracInner1
      (qfracCochainSubSameDen (Grad phi₁) (Grad phi₂) hxxDen)
      (qfracCochainSubSameDen (RotStar psi₁) (RotStar psi₂) hyyDen)).numerator = 0 := by
    rw [← hGradientDiff, ← hCoexactDiff]
    exact horth.1
  have hxz : (qfracInner1
      (qfracCochainSubSameDen (Grad phi₁) (Grad phi₂) hxxDen)
      (qfracCochainSubSameDen h₁ h₂ hzzDen)).numerator = 0 := by
    rw [← hGradientDiff]
    exact horth.2.1
  have hyz : (qfracInner1
      (qfracCochainSubSameDen (RotStar psi₁) (RotStar psi₂) hyyDen)
      (qfracCochainSubSameDen h₁ h₂ hzzDen)).numerator = 0 := by
    rw [← hCoexactDiff]
    exact horth.2.2
  have hcomponents := orthogonal_three_sum_numerator_unique
    (Grad phi₁) (RotStar psi₁) h₁ (Grad phi₂) (RotStar psi₂) h₂
    hxyDen hxzDen hxxDen hyyDen hzzDen hsum hxy hxz hyz
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · apply qfracCochainOn_ext
    · exact hxxDen
    · exact hcomponents.1
  · apply qfracCochainOn_ext
    · exact hyyDen
    · exact hcomponents.2.1
  · apply qfracCochainOn_ext
    · exact hzzDen
    · exact hcomponents.2.2

/-! ### Constructive rational Hodge decomposition on the full simplex carrier

The ordered simplex carriers include every tuple, so the finite cochain complex is
the full simplex complex. The formulas below give a rational splitting directly;
the common denominator may need enlargement, so the final semantic statement uses
cross-multiplication equality of positive-denominator `QFrac` values. -/

def qfracCochainScaleInt {α : Type} (c : Int) (f : QFracCochainOn α) :
    QFracCochainOn α :=
  ⟨f.denominator, fun x => c * f.numerator x⟩

theorem Grad_scale_numerator {m n p : Nat} (c : Int)
    (f : QFracCochainOn (GridVertex3 m n p)) (e : EdgeSimplex3 m n p) :
    (Grad (qfracCochainScaleInt c f)).numerator e =
      c * (Grad f).numerator e := by
  simp [Grad, coboundary0, qfracCochainScaleInt]
  simp [Int.mul_sub]

theorem GradStar_scale_numerator {m n p : Nat} (c : Int)
    (f : QFracCochainOn (EdgeSimplex3 m n p)) (v : GridVertex3 m n p) :
    (GradStar (qfracCochainScaleInt c f)).numerator v =
      c * (GradStar f).numerator v := by
  simp [GradStar, qfracCochainScaleInt, sumVertexInt_int_mul_left]
  simp [Int.mul_sub]

theorem GradStar_total_zero {m n p : Nat}
    (u : QFracCochainOn (EdgeSimplex3 m n p)) :
    sumVertexInt (fun v => (GradStar u).numerator v) = 0 := by
  change sumVertexInt (fun v =>
    sumVertexInt (fun a => u.numerator (a, v)) -
    sumVertexInt (fun b => u.numerator (v, b))) = 0
  rw [sumVertexInt_sub]
  have ht := sumEdgeInt_target_mul (fun _ : GridVertex3 m n p => (1 : Int)) u.numerator
  have hs := sumEdgeInt_source_mul (fun _ : GridVertex3 m n p => (1 : Int)) u.numerator
  have ht' : sumEdgeInt u.numerator =
      sumVertexInt (fun v => sumVertexInt (fun a => u.numerator (a, v))) := by
    simpa using ht
  have hs' : sumEdgeInt u.numerator =
      sumVertexInt (fun v => sumVertexInt (fun b => u.numerator (v, b))) := by
    simpa using hs
  omega

theorem GradStar_Grad_formula {m n p : Nat}
    (f : QFracCochainOn (GridVertex3 m n p)) (v : GridVertex3 m n p) :
    (GradStar (Grad f)).numerator v =
      2 * gridVertexCountInt m n p * f.numerator v -
        2 * sumVertexInt f.numerator := by
  simp [GradStar, Grad, coboundary0, sumVertexInt_sub, sumVertexInt_const]
  simp [Int.mul_assoc, Int.mul_sub, Int.sub_mul]
  omega

def hodgeResidualNumerator {m n p : Nat}
    (u : QFracCochainOn (EdgeSimplex3 m n p)) : EdgeSimplex3 m n p → Int :=
  fun e => 2 * gridVertexCountInt m n p * u.numerator e -
    (Grad (⟨u.denominator, (GradStar u).numerator⟩ :
      QFracCochainOn (GridVertex3 m n p))).numerator e

theorem hodgeResidual_divergence_zero {m n p : Nat}
    (u : QFracCochainOn (EdgeSimplex3 m n p)) (v : GridVertex3 m n p) :
    (GradStar (⟨u.denominator, hodgeResidualNumerator u⟩ :
      QFracCochainOn (EdgeSimplex3 m n p))).numerator v = 0 := by
  let c : Int := 2 * gridVertexCountInt m n p
  let sigma : QFracCochainOn (GridVertex3 m n p) :=
    ⟨u.denominator, (GradStar u).numerator⟩
  let scaled := qfracCochainScaleInt c u
  let base := Grad sigma
  let residual := qfracCochainSubSameDen scaled base rfl
  have hr : residual = (⟨u.denominator, hodgeResidualNumerator u⟩ :
      QFracCochainOn (EdgeSimplex3 m n p)) := by
    apply qfracCochainOn_ext
    · rfl
    · intro e
      rfl
  rw [← hr]
  rw [GradStar_sub_numerator, GradStar_scale_numerator]
  rw [GradStar_Grad_formula]
  have htotal := GradStar_total_zero u
  simp only [c]
  simp [Int.mul_assoc] at *
  rw [htotal]
  omega

def hodgeTrianglePotentialNumerator {m n p : Nat}
    (u : QFracCochainOn (EdgeSimplex3 m n p)) : TriangleSimplex3 m n p → Int :=
  fun t => hodgeResidualNumerator u (t.2.1, t.2.2)

theorem RotStar_hodgeTrianglePotential {m n p : Nat}
    (u : QFracCochainOn (EdgeSimplex3 m n p)) (e : EdgeSimplex3 m n p) :
    (RotStar (⟨u.denominator, hodgeTrianglePotentialNumerator u⟩ :
      QFracCochainOn (TriangleSimplex3 m n p))).numerator e =
      gridVertexCountInt m n p * hodgeResidualNumerator u e := by
  rcases e with ⟨a, b⟩
  simp [RotStar, hodgeTrianglePotentialNumerator, sumVertexInt_const]
  have hdiv := hodgeResidual_divergence_zero u b
  simp [GradStar] at hdiv
  omega

def qfracCrossEq (x y : QFrac) : Prop :=
  x.numerator * (y.denominator.val : Int) =
    y.numerator * (x.denominator.val : Int)

theorem qfracCrossEq_refl (x : QFrac) : qfracCrossEq x x := by
  rfl

def qfracCochainValueCrossEq {α : Type} (f g : QFracCochainOn α) : Prop :=
  ∀ x, qfracCrossEq (qfracCochainValue f x) (qfracCochainValue g x)

/-- Semantic Hodge decomposition. Component cochains share a positive denominator,
and the represented rational values sum to the original input; this permits the
exact denominator clearing required by the finite rational construction. -/
def HodgeDecomposition1Value {m n p : Nat}
    (u : QFracCochainOn (EdgeSimplex3 m n p))
    (phi : QFracCochainOn (GridVertex3 m n p))
    (psi : QFracCochainOn (TriangleSimplex3 m n p))
    (h : QFracCochainOn (EdgeSimplex3 m n p)) : Prop :=
  phi.denominator = psi.denominator ∧
  psi.denominator = h.denominator ∧
  Harmonic1 h ∧
  ∀ e, (u.numerator e : Int) * (phi.denominator.val : Int) =
    ((Grad phi).numerator e + (RotStar psi).numerator e + h.numerator e) *
      (u.denominator.val : Int)

def gridVertexScaleInt (m n p : Nat) : Int :=
  2 * gridVertexCountInt m n p * gridVertexCountInt m n p

def gridVertexCountNat (m n p : Nat) : Nat :=
  (p + 1) * (n + 1) * (m + 1)

def gridVertexScaleNat (m n p : Nat) : Nat :=
  2 * gridVertexCountNat m n p * gridVertexCountNat m n p

theorem gridVertexCountNat_pos (m n p : Nat) : 0 < gridVertexCountNat m n p := by
  unfold gridVertexCountNat
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem gridVertexScaleNat_pos (m n p : Nat) : 0 < gridVertexScaleNat m n p := by
  unfold gridVertexScaleNat
  exact Nat.mul_pos (Nat.mul_pos (by omega) (gridVertexCountNat_pos m n p))
    (gridVertexCountNat_pos m n p)

theorem gridVertexScaleNat_cast (m n p : Nat) :
    (gridVertexScaleNat m n p : Int) = gridVertexScaleInt m n p := by
  simp [gridVertexScaleNat, gridVertexScaleInt, gridVertexCountNat,
    gridVertexCountInt, Int.natCast_mul, Int.mul_assoc]

theorem gridVertexScaleInt_pos (m n p : Nat) : 0 < gridVertexScaleInt m n p := by
  unfold gridVertexScaleInt
  have hN := gridVertexCountInt_pos m n p
  rw [Int.mul_assoc]
  exact Int.mul_pos (by decide : (0 : Int) < 2) (Int.mul_pos hN hN)

private theorem int_scale_cross (a b k : Int) :
    a * (b * k) = (k * a) * b := by
  calc
    a * (b * k) = (a * b) * k := by rw [Int.mul_assoc]
    _ = (b * a) * k := by rw [Int.mul_comm a b]
    _ = b * (a * k) := by rw [Int.mul_assoc]
    _ = b * (k * a) := by rw [Int.mul_comm a k]
    _ = (k * a) * b := by rw [Int.mul_comm b (k * a)]

/-- Every rational 1-cochain on the full finite ordered-simplex carrier has an
exact Hodge decomposition. The construction clears the finite projection
denominator `2 * |V|^2`; equality is stated as equality of represented rational
values, so this necessary denominator change is explicit. -/
theorem hodgeDecomposition1_exists {m n p : Nat}
    (u : QFracCochainOn (EdgeSimplex3 m n p)) :
    ∃ phi : QFracCochainOn (GridVertex3 m n p),
    ∃ psi : QFracCochainOn (TriangleSimplex3 m n p),
    ∃ h : QFracCochainOn (EdgeSimplex3 m n p),
      HodgeDecomposition1Value u phi psi h := by
  let den : PositiveDenominator :=
    ⟨u.denominator.val * gridVertexScaleNat m n p,
      Nat.mul_pos u.denominator.property (gridVertexScaleNat_pos m n p)⟩
  let sigma : QFracCochainOn (GridVertex3 m n p) :=
    ⟨den, (GradStar u).numerator⟩
  let phi : QFracCochainOn (GridVertex3 m n p) :=
    qfracCochainScaleInt (gridVertexCountInt m n p) sigma
  let psi : QFracCochainOn (TriangleSimplex3 m n p) :=
    ⟨den, hodgeTrianglePotentialNumerator u⟩
  let h : QFracCochainOn (EdgeSimplex3 m n p) := zeroQFracCochain den
  have hK : (gridVertexScaleNat m n p : Int) = gridVertexScaleInt m n p := by
    exact gridVertexScaleNat_cast m n p
  have hden : (den.val : Int) = (u.denominator.val : Int) *
      gridVertexScaleInt m n p := by
    simp [den, Int.natCast_mul, hK]
  have hharm : Harmonic1 h := by
    constructor
    · intro v
      simp [h, zeroQFracCochain, GradStar, sumVertexInt_const]
    · intro t
      simp [h, zeroQFracCochain, Rot, coboundary1]
  have hnum : ∀ e, (Grad phi).numerator e + (RotStar psi).numerator e +
      h.numerator e = gridVertexScaleInt m n p * u.numerator e := by
    intro e
    have hgrad : (Grad phi).numerator e =
        gridVertexCountInt m n p * (Grad sigma).numerator e := by
      simpa [phi] using Grad_scale_numerator (gridVertexCountInt m n p) sigma e
    have hrot : (RotStar psi).numerator e =
        gridVertexCountInt m n p * hodgeResidualNumerator u e := by
      simpa [psi] using RotStar_hodgeTrianglePotential u e
    have hgradEq : (Grad sigma).numerator e =
        (Grad (⟨u.denominator, (GradStar u).numerator⟩ :
          QFracCochainOn (GridVertex3 m n p))).numerator e := rfl
    have hscale : gridVertexCountInt m n p *
        (2 * (gridVertexCountInt m n p * u.numerator e)) =
        2 * (gridVertexCountInt m n p *
          (gridVertexCountInt m n p * u.numerator e)) := by
      calc
        gridVertexCountInt m n p *
            (2 * (gridVertexCountInt m n p * u.numerator e)) =
            (gridVertexCountInt m n p * 2) *
              (gridVertexCountInt m n p * u.numerator e) := by
          rw [← Int.mul_assoc]
        _ = (2 * gridVertexCountInt m n p) *
              (gridVertexCountInt m n p * u.numerator e) := by
          rw [Int.mul_comm (gridVertexCountInt m n p) 2]
        _ = 2 * (gridVertexCountInt m n p *
              (gridVertexCountInt m n p * u.numerator e)) := by
          rw [Int.mul_assoc]
    rw [hgrad, hrot]
    rw [hgradEq]
    simp [h, zeroQFracCochain, hodgeResidualNumerator, gridVertexScaleInt,
      Int.mul_assoc, Int.mul_sub]
    rw [hscale]
    omega
  refine ⟨phi, psi, h, ?_⟩
  refine ⟨rfl, rfl, hharm, ?_⟩
  intro e
  change u.numerator e * (den.val : Int) =
    ((Grad phi).numerator e + (RotStar psi).numerator e + h.numerator e) *
      (u.denominator.val : Int)
  rw [hden, hnum]
  exact int_scale_cross (u.numerator e) (u.denominator.val : Int)
    (gridVertexScaleInt m n p)




/-- The finite three-dimensional grid's global tetrahedron address list: every
cubical cell contributes its six Kuhn order addresses. -/
def finRangeCore : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => Fin.last n :: (finRangeCore n).map Fin.castSucc

def cubeCellAddresses (m n p : Nat) : List (Block2_3.CubeCell m n p) :=
  (finRangeCore m).bind fun i =>
    (finRangeCore n).bind fun j =>
      (finRangeCore p).map fun k => (i, j, k)

def globalTetrahedronAddresses (m n p : Nat) :
    List (Block2_3.CubeCell m n p × AxisOrder3) :=
  (cubeCellAddresses m n p).bind fun cell =>
    kuhnOrders.map fun order => (cell, order)

def globalTetrahedronVertices {m n p : Nat}
    (address : Block2_3.CubeCell m n p × AxisOrder3) : TetraSimplex3 m n p :=
  let t := kuhnTetrahedron address.1 address.2
  (t.v0, t.v1, t.v2, t.v3)

/-- Every global address denotes one oriented tetrahedron in the finite 3D grid. -/
theorem globalAddress_is_tetrahedron {m n p : Nat}
    (address : Block2_3.CubeCell m n p × AxisOrder3) :
    (coboundary2 (coboundary1 (zeroQFracCochain ⟨1, by decide⟩ :
      QFracCochainOn (EdgeSimplex3 m n p)))).numerator
      (globalTetrahedronVertices address) = 0 := by
  exact coboundary2_coboundary1_zero _ _

/-! Formal integer chains and their boundary maps. Each simplex boundary is stored
as an explicit finite signed list; `chainBoundary` extends it linearly to all finite
chains. The adjoint operators above evaluate these same incidence signs on QFrac. -/

structure IntegerChain (α : Type) where
  terms : List (Int × α)

def edgeBoundaryGenerator {m n p : Nat} (e : EdgeSimplex3 m n p) :
    List (Int × GridVertex3 m n p) := [(-1, e.1), (1, e.2)]

def triangleBoundaryGenerator {m n p : Nat} (t : TriangleSimplex3 m n p) :
    List (Int × EdgeSimplex3 m n p) :=
  [(1, (t.2.1, t.2.2)), (-1, (t.1, t.2.2)), (1, (t.1, t.2.1))]

def tetraBoundaryGenerator {m n p : Nat} (t : TetraSimplex3 m n p) :
    List (Int × TriangleSimplex3 m n p) :=
  [(1, (t.2.1, t.2.2.1, t.2.2.2)),
   (-1, (t.2.1, t.1, t.2.2.2)),
   (1, (t.2.1, t.1, t.2.2.1)),
   (-1, (t.1, t.2.2.1, t.2.2.2))]

def chainBoundary {α β : Type} (b : α → List (Int × β)) (c : IntegerChain α) :
    IntegerChain β :=
  ⟨c.terms.bind fun term =>
    (b term.2).map fun face => (term.1 * face.1, face.2)⟩

def boundary1 {m n p : Nat} (c : IntegerChain (EdgeSimplex3 m n p)) :
    IntegerChain (GridVertex3 m n p) := chainBoundary edgeBoundaryGenerator c

def boundary2 {m n p : Nat} (c : IntegerChain (TriangleSimplex3 m n p)) :
    IntegerChain (EdgeSimplex3 m n p) := chainBoundary triangleBoundaryGenerator c

def boundary3 {m n p : Nat} (c : IntegerChain (TetraSimplex3 m n p)) :
    IntegerChain (TriangleSimplex3 m n p) := chainBoundary tetraBoundaryGenerator c

def chainCoefficient {α : Type} [DecidableEq α] (c : IntegerChain α) (x : α) : Int :=
  c.terms.foldl (fun acc term => if term.2 = x then acc + term.1 else acc) 0

def finitePairingNumerator {α : Type} (c : IntegerChain α)
    (f : QFracCochainOn α) : Int :=
  c.terms.foldl (fun acc term => acc + term.1 * f.numerator term.2) 0

def finitePairing {α : Type} (c : IntegerChain α) (f : QFracCochainOn α) : QFrac :=
  ⟨finitePairingNumerator c f, f.denominator⟩

/-- Pointwise coefficient of the composed boundary on one oriented triangle. -/
def boundary1Boundary2Coefficient {m n p : Nat}
    (t : TriangleSimplex3 m n p) (v : GridVertex3 m n p) : Int :=
  chainCoefficient (boundary1 (boundary2 ⟨[(1, t)]⟩)) v

/-- Pointwise coefficient of the composed boundary on one oriented tetrahedron. -/
def boundary2Boundary3Coefficient {m n p : Nat}
    (t : TetraSimplex3 m n p) (e : EdgeSimplex3 m n p) : Int :=
  chainCoefficient (boundary2 (boundary3 ⟨[(1, t)]⟩)) e

theorem boundary1_boundary2_generator_zero {m n p : Nat}
    (t : TriangleSimplex3 m n p) (v : GridVertex3 m n p) :
    boundary1Boundary2Coefficient t v = 0 := by
  rcases t with ⟨a, b, c⟩
  simp [boundary1Boundary2Coefficient, chainCoefficient, boundary1, boundary2,
    chainBoundary, edgeBoundaryGenerator, triangleBoundaryGenerator]
  by_cases hva : v = a <;> by_cases hvb : v = b <;> by_cases hvc : v = c <;>
    simp_all <;> omega

theorem boundary2_boundary3_generator_zero {m n p : Nat}
    (t : TetraSimplex3 m n p) (e : EdgeSimplex3 m n p) :
    boundary2Boundary3Coefficient t e = 0 := by
  rcases t with ⟨a, b, c, d⟩
  rcases e with ⟨x, y⟩
  simp [boundary2Boundary3Coefficient, chainCoefficient, boundary2, boundary3,
    chainBoundary, triangleBoundaryGenerator, tetraBoundaryGenerator]
  by_cases hax : a = x <;> by_cases hay : a = y <;>
    by_cases hbx : b = x <;> by_cases hby : b = y <;>
    by_cases hcx : c = x <;> by_cases hcy : c = y <;>
    by_cases hdx : d = x <;> by_cases hdy : d = y <;>
      simp_all <;> omega

/-- The boundary-of-boundary identity holds on every tetrahedron in the global
finite Kuhn mesh, not just on an abstract simplex. -/
theorem globalAddress_boundary2_boundary3_zero {m n p : Nat}
    (address : Block2_3.CubeCell m n p × AxisOrder3)
    (e : EdgeSimplex3 m n p) :
    boundary2Boundary3Coefficient (globalTetrahedronVertices address) e = 0 := by
  exact boundary2_boundary3_generator_zero (globalTetrahedronVertices address) e

/-- Finite-support Stokes pairing for one oriented edge. Its endpoint boundary
pairing equals the exact QFrac gradient evaluated on that edge. -/
theorem stokes_edge_pairing {m n p : Nat}
    (f : QFracCochainOn (GridVertex3 m n p)) (e : EdgeSimplex3 m n p) :
    finitePairing (boundary1 ⟨[(1, e)]⟩) f = qfracCochainValue (Grad f) e := by
  rcases e with ⟨a, b⟩
  simp [finitePairing, finitePairingNumerator, boundary1, chainBoundary,
    edgeBoundaryGenerator, Grad, coboundary0, qfracCochainValue,
    ← Int.neg_eq_neg_one_mul, Int.sub_eq_add_neg, Int.add_comm]

theorem stokes_triangle_pairing {m n p : Nat}
    (f : QFracCochainOn (EdgeSimplex3 m n p)) (t : TriangleSimplex3 m n p) :
    finitePairing (boundary2 ⟨[(1, t)]⟩) f = qfracCochainValue (Rot f) t := by
  rcases t with ⟨a, b, c⟩
  simp [finitePairing, finitePairingNumerator, boundary2, chainBoundary,
    triangleBoundaryGenerator, Rot, coboundary1, qfracCochainValue,
    ← Int.neg_eq_neg_one_mul, Int.sub_eq_add_neg]

theorem stokes_tetrahedron_pairing {m n p : Nat}
    (f : QFracCochainOn (TriangleSimplex3 m n p)) (t : TetraSimplex3 m n p) :
    finitePairing (boundary3 ⟨[(1, t)]⟩) f = qfracCochainValue (Div f) t := by
  rcases t with ⟨a, b, c, d⟩
  simp [finitePairing, finitePairingNumerator, boundary3, chainBoundary,
    tetraBoundaryGenerator, Div, coboundary2, qfracCochainValue,
    ← Int.neg_eq_neg_one_mul, Int.sub_eq_add_neg]

end Block4_1

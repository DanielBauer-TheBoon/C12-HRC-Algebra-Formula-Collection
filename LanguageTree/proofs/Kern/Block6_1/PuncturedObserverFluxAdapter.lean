import Block6_1.Observer13to1Adapter
import Block6_1.PuncturedGrid5x5x5
import block_4_1.DiscreteVectorCalculus

namespace Block6_1

open Block4_1
open GeometryGrammarV01

theorem qfracCochainOn_ext {α : Type}
    {left right : QFracCochainOn α}
    (hden : left.denominator = right.denominator)
    (hnum : ∀ x, left.numerator x = right.numerator x) : left = right := by
  cases left with
  | mk leftDen leftNum =>
    cases right with
    | mk rightDen rightNum =>
      simp only [QFracCochainOn.mk.injEq]
      exact ⟨hden, funext hnum⟩

/-- The retained C1 support of the concrete punctured 5×5×5 chain. -/
def b625PuncturedEdgeSupport (e : B625Edge) : Bool :=
  b625PuncturedC1.terms.any (fun term => decide (term.2 = e))

/-- The x component of a point, already on the expanded observer grid,
relative to the 12-sector mean retained by the 13→1 fold. The external
thirteenth observer is absent. -/
def b625ObserverLocalX (point : ObserverPoint3)
    (state : ObserverState13) : Int :=
  (observerFoldLocalVector (observerPointToFoldGrid point) state.ring).xNumerator

/-- Observer-derived edge flux on the actual punctured C1 support. Edges not
present in the normalized punctured chain carry zero flux. -/
def b625PuncturedObserverFlux (state : ObserverState13)
    (pointAt : B625Vertex → ObserverPoint3) : QFracCochainOn B625Edge :=
  ⟨(b6ObserverFold13to1 state).denominator,
    fun e => if b625PuncturedEdgeSupport e then
      b625ObserverLocalX (pointAt e.2) state - b625ObserverLocalX (pointAt e.1) state
    else 0⟩

/-- Re-centering each vertex and all twelve sectors by one common shift leaves
the observer-derived punctured edge cochain exactly unchanged. -/
def b625TranslateObserverPoints (pointAt : B625Vertex → ObserverPoint3)
    (shift : ObserverPoint3) : B625Vertex → ObserverPoint3 :=
  fun v => ⟨(pointAt v).x + shift.x, (pointAt v).y + shift.y,
    (pointAt v).z + shift.z⟩

theorem observerPointToFoldGrid_add (point shift : ObserverPoint3) :
    observerPointToFoldGrid
        ⟨point.x + shift.x, point.y + shift.y, point.z + shift.z⟩ =
      observerFoldGridTranslate point shift := by
  cases point with
  | mk px py pz =>
    cases shift with
    | mk sx sy sz =>
      simp only [observerPointToFoldGrid, observerFoldGridTranslate,
        ObserverPoint3.mk.injEq]
      constructor
      · change repeat12 (px + sx) = repeat12 px + repeat12 sx
        unfold repeat12
        omega
      constructor
      · change repeat12 (py + sy) = repeat12 py + repeat12 sy
        unfold repeat12
        omega
      · change repeat12 (pz + sz) = repeat12 pz + repeat12 sz
        unfold repeat12
        omega

theorem b625PuncturedObserverFlux_global_shift
    (state : ObserverState13) (pointAt : B625Vertex → ObserverPoint3)
    (shift : ObserverPoint3) (external : Vec3QFrac) :
    b625PuncturedObserverFlux
        ⟨observerRingShift state.ring shift, external⟩
        (b625TranslateObserverPoints pointAt shift) =
      b625PuncturedObserverFlux state pointAt := by
  cases state with
  | mk ring oldExternal =>
    apply qfracCochainOn_ext
    · rfl
    · intro e
      simp only [b625PuncturedObserverFlux, b625ObserverLocalX]
      have htarget := congrArg Vec3QFrac.xNumerator
        (b6ObserverFoldLocalVector_global_shift (pointAt e.2) ring shift)
      have hsource := congrArg Vec3QFrac.xNumerator
        (b6ObserverFoldLocalVector_global_shift (pointAt e.1) ring shift)
      have htargetInput :
          observerPointToFoldGrid (b625TranslateObserverPoints pointAt shift e.2) =
            observerFoldGridTranslate (pointAt e.2) shift := by
        simpa [b625TranslateObserverPoints] using
          observerPointToFoldGrid_add (pointAt e.2) shift
      have hsourceInput :
          observerPointToFoldGrid (b625TranslateObserverPoints pointAt shift e.1) =
            observerFoldGridTranslate (pointAt e.1) shift := by
        simpa [b625TranslateObserverPoints] using
          observerPointToFoldGrid_add (pointAt e.1) shift
      rw [htargetInput, hsourceInput]
      rw [htarget, hsource]

/-- The punctured-chain adapter's flux has zero total vertex divergence on
the finite B4 carrier, by the frozen `GradStar` cancellation theorem. -/
theorem b625PuncturedObserverFlux_total_balance
    (state : ObserverState13) (pointAt : B625Vertex → ObserverPoint3) :
    sumVertexInt (fun v =>
      (GradStar (b625PuncturedObserverFlux state pointAt)).numerator v) = 0 :=
  GradStar_total_zero (b625PuncturedObserverFlux state pointAt)

/-- This adapter is concretely supported only on edges occurring in the
normalized punctured 5×5×5 C1 chain. -/
theorem b625PuncturedObserverFlux_vanishes_off_support
    (state : ObserverState13) (pointAt : B625Vertex → ObserverPoint3)
    (e : B625Edge) (hout : b625PuncturedEdgeSupport e = false) :
    (b625PuncturedObserverFlux state pointAt).numerator e = 0 := by
  simp [b625PuncturedObserverFlux, hout]

theorem b625PuncturedObserverFlux_external_redundant
    (ring : ObserverRing12) (externalA externalB : Vec3QFrac)
    (pointAt : B625Vertex → ObserverPoint3) :
    b625PuncturedObserverFlux ⟨ring, externalA⟩ pointAt =
      b625PuncturedObserverFlux ⟨ring, externalB⟩ pointAt := rfl

end Block6_1

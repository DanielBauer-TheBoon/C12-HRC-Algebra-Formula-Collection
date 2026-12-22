import GEO_ObserverClosure

namespace Block6_1

/-- The B6-facing 13→1 fold delegates to the concrete twelve-sector mean in
GeometryGrammarV01 and discards the separately stored external observer. -/
def b6ObserverFold13to1
    (state : GeometryGrammarV01.ObserverState13) : GeometryGrammarV01.Vec3QFrac :=
  GeometryGrammarV01.observerFold13to1 state

theorem b6ObserverFold13to1_external_redundant
    (ring : GeometryGrammarV01.ObserverRing12)
    (externalA externalB : GeometryGrammarV01.Vec3QFrac) :
    b6ObserverFold13to1 ⟨ring, externalA⟩ =
      b6ObserverFold13to1 ⟨ring, externalB⟩ := by
  exact GeometryGrammarV01.observerFold_external_redundant ring externalA externalB

/-- B6-facing binding of the source's common point/ring shift invariance.
This remains an observer-grid result; it does not yet act on the punctured
B6 chain or its boundary operators. -/
theorem b6ObserverFoldLocalVector_global_shift
    (point : GeometryGrammarV01.ObserverPoint3)
    (ring : GeometryGrammarV01.ObserverRing12)
    (shift : GeometryGrammarV01.ObserverPoint3) :
    GeometryGrammarV01.observerFoldLocalVector
        (GeometryGrammarV01.observerFoldGridTranslate point shift)
        (GeometryGrammarV01.observerRingShift ring shift) =
      GeometryGrammarV01.observerFoldLocalVector
        (GeometryGrammarV01.observerPointToFoldGrid point) ring :=
  GeometryGrammarV01.observerFoldLocalVector_global_shift point ring shift

theorem b6ObserverFoldLocalScale_recovery
    (point : GeometryGrammarV01.ObserverPoint3)
    (ring : GeometryGrammarV01.ObserverRing12) :
    GeometryGrammarV01.qfracSameValue
        (GeometryGrammarV01.qfracMul
          (GeometryGrammarV01.observerLocalScaleCode point ring).rho
          (GeometryGrammarV01.observerLocalScaleCode point ring).px)
        ⟨(GeometryGrammarV01.observerFoldLocalVector
            (GeometryGrammarV01.observerPointToFoldGrid point) ring).xNumerator,
          (GeometryGrammarV01.observerFoldLocalVector
            (GeometryGrammarV01.observerPointToFoldGrid point) ring).denominator⟩ ∧
    GeometryGrammarV01.qfracSameValue
        (GeometryGrammarV01.qfracMul
          (GeometryGrammarV01.observerLocalScaleCode point ring).rho
          (GeometryGrammarV01.observerLocalScaleCode point ring).py)
        ⟨(GeometryGrammarV01.observerFoldLocalVector
            (GeometryGrammarV01.observerPointToFoldGrid point) ring).yNumerator,
          (GeometryGrammarV01.observerFoldLocalVector
            (GeometryGrammarV01.observerPointToFoldGrid point) ring).denominator⟩ ∧
    GeometryGrammarV01.qfracSameValue
        (GeometryGrammarV01.qfracMul
          (GeometryGrammarV01.observerLocalScaleCode point ring).rho
          (GeometryGrammarV01.observerLocalScaleCode point ring).pz)
        ⟨(GeometryGrammarV01.observerFoldLocalVector
            (GeometryGrammarV01.observerPointToFoldGrid point) ring).zNumerator,
          (GeometryGrammarV01.observerFoldLocalVector
            (GeometryGrammarV01.observerPointToFoldGrid point) ring).denominator⟩ :=
  GeometryGrammarV01.observerLocalScale_recovery point ring

end Block6_1
